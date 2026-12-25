import PackedBundle0149
import PackedBundle0172Part2
import PackedBundle0059Part1
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.TensorProduct.Free
import LvmKeccakCallerTape
import LvmKeccakSymAdj

section BroadLvmE2VSwitch
-- New for lvm2 S1 (E2-F, E2F-V), E2AC-DES §6 statements 8 and 9: the 128-row switch of the `E2` front's bit
-- slices (`rowSwitch`, `rowSwitchSpec`, from E2-S's `switch_sound_E2`) and the `E2` word claims as two
-- `K`-linear block claims (`wordClaimsE2`, `wordClaimE2`; the weights `tensorW`, `wordW` against
-- `tensor_repr`/`tensorSwitch_E2`).





-- (GOLF2 import pruning: dropped LvmTensorSwitch: unused by this module.)

/-!
# The row switch and the word claims at `E2`

**Row switch** (E2-S-switch, `LvmTensorSwitch`'s D1 form). The front's slot phases leave 64 slice
values `s_i ∈ E2` claimed to be `Σ_u [bit i of col(u)]·eq(z, u)` at an `E2` point `z` (`SlicesTrueE2`).
`V`:
* transposes them into 128 rows of `K` (`rowWord`, row `j = i + 64h` = bit `i` of coordinate `h`,
  E2-S's pinned `eRow`), with no new proof bytes;
* draws `r'' ∈ E3^7` (seven `E3` samples, no nonce, one group);
* claims `Σ_u W(u)·col(u) = Σ_j eq(r'', j)·t_j` (`rowTarget`), `W(u) = Σ_j eq(r'', j) ε_j(u)`,
  `ε_j(u)` the `j`-th `F₂`-coordinate of `eq(z, u)`; at a point `r ∈ E3^m` `V` evaluates `W`'s
  extension as `Σ_j eq(r'', j)·tensorW z r j`, `tensorW` the coordinates of
  `Π_l (1 + 1⊗z_l + r_l⊗1)` in `E3 ⊗_{F₂} E2` (`rowWeight`).

* **`tensorW_eq`** (statement 9): `tensorW z r j = Σ_u eq(r, u)·ε_j(u)` (`tensor_repr`'s right side);
* **`rowSwitchSpec`** (statement 8): from doom of the slice claims to doom of the switched claim on
  the column (`RowColTrue`), the seven samples escaping at `L₀/|E3|` each (start: `slicesTrue_iff`;
  per coordinate: a nonzero table folded by one coordinate vanishes for one value at most; end:
  `claim_iff`, `weight_ext`; the joint form is `switch_sound_E2`).

**Word claims** (NOTE-FIELD Prop 7.1). `f̃(z) = v` at `z ∈ E2^m` on a `K` column is the pair of
`K`-linear claims with weights the two coordinates of `eq(z, ·)`; at `r ∈ E3^m` `V` reads both off
`wordW z r = Π_l (z_l·r_l + (1 + z_l)(1 + r_l))` in `Quad Ext3` (`E6`):
* **`wordClaimE2`** (statement 9): the word claim holds iff both block claims of
  `wordClaimsE2 blk z v` hold on the block;
* `wordW_eq`: `wordW z r = ⟨Σ_u eq(r, u)·(eq(z, u)).re, Σ_u eq(r, u)·(eq(z, u)).im⟩`
  (`tensorSwitch_E2`); `isMultiaffine_wordW`, `isMultiaffine_rowWeight`: the weights are multiaffine
  (the PCS's premise).
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (errE eqAt)
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)
open Finset
open scoped ENNReal

/-! ## `E2`'s 128 coordinates -/

/-- Coordinate `j = i + 64h` of `y ∈ E2` over `F₂`: bit `i` of `re` (`h = 0`) or of `im` (`h = 1`). -/
def bitE2 (y : E2) (j : ℕ) : Bool :=
  if j < 64 then y.re.toBitVec.getLsbD j else y.im.toBitVec.getLsbD (j - 64)

/-- The basis element `β_j = x^i·X^h` of `E2`, `j = i + 64h`. -/
def basisE2 (j : ℕ) : E2 :=
  if j < 64 then ⟨K.ofBits (2 ^ j), 0⟩ else ⟨0, K.ofBits (2 ^ (j - 64))⟩

/-- `ofK` of a coordinate bit. -/
def bitE (b : Bool) : E := if b then 1 else 0

theorem eqAt_set_affine : ∀ (l : List E) (k m : ℕ), k < l.length → ∀ X : E,
    eqAt (l.set k X) m = (1 - X) * eqAt (l.set k 0) m + X * eqAt (l.set k 1) m
  | [], k, m, hk, X => absurd hk (by simp)
  | a :: l, 0, m, _, X => by
    simp only [List.set_cons_zero, LeanVM.Protocol.KeccakGkr.eqAt_cons]
    split_ifs <;> ring
  | a :: l, k + 1, m, hk, X => by
    simp only [List.set_cons_succ, LeanVM.Protocol.KeccakGkr.eqAt_cons]
    rw [eqAt_set_affine l k (m / 2) (by simpa using hk) X]
    ring

/-- `eq(·, m)` is multiaffine. -/
theorem isMultiaffine_eqAt' (n m : ℕ) : IsMultiaffine n fun X ↦ eqAt X m :=
  fun l hl k hk X ↦ eqAt_set_affine l k m (hl ▸ hk) X

/-- A weight that agrees on lists of length `n` with a multiaffine one is multiaffine. -/
private theorem isMultiaffine_congr {n : ℕ} {Φ Ψ : List E → E} (h : IsMultiaffine n Ψ)
    (he : ∀ l : List E, l.length = n → Φ l = Ψ l) : IsMultiaffine n Φ := by
  intro l hl k hk X
  rw [he _ (by rw [List.length_set, hl]), he _ (by rw [List.length_set, hl]),
    he _ (by rw [List.length_set, hl])]
  exact h l hl k hk X

/-- `Σ_n c_n·eq(·, n)` is multiaffine. -/
theorem isMultiaffine_sum_eqAt (n N : ℕ) (c : ℕ → E) :
    IsMultiaffine n fun x ↦ ∑ i ∈ range N, eqAt x i * c i :=
  isMultiaffine_congr (Ψ := fun x ↦ ∑ i ∈ range N, c i * eqAt x i)
    (IsMultiaffine.sum _ _ fun i _ ↦ (isMultiaffine_eqAt' n i).const_mul _)
    fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### `E2`'s coordinates: additivity, the basis, the expansion -/

theorem toBitVec_zero_K : BF64.toBitVec (0 : K) = 0 := rfl

theorem bitE2_zero (j : ℕ) : bitE2 0 j = false := by
  unfold bitE2
  split_ifs <;> simp [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]

theorem bitE2_add (a b : E2) (j : ℕ) : bitE2 (a + b) j = (bitE2 a j ^^ bitE2 b j) := by
  unfold bitE2
  split_ifs <;>
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, BF64.add_def, BF64.toBitVec_ofBitVec,
      BitVec.getLsbD_xor]

private theorem bitE_xor (a b : Bool) : bitE (a ^^ b) = bitE a + bitE b := by
  cases a <;> cases b <;>
    simp [bitE, LeanVM.Protocol.Whir.Complete.one_add_one_E]

theorem bitE_injective : Function.Injective bitE := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitE]

/-- Coordinate `j` of `E2` as an additive map into `E`. -/
def bitHom (j : ℕ) : E2 →+ E where
  toFun x := bitE (bitE2 x j)
  map_zero' := by rw [bitE2_zero]; rfl
  map_add' a b := by rw [bitE2_add, bitE_xor]

theorem bitE_bitE2_add (a b : E2) (j : ℕ) :
    bitE (bitE2 (a + b) j) = bitE (bitE2 a j) + bitE (bitE2 b j) :=
  (bitHom j).map_add a b

theorem bitE_bitE2_sum (s : Finset ℕ) (f : ℕ → E2) (j : ℕ) :
    bitE (bitE2 (∑ k ∈ s, f k) j) = ∑ k ∈ s, bitE (bitE2 (f k) j) :=
  map_sum (bitHom j) f s

theorem getLsbD_ofBits_two_pow (k i : ℕ) (hi : i < 64) :
    (K.ofBits (2 ^ k)).toBitVec.getLsbD i = decide (k = i) := by
  show (BitVec.ofNat 64 (2 ^ k)).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_true hi, Bool.true_and]

theorem bitE2_basisE2 {k j : ℕ} (hk : k < 128) (hj : j < 128) :
    bitE2 (basisE2 k) j = decide (k = j) := by
  unfold bitE2 basisE2
  by_cases hk64 : k < 64 <;> by_cases hj64 : j < 64
  · simp only [hk64, hj64, ite_true]
    exact getLsbD_ofBits_two_pow k j hj64
  · simp only [hk64, hj64, ite_true, ite_false]
    rw [toBitVec_zero_K]
    exact (by simp : BitVec.getLsbD (0 : BitVec 64) _ = false).trans (decide_eq_false (by (clear * - k j hk hj hk64 hj64; omega))).symm
  · simp only [hk64, hj64, ite_true, ite_false]
    rw [toBitVec_zero_K]
    exact (by simp : BitVec.getLsbD (0 : BitVec 64) _ = false).trans (decide_eq_false (by (clear * - k j hk hj hk64 hj64; omega))).symm
  · simp only [hk64, hj64, ite_false]
    rw [getLsbD_ofBits_two_pow _ _ (by (clear * - j k hj hj64; omega))]
    simp only [decide_eq_decide]
    (clear * - k j hk hj hk64 hj64; omega)

theorem ext_bitE2 {x y : E2} (h : ∀ j < 128, bitE2 x j = bitE2 y j) : x = y := by
  refine QuadraticAlgebra.ext (BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_))
    (BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_))
  · have := h i (by (clear * - i hi; omega))
    simpa [bitE2, hi] using this
  · have := h (i + 64) (by (clear * - i hi; omega))
    simpa [bitE2] using this

theorem bitE_basisE2 {k j : ℕ} (hk : k < 128) (hj : j < 128) :
    bitE (bitE2 (basisE2 k) j) = if k = j then 1 else 0 := by
  rw [bitE2_basisE2 hk hj]
  by_cases h : k = j <;> simp [h, bitE]

/-- **The expansion of `x ∈ E2` in the basis `β_k`.** -/
theorem expand_E2 (x : E2) : x = ∑ k ∈ range 128, if bitE2 x k then basisE2 k else 0 := by
  refine ext_bitE2 fun j hj ↦ bitE_injective ?_
  rw [bitE_bitE2_sum]
  have e : ∀ k ∈ range 128, bitE (bitE2 (if bitE2 x k then basisE2 k else 0) j) =
      if k = j then bitE (bitE2 x k) else 0 := by
    intro k hk
    have hk' := mem_range.1 hk
    by_cases hb : bitE2 x k
    · rw [ite_eq_left hb, bitE_basisE2 hk' hj, hb]
      rfl
    · rw [ite_eq_right hb, bitE2_zero]
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, Bool.eq_false_iff.2 hb]
      · rw [ite_eq_right hkj]
        rfl
  rw [sum_congr rfl e, sum_ite_eq', ite_eq_left (mem_range.2 hj)]

/-- **Multiplication on coordinates**: coordinate `j` of `x·y` is `Σ_k x_k·(coordinate j of β_k y)`. -/
theorem bitE_mul (x y : E2) (j : ℕ) :
    bitE (bitE2 (x * y) j) = ∑ k ∈ range 128, bitE (bitE2 x k) * bitE (bitE2 (basisE2 k * y) j) := by
  conv_lhs => rw [expand_E2 x]
  rw [sum_mul, bitE_bitE2_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  cases bitE2 x k
  · rw [ite_eq_right Bool.false_ne_true, zero_mul, bitE2_zero]
    simp [bitE]
  · rw [ite_eq_left rfl]
    simp [bitE]

/-! ### Generic sums and `eq` at even and odd indices -/

private theorem foldl_mul_eq {R : Type*} [CommMonoid R] :
    ∀ (a : R) (l : List R), l.foldl (· * ·) a = a * l.foldl (· * ·) 1
  | a, [] => by simp
  | a, x :: l => by
    rw [List.foldl_cons, List.foldl_cons, foldl_mul_eq (a * x) l, foldl_mul_eq (1 * x) l, one_mul,
      mul_assoc]

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ N : ℕ,
    ∑ n ∈ range (2 * N), f n = ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_two_mul f N,
      sum_range_succ, add_assoc]

theorem sum_range_pow_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ n ∈ range (2 ^ (m + 1)), f n = ∑ k ∈ range (2 ^ m), (f (2 * k) + f (2 * k + 1)) := by
  rw [pow_succ', sum_range_two_mul]

theorem eqAt_two_mul (a : E) (l : List E) (k : ℕ) : eqAt (a :: l) (2 * k) = (1 + a) * eqAt l k := by
  rw [LeanVM.Protocol.KeccakGkr.eqAt_cons, ite_eq_right (by (clear * - k; omega)),
    show 2 * k / 2 = k by (clear * - k; omega)]

theorem eqAt_two_mul_add_one (a : E) (l : List E) (k : ℕ) :
    eqAt (a :: l) (2 * k + 1) = a * eqAt l k := by
  rw [LeanVM.Protocol.KeccakGkr.eqAt_cons, ite_eq_left (by (clear * - k; omega)),
    show (2 * k + 1) / 2 = k by (clear * - k; omega)]

theorem eqAtF_cons {F : Type} [Field F] (a : F) (l : List F) (n : ℕ) :
    eqAtF (a :: l) n = (if n % 2 = 1 then a else 1 + a) * eqAtF l (n / 2) := rfl

theorem eqAtF_two_mul {F : Type} [Field F] (a : F) (l : List F) (k : ℕ) :
    eqAtF (a :: l) (2 * k) = (1 + a) * eqAtF l k := by
  rw [eqAtF_cons, ite_eq_right (by (clear * - k; omega)), show 2 * k / 2 = k by (clear * - k; omega)]

theorem eqAtF_two_mul_add_one {F : Type} [Field F] (a : F) (l : List F) (k : ℕ) :
    eqAtF (a :: l) (2 * k + 1) = a * eqAtF l k := by
  rw [eqAtF_cons, ite_eq_left (by (clear * - k; omega)),
    show (2 * k + 1) / 2 = k by (clear * - k; omega)]

/-! ## The row switch -/

/-- **Row `j = i + 64h`** of the slice values: the `K` word whose bit `i'` is coordinate `j` of `s_{i'}`. -/
def rowWord (sv : List E2) (j : ℕ) : K :=
  K.ofBits ((List.range 64).foldl (fun acc i ↦ if bitE2 (sv.getD i 0) j then acc + 2 ^ i else acc) 0)

/-- The switched target `Σ_j eq(r'', j)·t_j`. -/
def rowTarget (rr : List E) (sv : List E2) : E :=
  ∑ j ∈ range 128, eqAt rr j * ofK (rowWord sv j)

/-- One factor of `Π_l (1 + 1⊗z_l + r_l⊗1)` on a coordinate vector (basis `1 ⊗ β_j` over `E3`):
`v ↦ (1 + r_l)·v + M_{z_l} v`, `(M_z v)_j = Σ_k [coordinate j of β_k z]·v_k`. -/
def tensorStep (v : List E) (zr : E2 × E) : List E :=
  (List.range 128).map fun j ↦
    (1 + zr.2) * v.getD j 0 +
      ∑ k ∈ range 128, if bitE2 (basisE2 k * zr.1) j then v.getD k 0 else 0

/-- **`V`'s tensor coordinates**: `Π_l (1 + 1⊗z_l + r_l⊗1)` in `E3 ⊗_{F₂} E2`, as its 128 `E3`
coordinates in the basis `1 ⊗ β_j`, from `1 = 1 ⊗ β_0`. -/
def tensorW (z : List E2) (r : List E) : List E :=
  (List.zip z r).foldl tensorStep ((List.range 128).map fun j ↦ if j = 0 then 1 else 0)

/-- The switched weight's extension at `r`: `Σ_j eq(r'', j)·tensorW z r j`. -/
def rowWeight (z : List E2) (rr r : List E) : E :=
  ∑ j ∈ range 128, eqAt rr j * (tensorW z r).getD j 0

/-- **The row switch**: seven `E3` samples `r''`, then the switched claim's value and weight. -/
def rowSwitch (z sv : List E2) : VerifierProgram (E × (List E → E)) :=
  VerifierProgram.sampleChallenges 7 >>= fun rr ↦ pure (rowTarget rr sv, rowWeight z rr)

/-- **The slice claims at `E2`**: `s_i = Σ_u [bit i of col(u)]·eq(z, u)` for the 64 bits. -/
def SlicesTrueE2 (col : ℕ → K) (z sv : List E2) : Prop :=
  sv.length = 64 ∧ ∀ i < 64,
    sv.getD i 0 = ∑ n ∈ range (2 ^ z.length),
      if (col n).toBitVec.getLsbD i then eqAtF z n else 0

/-- **The switched claim on the column**: `value = Σ_u W(u)·col(u)` over the `m` variables. -/
def RowColTrue (m : ℕ) (col : ℕ → K) (res : E × (List E → E)) : Prop :=
  res.1 = ∑ n ∈ range (2 ^ m), res.2 (boolPoint m n) * ofK (col n)

/-! ### The fold of `tensorStep` -/

private theorem getD_map_range (f : ℕ → E) {N k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem getD_tensorStep (v : List E) (zr : E2 × E) {k : ℕ} (hk : k < 128) :
    (tensorStep v zr).getD k 0 = (1 + zr.2) * v.getD k 0 +
      ∑ k' ∈ range 128, if bitE2 (basisE2 k' * zr.1) k then v.getD k' 0 else 0 :=
  getD_map_range _ hk

/-- The `M_z` part of a step on coordinates: `Σ_k (M_z v)_k·(coordinate j of β_k y) =
Σ_k v_k·(coordinate j of β_k z y)`. -/
theorem sum_Mz (v : List E) (zl y : E2) (j : ℕ) :
    ∑ k ∈ range 128, (∑ k' ∈ range 128, if bitE2 (basisE2 k' * zl) k then v.getD k' 0 else 0) *
        bitE (bitE2 (basisE2 k * y) j) =
      ∑ k' ∈ range 128, v.getD k' 0 * bitE (bitE2 (basisE2 k' * (zl * y)) j) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k' _ ↦ ?_
  rw [← mul_assoc, bitE_mul, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hb : bitE2 (basisE2 k' * zl) k
  · rw [ite_eq_left hb, hb]
    simp [bitE]
  · rw [ite_eq_right hb, Bool.eq_false_iff.2 hb]
    simp [bitE]

/-- **The fold of `tensorStep`** from any start vector `v`. -/
theorem foldl_tensorStep : ∀ (z : List E2) (r : List E) (v : List E), r.length = z.length →
    ∀ j < 128, ((List.zip z r).foldl tensorStep v).getD j 0 =
      ∑ n ∈ range (2 ^ z.length), eqAt r n *
        ∑ k ∈ range 128, v.getD k 0 * bitE (bitE2 (basisE2 k * eqAtF z n) j)
  | [], [], v, _, j, hj => by
    simp only [List.zip_nil_left, List.foldl_nil, List.length_nil, pow_zero, sum_range_one,
      LeanVM.Protocol.KeccakGkr.eqAt_nil, one_mul]
    have e : ∀ k ∈ range 128, v.getD k 0 * bitE (bitE2 (basisE2 k * eqAtF [] 0) j) =
        if k = j then v.getD k 0 else 0 := by
      intro k hk
      rw [show eqAtF ([] : List E2) 0 = 1 from rfl, mul_one, bitE_basisE2 (mem_range.1 hk) hj]
      split_ifs <;> simp
    rw [sum_congr rfl e, sum_ite_eq', ite_eq_left (mem_range.2 hj)]
  | zl :: z, rl :: r, v, h, j, hj => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_tensorStep z r _ (by simpa using h) j hj,
      List.length_cons, sum_range_pow_succ]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [eqAt_two_mul, eqAt_two_mul_add_one, eqAtF_two_mul, eqAtF_two_mul_add_one]
    have h1 : ∀ k, bitE (bitE2 (basisE2 k * ((1 + zl) * eqAtF z n)) j) =
        bitE (bitE2 (basisE2 k * eqAtF z n) j) + bitE (bitE2 (basisE2 k * (zl * eqAtF z n)) j) := by
      intro k
      rw [show basisE2 k * ((1 + zl) * eqAtF z n) = basisE2 k * eqAtF z n + basisE2 k * (zl * eqAtF z n)
        by ring, bitE_bitE2_add]
    have h2 : ∑ k ∈ range 128, (tensorStep v (zl, rl)).getD k 0 * bitE (bitE2 (basisE2 k * eqAtF z n) j) =
        (1 + rl) * ∑ k ∈ range 128, v.getD k 0 * bitE (bitE2 (basisE2 k * eqAtF z n) j) +
          ∑ k ∈ range 128, v.getD k 0 * bitE (bitE2 (basisE2 k * (zl * eqAtF z n)) j) := by
      rw [sum_congr rfl fun k hk ↦ by rw [getD_tensorStep v _ (mem_range.1 hk)], ← sum_Mz]
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    simp only [h1, mul_add, sum_add_distrib]
    rw [h2]
    linear_combination (-eqAt r n * rl * ∑ k ∈ range 128, v.getD k 0 *
      bitE (bitE2 (basisE2 k * (zl * eqAtF z n)) j)) * LeanVM.Protocol.Whir.Complete.two_eq_zero_E
  | [], _ :: _, _, h, _, _ => absurd h (by simp)
  | _ :: _, [], _, h, _, _ => absurd h (by simp)

theorem basisE2_zero : basisE2 0 = 1 := by
  unfold basisE2
  rw [ite_eq_left (by norm_num)]
  rfl

/-- **Statement 9 (`tensorW_eq`), the row weight**: `V`'s tensor coordinates are `tensor_repr`'s
`Σ_u eq(r, u)·ε_j(u)`, `ε_j(u)` coordinate `j` of `eq(z, u)`. -/
theorem tensorW_eq (z : List E2) (r : List E) (hr : r.length = z.length) {j : ℕ} (hj : j < 128) :
    (tensorW z r).getD j 0 =
      ∑ n ∈ range (2 ^ z.length), eqAt r n * bitE (bitE2 (eqAtF z n) j) := by
  rw [tensorW, foldl_tensorStep z r _ hr j hj]
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  have e : ∀ k ∈ range 128, ((List.range 128).map fun j ↦ if j = 0 then (1 : E) else 0).getD k 0 *
      bitE (bitE2 (basisE2 k * eqAtF z n) j) = if k = 0 then bitE (bitE2 (eqAtF z n) j) else 0 := by
    intro k hk
    rw [getD_map_range _ (mem_range.1 hk)]
    by_cases h0 : k = 0
    · rw [ite_eq_left h0, ite_eq_left h0, h0, basisE2_zero, one_mul, one_mul]
    · rw [ite_eq_right h0, ite_eq_right h0, zero_mul]
  rw [sum_congr rfl e, sum_ite_eq', ite_eq_left (mem_range.2 (by norm_num))]

/-- The row weight is multiaffine in the point. -/
theorem isMultiaffine_rowWeight (z : List E2) (rr : List E) :
    IsMultiaffine z.length (rowWeight z rr) := by
  refine isMultiaffine_congr (isMultiaffine_sum_eqAt _ (2 ^ z.length)
    fun n ↦ ∑ j ∈ range 128, eqAt rr j * bitE (bitE2 (eqAtF z n) j)) fun l hl ↦ ?_
  rw [rowWeight, sum_congr rfl fun j hj ↦ by rw [tensorW_eq z l hl (mem_range.1 hj)]]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ ↦ sum_congr rfl fun j _ ↦ by ring

/-! ### The row switch on the cube: transposition and the switched claim -/

/-- The bits of the word `Σ_{i < N, b i} 2^i`. -/
theorem testBit_foldl_bits (b : ℕ → Bool) : ∀ N : ℕ,
    (List.range N).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0 < 2 ^ N ∧
      ∀ i, ((List.range N).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0).testBit i =
        (decide (i < N) && b i)
  | 0 => ⟨by simp, fun i ↦ by simp⟩
  | N + 1 => by
    obtain ⟨hlt, hbit⟩ := testBit_foldl_bits b N
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set f := (List.range N).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0
    by_cases hN : b N
    · rw [ite_eq_left hN]
      refine ⟨by rw [pow_succ]; (clear * - f N b hlt; omega), fun i ↦ ?_⟩
      rw [show f + 2 ^ N = 2 ^ N * 1 + f by ring, Nat.testBit_two_pow_mul_add 1 hlt]
      by_cases hi : i < N
      · rw [ite_eq_left hi, hbit i]
        simp [hi, show i < N + 1 by (clear * - i N b hi; omega)]
      · rw [ite_eq_right hi]
        by_cases hiN : i = N
        · subst hiN
          simp [hN]
        · rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by (clear * - i N b hi hiN; omega)))]
          simp only [show ¬ i < N + 1 by (clear * - i N b hi hiN; omega), decide_false, Bool.false_and]
    · rw [ite_eq_right hN]
      refine ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by (clear * - N b; omega))), fun i ↦ ?_⟩
      rw [hbit i]
      by_cases hi : i < N
      · simp [hi, show i < N + 1 by (clear * - i N b hi; omega)]
      · by_cases hiN : i = N
        · subst hiN
          simp [hN]
        · simp only [show ¬ i < N by (clear * - hi; omega), show ¬ i < N + 1 by (clear * - i N b hi hiN; omega), decide_false, Bool.false_and]

/-- Bit `i` of row `j` is coordinate `j` of `s_i`. -/
theorem rowWord_bit (sv : List E2) {i : ℕ} (hi : i < 64) (j : ℕ) :
    (rowWord sv j).toBitVec.getLsbD i = bitE2 (sv.getD i 0) j := by
  show (BitVec.ofNat 64 _).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, (testBit_foldl_bits (fun i ↦ bitE2 (sv.getD i 0) j) 64).2 i]
  simp [hi]

/-- Bit `i` of a word of `K` as an additive map into `E`. -/
def bitKHom (i : ℕ) : K →+ E where
  toFun a := bitE (a.toBitVec.getLsbD i)
  map_zero' := by
    rw [toBitVec_zero_K]
    simp [bitE]
  map_add' a b := by
    simp only [BF64.add_def, BF64.toBitVec_ofBitVec, BitVec.getLsbD_xor, bitE_xor]

theorem bitE_getLsbD_sum (s : Finset ℕ) (f : ℕ → K) (i : ℕ) :
    bitE ((∑ n ∈ s, f n).toBitVec.getLsbD i) = ∑ n ∈ s, bitE ((f n).toBitVec.getLsbD i) :=
  map_sum (bitKHom i) f s

/-- **The true row `j`**: `Σ_u ε_j(u)·col(u)`, `ε_j(u)` coordinate `j` of `eq(z, u)`. -/
def trueRowE2 (col : ℕ → K) (z : List E2) (j : ℕ) : K :=
  ∑ n ∈ range (2 ^ z.length), if bitE2 (eqAtF z n) j then col n else 0

/-- The row errors, in `E`. -/
def rowErr (col : ℕ → K) (z sv : List E2) (j : ℕ) : E := ofK (rowWord sv j - trueRowE2 col z j)

/-- **Transposition**: rows equal to their true values make the slice claims true. -/
theorem slices_of_rows (col : ℕ → K) (z sv : List E2) (hsv : sv.length = 64)
    (h : ∀ j < 128, rowWord sv j = trueRowE2 col z j) : SlicesTrueE2 col z sv := by
  refine ⟨hsv, fun i hi ↦ ext_bitE2 fun j hj ↦ bitE_injective ?_⟩
  rw [← rowWord_bit sv hi j, h j hj, trueRowE2, bitE_getLsbD_sum, bitE_bitE2_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  cases hb : bitE2 (eqAtF z n) j <;> cases hc : (col n).toBitVec.getLsbD i <;>
    simp [hb, hc, bitE2_zero]

theorem slices_of_zeroOn (col : ℕ → K) (z sv : List E2) (hsv : sv.length = 64)
    (h : LeanVM.Protocol.KeccakGkr.ZeroOn (rowErr col z sv) [] 7) : SlicesTrueE2 col z sv := by
  rw [LeanVM.Protocol.KeccakGkr.zeroOn_nil] at h
  refine slices_of_rows col z sv hsv fun j hj ↦ ?_
  have h0 := h j (by norm_num; exact hj)
  rw [rowErr, show ofK (rowWord sv j - trueRowE2 col z j) =
    algebraMap K E (rowWord sv j - trueRowE2 col z j) from rfl, map_sub, sub_eq_zero] at h0
  exact (algebraMap K E).injective h0

/-- Equality weights at a cube point: the indicator of the index. -/
theorem eqAt_boolPoint : ∀ (m n n' : ℕ), n < 2 ^ m → n' < 2 ^ m →
    eqAt (boolPoint m n) n' = if n' = n then 1 else 0
  | 0, n, n', hn, hn' => by
    rw [show n = 0 by simpa using hn, show n' = 0 by simpa using hn']
    simp
  | m + 1, n, n', hn, hn' => by
    rw [pow_succ] at hn hn'
    rw [LeanVM.Protocol.Whir.Complete.boolPoint_succ, LeanVM.Protocol.KeccakGkr.eqAt_cons,
      eqAt_boolPoint m (n / 2) (n' / 2) (by (clear * - n m n' hn; omega)) (by (clear * - n' m n hn'; omega)), Nat.testBit_zero]
    have e : (n' = n) ↔ (n' / 2 = n / 2 ∧ (n' % 2 = 1 ↔ n % 2 = 1)) := by (clear * - n' n m; omega)
    by_cases hq : n' / 2 = n / 2 <;> by_cases ha : n % 2 = 1 <;> by_cases hb : n' % 2 = 1 <;>
      simp [e, ha, hb, hq, LeanVM.Protocol.Whir.Complete.one_add_one_E]

/-- The switched weight on the cube: `W(n) = Σ_j eq(r'', j)·ε_j(n)`. -/
theorem rowWeight_boolPoint (z : List E2) (rr : List E) {n : ℕ} (hn : n < 2 ^ z.length) :
    rowWeight z rr (boolPoint z.length n) =
      ∑ j ∈ range 128, eqAt rr j * bitE (bitE2 (eqAtF z n) j) := by
  unfold rowWeight
  refine sum_congr rfl fun j hj ↦ ?_
  rw [tensorW_eq z _ (LeanVM.Protocol.Whir.Complete.length_boolPoint _ _) (mem_range.1 hj)]
  congr 1
  rw [sum_congr rfl fun n' hn' ↦ by rw [eqAt_boolPoint _ _ _ hn (mem_range.1 hn')]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (mem_range.2 hn)]

theorem ofK_trueRowE2 (col : ℕ → K) (z : List E2) (j : ℕ) :
    ofK (trueRowE2 col z j) = ∑ n ∈ range (2 ^ z.length), bitE (bitE2 (eqAtF z n) j) * ofK (col n) := by
  rw [trueRowE2, show ofK (∑ n ∈ range (2 ^ z.length), if bitE2 (eqAtF z n) j then col n else 0) =
    algebraMap K E (∑ n ∈ range (2 ^ z.length), if bitE2 (eqAtF z n) j then col n else 0) from rfl,
    map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hb : bitE2 (eqAtF z n) j
  · rw [ite_eq_left hb, hb, show bitE true = 1 from rfl, one_mul]
    rfl
  · rw [ite_eq_right hb, Bool.eq_false_iff.2 hb, show bitE false = 0 from rfl, zero_mul, map_zero]

/-- **The switched claim** on the column makes the batched row errors vanish at `r''`. -/
theorem zeroOn_of_rowCol (col : ℕ → K) (z sv : List E2) (rr : List E) (hrr : rr.length = 7)
    (h : RowColTrue z.length col (rowTarget rr sv, rowWeight z rr)) :
    LeanVM.Protocol.KeccakGkr.ZeroOn (rowErr col z sv) rr 7 := by
  rw [LeanVM.Protocol.KeccakGkr.zeroOn_full _ hrr]
  unfold RowColTrue at h
  dsimp only at h
  rw [sum_congr rfl fun n hn ↦ by rw [rowWeight_boolPoint z rr (mem_range.1 hn)]] at h
  have h2 : ∑ n ∈ range (2 ^ z.length),
      (∑ j ∈ range 128, eqAt rr j * bitE (bitE2 (eqAtF z n) j)) * ofK (col n) =
        ∑ j ∈ range 128, eqAt rr j * ofK (trueRowE2 col z j) := by
    simp only [ofK_trueRowE2, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun n _ ↦ by ring
  rw [h2, rowTarget] at h
  rw [show (2 : ℕ) ^ 7 = 128 from rfl]
  have e : ∀ j, rowErr col z sv j = ofK (rowWord sv j) - ofK (trueRowE2 col z j) := fun j ↦
    map_sub (algebraMap K E) _ _
  simp only [e, mul_sub, sum_sub_distrib]
  rw [h, sub_self]

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **Statement 8 (`rowSwitchSpec`)**: the row switch, from doom of the slice claims at `z` to doom of
the switched claim on the column; the seven samples escape at `L₀/|E3|` each (one group), lead
`7·L₀/|E3| + T`. -/
theorem rowSwitchSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (col : β → ℕ → K)
    (R : β → Prop) (z sv : List E2) (hsv : sv.length = 64) :
    Nonempty (Spec (rowSwitch z sv) (Doomed C (fun q ↦ SlicesTrueE2 (col q) z sv ∧ R q))
      (fun res h ↦ Doomed C (fun q ↦ RowColTrue z.length (col q) res ∧ R q) h) εmax
      ((∑ _i ∈ range 7, (L₀ : ℝ≥0∞) * errE 1) + T) T) := by
  refine ⟨Spec.congr (p := VerifierProgram.sampleChallenges 7 >>= fun rr ↦
      VerifierProgram.ret (rowTarget rr sv, rowWeight z rr)) rfl ?_⟩
  refine ((Lvm.KG.zeroSpec (n := 7) (m := 7) (εmax := εmax) (T := T) hst hcard
      (fun q ↦ rowErr (col q) z sv) R le_rfl).mono
      (fun _ hd q hq ⟨hz, hR⟩ ↦ hd q hq ⟨slices_of_zeroOn (col q) z sv hsv hz, hR⟩)
      (fun _ _ h ↦ h) le_rfl (by rw [sum_const, card_range, nsmul_eq_mul]) le_rfl).bind'
    fun rr ↦ (Spec.ret _).mono (fun _ hd q hq ⟨hc, hR⟩ ↦ hd.2 q hq ⟨zeroOn_of_rowCol (col q) z sv rr hd.1 hc, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Doom

/-! ## Word claims -/

/-- **`V`'s word weight**: `Π_l (z_l·r_l + (1 + z_l)(1 + r_l))` in `Quad Ext3`. -/
def wordW (z : List E2) (r : List E) : E6 :=
  (List.zipWith (fun zl rl ↦ e2ToE6 zl * Quad.C rl + (1 + e2ToE6 zl) * (1 + Quad.C rl)) z r).foldl
    (· * ·) 1

/-- **The two block claims of an `E2` word claim** `f̃(z) = v` on the block `blk`: weights the
coordinates of `wordW z`, values the coordinates of `v`. -/
def wordClaimsE2 (blk : Lvm.VEq.VPlacement) (z : List E2) (v : E2) :
    Lvm.VEq.BClaim × Lvm.VEq.BClaim :=
  (⟨blk, fun x ↦ (wordW z x).re, ofK v.re⟩, ⟨blk, fun x ↦ (wordW z x).im, ofK v.im⟩)

/-- A block claim on a column given by its words: `Σ_n w(n)·col(index + n) = value`. -/
def BHolds (c : Lvm.VEq.BClaim) (col : ℕ → K) : Prop :=
  ∑ n ∈ range (2 ^ c.block.variableCount), c.weight (boolPoint c.block.variableCount n) *
    ofK (col (c.block.index + n)) = c.value

/-! ### Helpers for the word claims -/

theorem wordW_cons (zl : E2) (z : List E2) (rl : E) (r : List E) :
    wordW (zl :: z) (rl :: r) =
      (e2ToE6 zl * algebraMap E E6 rl + (1 + e2ToE6 zl) * (1 + algebraMap E E6 rl)) * wordW z r := by
  unfold wordW
  rw [List.zipWith_cons_cons, List.foldl_cons, foldl_mul_eq, one_mul]
  rfl

theorem wordW_nil (r : List E) : wordW [] r = 1 := by
  unfold wordW
  rw [List.zipWith_nil_left, List.foldl_nil]

theorem e2ToE6_re (y : E2) : (e2ToE6 y).re = ofK y.re := rfl

theorem e2ToE6_im (y : E2) : (e2ToE6 y).im = ofK y.im := rfl

/-- `Σ_n a_n·y_n` in `E6` (`a_n ∈ E3`, `y_n ∈ E2`) in coordinates. -/
theorem e6_sum_eq (a : ℕ → E) (y : ℕ → E2) (N : ℕ) :
    (∑ n ∈ range N, algebraMap E E6 (a n) * e2ToE6 (y n) : E6) =
      ⟨∑ n ∈ range N, a n * ofK (y n).re, ∑ n ∈ range N, a n * ofK (y n).im⟩ := by
  induction N with
  | zero => simp only [sum_range_zero]; rfl
  | succ N ih =>
    rw [sum_range_succ, ih]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [sum_range_succ, QuadraticAlgebra.re_add]
      rw [mul_comm (algebraMap E E6 (a N)), ← Quad.C_eq_algebraMap, Quad.re_mul_C, mul_comm,
        e2ToE6_re]
    · simp only [sum_range_succ, QuadraticAlgebra.im_add]
      rw [mul_comm (algebraMap E E6 (a N)), ← Quad.C_eq_algebraMap, Quad.im_mul_C, mul_comm,
        e2ToE6_im]

theorem wordW_eq_sum : ∀ (z : List E2) (r : List E), r.length = z.length →
    wordW z r = ∑ n ∈ range (2 ^ z.length), algebraMap E E6 (eqAt r n) * e2ToE6 (eqAtF z n)
  | [], [], _ => by simp [wordW_nil, eqAtF]
  | zl :: z, rl :: r, h => by
    rw [wordW_cons, wordW_eq_sum z r (by simpa using h), List.length_cons, sum_range_pow_succ,
      mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eqAt_two_mul, eqAt_two_mul_add_one, eqAtF_two_mul, eqAtF_two_mul_add_one]
    simp only [map_mul, map_add, map_one]
    ring
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

theorem one_add_one_E6 : (1 : E6) + 1 = 0 := by
  rw [← map_one (algebraMap E E6), ← map_add, LeanVM.Protocol.Whir.Complete.one_add_one_E, map_zero]

theorem wordW_boolPoint : ∀ (z : List E2) (n : ℕ),
    wordW z (boolPoint z.length n) = e2ToE6 (eqAtF z n)
  | [], n => by simp [wordW_nil, eqAtF]
  | zl :: z, n => by
    rw [List.length_cons, LeanVM.Protocol.Whir.Complete.boolPoint_succ, wordW_cons, wordW_boolPoint z,
      eqAtF_cons, map_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_right (by simp [Nat.testBit_zero, h]),
        ite_eq_right (by (clear * - n h; omega))]
      simp
    · rw [ite_eq_left (by simp [Nat.testBit_zero, h]), ite_eq_left h,
        map_one, one_add_one_E6]
      simp

/-- **Statement 9 (`wordClaimE2`)**: an `E2` word claim on the block is its two block claims. -/
theorem wordClaimE2 (blk : Lvm.VEq.VPlacement) (z : List E2) (hz : z.length = blk.variableCount)
    (v : E2) (col : ℕ → K) :
    (∑ n ∈ range (2 ^ z.length), eqAtF z n * Quad.C (col (blk.index + n)) = v) ↔
      (BHolds (wordClaimsE2 blk z v).1 col ∧ BHolds (wordClaimsE2 blk z v).2 col) := by
  simp only [BHolds, wordClaimsE2]
  rw [← hz]
  simp only [wordW_boolPoint, e2ToE6_re, e2ToE6_im]
  have hre : (∑ n ∈ range (2 ^ z.length), eqAtF z n * Quad.C (col (blk.index + n))).re =
      ∑ n ∈ range (2 ^ z.length), (eqAtF z n).re * col (blk.index + n) := by
    rw [← QuadraticAlgebra.reₗ_apply (R := K), map_sum]
    exact sum_congr rfl fun n _ ↦ Quad.re_mul_C _ _
  have him : (∑ n ∈ range (2 ^ z.length), eqAtF z n * Quad.C (col (blk.index + n))).im =
      ∑ n ∈ range (2 ^ z.length), (eqAtF z n).im * col (blk.index + n) := by
    rw [← QuadraticAlgebra.imₗ_apply (R := K), map_sum]
    exact sum_congr rfl fun n _ ↦ Quad.im_mul_C _ _
  have hE : ∀ (f : ℕ → K) (w : K),
      (∑ n ∈ range (2 ^ z.length), ofK (f n) * ofK (col (blk.index + n)) = ofK w) ↔
        ∑ n ∈ range (2 ^ z.length), f n * col (blk.index + n) = w := by
    intro f w
    have e : ∑ n ∈ range (2 ^ z.length), ofK (f n) * ofK (col (blk.index + n)) =
        algebraMap K E (∑ n ∈ range (2 ^ z.length), f n * col (blk.index + n)) := by
      rw [map_sum]
      exact sum_congr rfl fun n _ ↦ (map_mul (algebraMap K E) _ _).symm
    rw [e]
    exact (algebraMap K E).injective.eq_iff
  rw [QuadraticAlgebra.ext_iff, hre, him, hE, hE]

/-- **Statement 9, the word weight** (`tensorSwitch_E2`): `wordW`'s coordinates are the extensions
of the two coordinates of `eq(z, ·)`. -/
theorem wordW_eq (z : List E2) (r : List E) (hr : r.length = z.length) :
    wordW z r = ⟨∑ n ∈ range (2 ^ z.length), eqAt r n * ofK (eqAtF z n).re,
      ∑ n ∈ range (2 ^ z.length), eqAt r n * ofK (eqAtF z n).im⟩ := by
  rw [wordW_eq_sum z r hr, e6_sum_eq]

/-- Both word weights are multiaffine. -/
theorem isMultiaffine_wordW (z : List E2) :
    IsMultiaffine z.length (fun x ↦ (wordW z x).re) ∧ IsMultiaffine z.length (fun x ↦ (wordW z x).im) := by
  refine ⟨isMultiaffine_congr (isMultiaffine_sum_eqAt _ (2 ^ z.length) fun n ↦ ofK (eqAtF z n).re) fun l hl ↦ ?_,
    isMultiaffine_congr (isMultiaffine_sum_eqAt _ (2 ^ z.length) fun n ↦ ofK (eqAtF z n).im) fun l hl ↦ ?_⟩
  · rw [wordW_eq z l hl]
  · rw [wordW_eq z l hl]

end Lvm.E2V
end BroadLvmE2VSwitch

section BroadLvmE2VProg
-- New for lvm2 S1 (E2-F, E2F-V): the `E2` front's verifier programs (stage S2GF): the tape caller (T1–T4:
-- zero test, 25 scalars, the `24 × 1` Keccak GKR, the chain wiring, `D`'s slot reduction, the row switch),
-- written as the `E3` programs of `LvmVCore`/`LvmKeccakCandidate`/`LvmKeccakCallerTape`/`LvmWireSpec` with
-- `E2` scalars (`e2Read`), ground challenges (`e2Sample`, `g` by the group numerator) and separators.



/-!
# The `E2` front's programs: the tape caller

Every scalar is an `E2` read (16 B), every challenge a ground `E2` challenge with its own nonce,
`g` by the group's numerator `c` (S2GF's `FRONT_G_MIN`): `gC1 = 1`, `gC2 = 2`, `gC3 = 2`, `gC46 = 6`.
One separator before the first nonce (`tapeProgE2`'s start) and one after each layer's `U`. The
row switch (seven `E3` samples) replaces the Frobenius ring switch.

The algebra (claims, kernels, instance weights, the linear map's transpose, the wiring evaluators)
is `LvmVCore`'s and `LvmWireKernel`'s over a field `F` with `K → F` (`algebraMap`), used at `E2`.

| program | `E3` original | groups (`c`) |
|---|---|---|
| `verifyKeccakLayerE2` | `verifyKeccakLayerS` | `s` 46, pack rounds 3, position rounds 3, `β` 2 |
| `tapeGkrE2` | `tapeGkr` | lanes 1 |
| `slotProgE2` | `slotProg` | slot rounds 2; the row switch |
| `wireChProgE2` | `wireChProg` | wire rounds 2 |
| `tapeProgE2` | `tapeProg` | `r` 1 |
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## Grinding bits by numerator (S2GF `FRONT_G_MIN`) -/

/-- `c = 1`: coordinates (`r`, lanes, instance, `ρ`, `λ`). -/
abbrev gC1 : ℕ := 1
/-- `c = 2`: degree-2 rounds and `β`. -/
abbrev gC2 : ℕ := 2
/-- `c = 3`: pack and position rounds. -/
abbrev gC3 : ℕ := 2
/-- `c = 46`: the RMFE point `s` (`ζ`). -/
abbrev gC46 : ℕ := 6

/-! ## The algebra over `F` -/

section Alg

variable {F : Type} [Field F] [Algebra K F]

/-- A word of `K` in `F`. -/
abbrev kF (a : K) : F := algebraMap K F a

/-- `eOfNat` over `F`. -/
abbrev nF (n : ℕ) : F := kF (K.ofBits n)

/-- A bit in `F`. -/
def bitF (b : Bool) : F := if b then 1 else 0

/-- `Claim` (`keccak.rs:70-75`) over `F`. -/
structure KClaim (F : Type) where
  /-- The claimed value. -/
  value : F
  /-- The weight of each instance of a pack. -/
  mu : List F
  /-- The point: a pack index, then a segment index. -/
  point : List F
  /-- The weight of each bit position. -/
  weights : List F

/-- `instance_weights(s)` over `F` (`keccakInstanceWeights`): the RMFE embedding's unit vectors at `s`. -/
def instWeightsF (s : F) : List F :=
  let sPowers := powersF s embedBits
  rmfeEmbed.map fun e ↦
    sumF ((List.range embedBits).filterMap fun b ↦ if e.testBit b then some (sPowers.getD b 0) else none)

/-- `linear_transpose(w)` over `F` (`keccakLinearTranspose`). -/
def linearTransposeF (w : List F) : List F :=
  let w := w.toArray
  let g : Array F := (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns : Array F := ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumF ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

/-- The first claim's position weights (`firstWeights`): lane `j / 64`'s weight times `x^(j mod 64)`. -/
def firstWeightsF (lanesPt : List F) : List F :=
  (List.range keccakBits).map fun j ↦ (eqKernelF lanesPt).getD (j / 64) 0 * nF (2 ^ (j % 64))

/-- The layer's projection of the product polynomial on the claim's instance weights. -/
def projectedF (claim : KClaim F) (product : List F) : F :=
  sumF ((List.range productBits).map fun c ↦
    sumF ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)

/-- The layer's `ι` correction at the shape `sh` (`verifyKeccakLayerS`: segment `m`'s round
`depth·(m + 1) − step − 1`, weighted by `eq(point ≫ packBits, m)`). -/
def iotaSF (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim F) : F :=
  let segments := eqKernelF (claim.point.drop (logSteps - 4))
  sumF ((List.range sh.segments).map fun segment ↦
    let constant := keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumF ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))

/-- The first claim at the shape `sh` (`firstClaimS`). -/
def firstClaimSF (sh : LeanVM.Protocol.KeccakGkr.Shape) (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD (sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, firstWeightsF lanesPt⟩

/-- `open`'s weights (`keccakSlotWeights`): a claim's weight on each `(slot, z)`, scaled by the segment. -/
def slotWeightsF (logSteps : ℕ) (claim : KClaim F) (first count : ℕ) : List (List F) :=
  let segments := eqKernelF (claim.point.drop (logSteps - 4))
  let weights := claim.weights.toArray
  let rows : Array (Array F) := (List.range count).foldl (fun rows segment ↦
    (List.range keccakBits).foldl (fun rows j ↦
      rows.modify (25 * (first + segment) + j / 64) fun row ↦
        row.setIfInBounds (j % 64) (segments.getD segment 0 * weights.getD j 0)) rows)
    (Array.replicate (2 ^ qkeccakSlotBits) (Array.replicate 64 0))
  rows.toList.map Array.toList

/-- The slot rows folded by the slot point (`keccakOpen`'s fold). -/
def foldRowsF (slot : List F) (rows : List (List F)) : List F :=
  (slot.foldl (fun rows challenge ↦
    (List.range (rows.length / 2)).map fun i ↦
      List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) rows).headD []

/-! ### The wiring kernels over `F` (`LvmWireKernel`, `LvmWireSpec`) -/

/-- `ι(i) = eq(ρ, i ≫ 4)·μ[i & 15]`. -/
def iotaF (ρ μ : List F) (i : ℕ) : F := eqAtF ρ (i / 16) * μ.getD (i % 16) 0

/-- The equality weight of one bit. -/
def eqBitF (a : F) (b : Bool) : F := if b then a else 1 + a

/-- The `MS` automaton's value vector over `F`. -/
structure MS4F (F : Type) where
  v00 : F
  v01 : F
  v10 : F
  v11 : F

/-- Entry `(c, s)`. -/
def MS4F.get (q : MS4F F) : Bool → Bool → F
  | false, false => q.v00
  | false, true => q.v01
  | true, false => q.v10
  | true, true => q.v11

/-- One bit of `MS` (`msStep`). -/
def msStepF (a r : F) (tb : Bool) (q : MS4F F) : MS4F F :=
  let f : Bool → Bool → F := fun c s =>
    (1 + a) * eqBitF r c * q.get false (Lvm.WK.nextS c s tb) +
      a * eqBitF r (!c) * q.get c (Lvm.WK.nextS (!c) s tb)
  ⟨f false false, f false true, f true false, f true true⟩

/-- The automaton over the high bits (`msTail`). -/
def msTailF : List F → List F → ℕ → MS4F F
  | a :: σ, r :: ρ, t => msStepF a r (t % 2 == 1) (msTailF σ ρ (t / 2))
  | _, _, t => ⟨1, if 1 ≤ t then 1 else 0, 0, 0⟩

/-- `MS_w^base(σ; t)` (`msEval`). -/
def msEvalF (ρ μ σ : List F) (base t : ℕ) : F :=
  let q := msTailF (σ.drop 4) (ρ.take (σ.length - 4)) (t / 16)
  eqAtF (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length) *
    sumF ((List.range 16).map fun d =>
      eqAtF (σ.take 4) d * μ.getD ((d + 1) % 16) 0 * q.get (d == 15) (decide (t % 16 < (d + 1) % 16)))

/-- The threshold automaton (`thrTail`). -/
def thrTailF : List F → ℕ → F × F
  | r :: ρ, t =>
    let q := thrTailF ρ (t / 2)
    let tb := t % 2 == 1
    let g : Bool → F := fun s =>
      (1 + r) * (if Lvm.WK.nextS false s tb then q.2 else q.1) +
        r * (if Lvm.WK.nextS true s tb then q.2 else q.1)
    (g false, g true)
  | [], t => (1, if 1 ≤ t then 1 else 0)

/-- `Σ_{i ≤ t} ι(i)` (`thrEval`). -/
def thrEvalF (ρ μ : List F) (t : ℕ) : F :=
  let q := thrTailF ρ (t / 16)
  sumF ((List.range 16).map fun d => μ.getD d 0 * (if t % 16 < d then q.2 else q.1))

/-- `⟨ω, Pad43(y)⟩` (`padDot`). -/
def padDotF (ω : List F) (y : ℕ → Bool) : F :=
  sumF ((List.range 1600).map fun j ↦ ω.getD j 0 * bitF (Lvm.KG.pad43Bit y j))

/-- The wiring sumcheck's target (`wireTarget`). -/
def wireTargetF (s : RecursionFast.Digest) (n : ℕ) (claim : KClaim F) : F :=
  claim.value + iotaF claim.point claim.mu 0 * padDotF claim.weights (Lvm.KG.digestBits s) +
    padDotF claim.weights (fun _ ↦ false) *
      (thrEvalF claim.point claim.mu (n - 1) + iotaF claim.point claim.mu 0)

/-- A slot's weight at `τ` (`slotWE`). -/
def slotWF (b : ℕ) (W : ℕ → ℕ → F) (τ : List F) (z : ℕ) : F :=
  sumF ((List.range (2 ^ b)).map fun o ↦ eqAtF τ o * W o z)

/-- `D`'s slot weights `W(l, z) = ω_{8 + 64l + z}` (`dW`). -/
def dWF (ω : List F) (l z : ℕ) : F := ω.getD (8 + 64 * l + z) 0

end Alg

/-! ## The programs at `E2` -/

/-- **One layer of the GKR at the shape `sh`** (`verifyKeccakLayerS`) at `E2`. -/
def verifyKeccakLayerE2 (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim * sumF claim.mu =
    claim.value) >>= fun _ ↦
  e2Sep >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  let mu := instWeightsF s
  let kappa := sumF mu
  packRoundsE2 gC3 claim.point (polyEvalF product s) 1 >>= fun vsp ↦
  sumcheckE2 gC3 vsp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  e2Reads 3 >>= fun t ↦
  let eq := eqKernelF lv.1
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  VerifierProgram.require
    (vsp.2.1 * dotF (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2) = lv.2) >>=
    fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  pure ⟨t0 + beta * (t1 + beta * t2), mu, vsp.2.2, linearTransposeF weights⟩

/-- The layers (`keccakLayersS`). -/
def keccakLayersE2 (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps : ℕ) :
    List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim =>
    verifyKeccakLayerE2 sh logSteps step claim >>= fun claim ↦ keccakLayersE2 sh logSteps steps claim

/-- **The tape's reduction** (`tapeGkr`, `24 × 1`, no openings) at `E2`: five lane coordinates, the
first claim, 24 layers; the claim on the inputs. -/
def tapeGkrE2 (h : ℕ) (inst output : List E2) : VerifierProgram (KClaim E2) :=
  e2Samples gC1 keccakLaneBits >>= fun lanesPt ↦
  keccakLayersE2 LeanVM.Protocol.KeccakGkr.Shape.tape h (List.range 24)
    (firstClaimSF LeanVM.Protocol.KeccakGkr.Shape.tape inst [] lanesPt output 0)

/-- What a slot reduction returns at `E2`: the slot point and last claim, the 64 slices, the row switch. -/
structure SlotOutE2 where
  /-- The slot point `τ` and the last claim. -/
  sl : List E2 × E2
  /-- The 64 slices at `(pt, τ, sel(blk))`. -/
  sv : List E2
  /-- The row switch's claim. -/
  row : E × (List E → E)

/-- **A slot reduction** (T4, `slotProg`) at `E2`: `b` plain rounds, 64 slices, the check, the row
switch at the point `(pt, τ, sel(blk))`. -/
def slotProgE2 (b sb blk : ℕ) (W : ℕ → ℕ → E2) (pt : List E2) (v : E2) : VerifierProgram SlotOutE2 :=
  sumcheckE2 gC2 v 3 (List.replicate b none) >>= fun sl ↦
  e2Reads 64 >>= fun sv ↦
  VerifierProgram.require (sl.2 = sumF ((List.range 64).map fun z ↦ slotWF b W sl.1 z * sv.getD z 0)) >>=
    fun _ ↦
  rowSwitch (pt ++ sl.1 ++ selPtF blk sb) sv >>= fun row ↦
  pure ⟨sl, sv, row⟩

/-- What the chain wiring phase returns at `E2`. -/
structure WireChOutE2 where
  /-- The wiring point `σ` and the final claim. -/
  sc : List E2 × E2
  /-- `[g_D]`. -/
  g : List E2
  /-- `D`'s slot reduction. -/
  d : SlotOutE2

/-- **The chain wiring phase** (`wireChProg`) at `E2`. -/
def wireChProgE2 (w sb dsel : ℕ) (s : RecursionFast.Digest) (n : ℕ) (claim : KClaim E2) :
    VerifierProgram WireChOutE2 :=
  sumcheckE2 gC2 (wireTargetF s n claim) 3 (List.replicate w none) >>= fun sc ↦
  e2Reads 1 >>= fun g ↦
  VerifierProgram.require (sc.2 = msEvalF claim.point claim.mu sc.1 0 (n - 1) * g.getD 0 0) >>= fun _ ↦
  slotProgE2 2 sb dsel (dWF claim.weights) sc.1 (g.getD 0 0) >>= fun d ↦
  pure ⟨sc, g, d⟩

/-- What the tape caller returns at `E2`: `r`, the 25 scalars, the input claim, the wiring's output. -/
abbrev TapeOutE2 : Type := List E2 × List E2 × KClaim E2 × WireChOutE2

/-- **The tape caller** (`tapeProg`, V_S's CHtape and CHwire at S2GF) at `E2`: the separator, `w`
ground coordinates `r`, 25 scalars, the GKR, `n`'s range, the chain wiring. -/
def tapeProgE2 (w sb dsel : ℕ) (s : RecursionFast.Digest) (n : ℕ) : VerifierProgram TapeOutE2 :=
  e2Sep >>= fun _ ↦
  e2Samples gC1 w >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  tapeGkrE2 w r v >>= fun claim ↦
  VerifierProgram.require (1 ≤ n ∧ n ≤ 2 ^ w) >>= fun _ ↦
  wireChProgE2 w sb dsel s n claim >>= fun wo ↦
  pure (r, v, claim, wo)

end Lvm.E2V
end BroadLvmE2VProg

section BroadLvmE2VFastK
-- New for lvm2 E2-FT (E2F-VP): roll 10's pending-weight Keccak layer identities (`LvmKeccakSymAdj`,
-- `LvmKeccakSymCorr`, there on `FE`) over any field `F`, for V_S's `E2` front (`FE2`).



/-!
# The Keccak layer's weights against an outer product, over a field

`linearTransposeF (outerUGF A ℓ)` is a layer's next weight vector; `weightedCF_eq` and `rcOuterF_eq` read it
without building it, `corrAF_eq` computes the correlation of two six-coordinate equality kernels by a carry
automaton. Roll 10's statements and proofs (on `FE`), restated over `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

section

variable {F : Type} [Field F] [Algebra K F]

/-- `eq_kernel` as an array (`eqKernelF`'s values). -/
def eqKernelAF (point : List F) : Array F :=
  point.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) #[1]

/-- The outer product `u_j = A_{j mod 64}·ℓ_{j / 64}` over the 1600 bits (`verifyKeccakLayerG`'s `weights` line with
`A = eqKernelAF p`). -/
def outerUGF (A laneW : Array F) : List F :=
  (List.range keccakBits).map fun j => A.getD (j % 64) 0 * laneW.getD (j / 64) 0

/-! ## The reference expressions (verbatim from `verifyKeccakLayerG`) -/

/-- `weighted` of `verifyKeccakLayerG`: `Σ_{l<25} eqL_l·Σ_{z<64} eqZ_z·w_{64l+z}`. -/
def weightedRefF (eqZ eqL : Array F) (w : List F) : F :=
  let w := w.toArray
  sumF ((List.range 25).map fun l => eqL.getD l 0 *
    sumF ((List.range 64).map fun z => eqZ.getD z 0 * w.getD (64 * l + z) 0))

/-- One segment's round-constant sum of `iota`: `Σ_{z < 64, bit z of rc} w_z`. -/
def rcRefF (w : List F) (rc : UInt64) : F :=
  sumF ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (w.getD z 0) else none)

/-! ## The symbolic forms -/


/-- The reference correlation `corr(r) = Σ_{z<64} B_z·A_{(z + r) mod 64}`. -/
def corrGF (A B : Array F) (r : Nat) : F :=
  sumF ((List.range 64).map fun z => B.getD z 0 * A.getD ((z + r) % 64) 0)

/-- `⟨eqL ⊗ B, T(A ⊗ ℓ)⟩` from the correlations (`corr r = corrGF A B r`): with `x = l mod 5` and
`S_c = Σ_y eqL_{c + 5y}`, `Σ_l ℓ_{π l}·((eqL_l + S_{x−1})·corr(ρ_l) + S_{x+1}·corr(ρ_l + 1))`. -/
def weightedCF (corr : Nat → F) (eqL laneW : Array F) : F := Id.run do
  let S : Array F := (Array.range 5).map fun c =>
    eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 + eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0
  let mut acc : F := 0
  for l in [:25] do
    let x := l % 5
    let rl := rhoA.getD l 0
    acc := acc + laneW.getD (keccakPi l) 0 *
      ((eqL.getD l 0 + S.getD ((x + 4) % 5) 0) * corr rl + S.getD ((x + 1) % 5) 0 * corr ((rl + 1) % 64))
  return acc

/-- One segment's round-constant sum on `T(A ⊗ ℓ)`: lane 0 of the transpose is
`g_{0,z} + C_{1,z} + C_{4,z+1}`, `g_{l,z} = A_{(z + ρ_l) mod 64}·ℓ_{π l}`, `C_{c,z} = Σ_y g_{c+5y,z}`. -/
def rcOuterF (A laneW : Array F) (rc : UInt64) : F := Id.run do
  let zs := (List.range 64).filter fun z => rc.toNat.testBit z
  let sh (l off : Nat) : F := sumF (zs.map fun z => A.getD ((z + off + rhoA.getD l 0) % 64) 0)
  let mut acc : F := laneW.getD (keccakPi 0) 0 * sh 0 0
  for y in [:5] do
    acc := acc + laneW.getD (keccakPi (1 + 5 * y)) 0 * sh (1 + 5 * y) 0 +
      laneW.getD (keccakPi (4 + 5 * y)) 0 * sh (4 + 5 * y) 1
  return acc

/-! ## Proof helpers: the loops and the transpose in closed form

Adapted from leanVM `LvmKeccakLinear` (`outer_loop`, `inner_loop`, `flatMap_getD`, `columns_getD`),
restated on `Lvm.FE`. -/

section Helpers

open Finset

private theorem sumE_eq_sum (l : List F) : sumF l = l.sum := by
  unfold sumF
  suffices h : ∀ a : F, l.foldl (· + ·) a = a + l.sum by simpa using h 0
  induction l with
  | nil => simp only [List.foldl_nil, List.sum_nil, add_zero, implies_true]
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

private theorem list_sum_range (f : ℕ → F) (n : ℕ) :
    ((List.range n).map f).sum = ∑ y ∈ Finset.range n, f y := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, range_zero, sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private theorem sumE_range (f : ℕ → F) (n : ℕ) :
    sumF ((List.range n).map f) = ∑ y ∈ Finset.range n, f y := by
  rw [sumE_eq_sum, list_sum_range]

private theorem foldl_add_sum (g : ℕ → F) : ∀ (l : List ℕ) (a : F),
    l.foldl (fun acc k => acc + g k) a = a + (l.map g).sum
  | [], a => by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | k :: l, a => by rw [List.foldl_cons, foldl_add_sum g l]; simp only [add_assoc, List.map_cons,
      List.sum_cons]

private theorem foldl_add2_sum (g h : ℕ → F) (l : List ℕ) (a : F) :
    l.foldl (fun acc k => acc + g k + h k) a = a + (l.map fun k => g k + h k).sum := by
  rw [← foldl_add_sum]; simp only [add_assoc]

private theorem sum_filter_range (p : ℕ → Bool) (f : ℕ → F) (n : ℕ) :
    (((List.range n).filter p).map f).sum =
      ∑ z ∈ (Finset.range n).filter (fun z => p z = true), f z := by
  rw [Finset.sum_filter]
  induction n with
  | zero => simp only [List.range_zero, List.filter_nil, List.map_nil, List.sum_nil, range_zero,
      sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : p n = true <;> simp only [h, List.filter_cons_of_pos, List.filter_nil,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ↓reduceIte,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]

private theorem filterMap_ite (p : ℕ → Bool) (f : ℕ → F) (l : List ℕ) :
    l.filterMap (fun z => if p z then some (f z) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp only [h, ↓reduceIte, Option.some.injEq,
      List.filterMap_cons_some, ih, List.filter_cons_of_pos, List.map_cons, Bool.false_eq_true,
      List.filterMap_cons_none, not_false_eq_true, List.filter_cons_of_neg]

private theorem array_getD_toArray (l : List F) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

private theorem rhoA_getD (l : ℕ) : rhoA.getD l 0 = keccakRho.getD l 0 := by
  simp only [rhoA, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

private theorem setIfInBounds_getD (a : Array F) (i p : ℕ) (x : F) :
    (a.setIfInBounds i x).getD p 0 = if i = p ∧ i < a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all only [Option.getD_some, and_self, not_true_eq_false, not_lt,
      Option.getD_none, true_and, getElem?_neg, false_and, not_false_eq_true]
  omega

private theorem flatMap_getD (F : ℕ → ℕ → F) (m : ℕ) :
    ∀ (n x z : ℕ), x < n → z < m →
      ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).getD (m * x + z) 0 = F x z
  | 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, z, hx, hz => by
    have hlen : ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length = n * m := by
      simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
          List.sum_replicate, smul_eq_mul]
    rw [List.range_succ, List.flatMap_append]
    by_cases hxn : x < n
    · rw [List.getD_append _ _ _ _ (by
        rw [hlen]
        refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) ?_
        rw [← Nat.mul_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_right m hxn)]
      exact flatMap_getD F m n x z hxn hz
    · have : x = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hx) (Nat.not_lt.mp hxn)
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen, Nat.mul_comm]; exact Nat.le_add_right _ _),
        hlen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_comm,
          add_tsub_cancel_left, List.getD_eq_getElem?_getD, List.length_map, List.length_range, hz,
          getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]

/-- θ's input weights after ρπ (`gOf` of `LvmKeccakLinear`). -/
private def gW (w : List F) (p : ℕ) : F :=
  w.getD (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) 0

/-- A column sum of `gW`. -/
private def colW (w : List F) (x z : ℕ) : F := ∑ y ∈ Finset.range 5, gW w (64 * (x + 5 * y) + z)

private theorem inner_loop (W : ℕ → F) (lane : ℕ) (g : Array F) :
    ∀ Z, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).size =
        g.size ∧
      ∀ p, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).getD p 0 =
        if 64 * lane ≤ p ∧ p < 64 * lane + Z ∧ p < g.size then W (p - 64 * lane)
        else g.getD p 0
  | 0 => ⟨rfl, fun p ↦ by simp only [List.range_zero, List.foldl_nil, Array.getD_eq_getD_getElem?, add_zero, right_eq_ite_iff, and_imp]; omega⟩
  | Z + 1 => by
    obtain ⟨hs, hg⟩ := inner_loop W lane g Z
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp only [Array.size_setIfInBounds, hs], fun p ↦ ?_⟩
    rw [setIfInBounds_getD, hg p, hs]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; (clear hg hs; omega))

private theorem outer_loop (w : List F) :
    ∀ L, L ≤ 25 →
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).size = 1600 ∧
      ∀ p, ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).getD p 0 = if p < 64 * L then gW w p else 0
  | 0, _ => ⟨by simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, keccakBits, List.range_zero, List.foldl_nil, Array.size_replicate], fun p ↦ by
      simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
          keccakBits, List.range_zero, List.foldl_nil, Array.getElem?_replicate, mul_zero,
          not_lt_zero, ↓reduceIte]
      split_ifs <;> rfl⟩
  | L + 1, hL => by
    obtain ⟨hs, hg⟩ := outer_loop w L (by omega)
    rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs', hg'⟩ := inner_loop
      (fun z ↦ w.toArray.getD (64 * keccakPi L + (z + keccakRho.getD L 0) % 64) 0) L
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)) 64
    refine ⟨hs'.trans hs, fun p ↦ ?_⟩
    rw [hg' p, hg p, hs]
    by_cases h1 : 64 * L ≤ p ∧ p < 64 * L + 64 ∧ p < 1600
    · rw [ite_eq_left h1, ite_eq_left (by (clear * - h1; omega)), array_getD_toArray, gW]
      have e1 : p / 64 = L := by (clear * - h1; omega)
      have e2 : p % 64 = p - 64 * L := by (clear * - h1 e1; omega)
      rw [e1, e2]
    · rw [ite_eq_right h1]
      by_cases h2 : p < 64 * L
      · rw [ite_eq_left h2, ite_eq_left (by (clear * - h2; omega))]
      · rw [ite_eq_right h2, ite_eq_right (by (clear * - hL h1 h2; omega))]

private theorem columns_getD (A : Array F) (w : List F) (hA : ∀ p < 1600, A.getD p 0 = gW w p)
    {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
        sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
      (64 * x + z) 0 = colW w x z := by
  rw [array_getD_toArray, flatMap_getD (fun x z ↦
    sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) 64 5 x z hx hz]
  rw [sumE_range]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Finset.mem_range] at hy
  exact hA _ (by (clear * - hx hz hy; omega))

/-- **`linearTransposeF` in closed form.** -/
private theorem klt_getD (w : List F) {p : ℕ} (hp : p < 1600) :
    (linearTransposeF w).getD p 0 =
      gW w p + colW w ((p / 64 % 5 + 1) % 5) (p % 64) + colW w ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) := by
  obtain ⟨-, hg⟩ := outer_loop w 25 le_rfl
  have hA : ∀ q < 1600, _ := fun q hq ↦ (hg q).trans (ite_eq_left (by omega : q < 64 * 25))
  unfold linearTransposeF
  simp only []
  have hp' : p = 64 * (p / 64) + p % 64 := by (clear * -; omega)
  conv_lhs => rw [hp']
  rw [flatMap_getD _ 64 25 (p / 64) (p % 64) (by (clear * - hp; omega)) (Nat.mod_lt _ (by (clear * -; omega)))]
  rw [columns_getD _ w hA (by (clear * -; omega)) (Nat.mod_lt _ (by (clear * -; omega))),
    columns_getD _ w hA (by (clear * -; omega)) (Nat.mod_lt _ (by (clear * -; omega))), ← hp', hA p hp]

private theorem keccakPi_lt {l : ℕ} (hl : l < 25) : keccakPi l < 25 := by
  unfold keccakPi; omega

private theorem outerUG_getD (A laneW : Array F) {j : ℕ} (hj : j < 1600) :
    (outerUGF A laneW).getD j 0 = A.getD (j % 64) 0 * laneW.getD (j / 64) 0 := by
  simp only [outerUGF, Array.getD_eq_getD_getElem?, keccakBits, List.getD_eq_getElem?_getD,
      List.length_map, List.length_range, hj, getElem?_pos, List.getElem_map, List.getElem_range,
      Option.getD_some]

/-- `gW` of the outer product: `g_{l,z} = A_{(z + ρ_l) mod 64}·ℓ_{π l}`. -/
private theorem gW_outer (A laneW : Array F) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    gW (outerUGF A laneW) (64 * l + z) =
      A.getD ((z + keccakRho.getD l 0) % 64) 0 * laneW.getD (keccakPi l) 0 := by
  have e1 : (64 * l + z) / 64 = l := by (clear * - hz; omega)
  have e2 : (64 * l + z) % 64 = z := by (clear * - e1; omega)
  have hπ := keccakPi_lt hl
  rw [gW, e1, e2, outerUG_getD _ _ (by (clear * - hπ; omega))]
  congr 2 <;> (clear * -; omega)

/-- `S_c = Σ_y eqL_{c + 5y}`. -/
private def colS (eqL : Array F) (c : ℕ) : F := ∑ y ∈ Finset.range 5, eqL.getD (c + 5 * y) 0

private theorem weightedC_sum (corr : ℕ → F) (eqL laneW : Array F) :
    weightedCF corr eqL laneW = ∑ l ∈ Finset.range 25, laneW.getD (keccakPi l) 0 *
      ((eqL.getD l 0 + colS eqL ((l % 5 + 4) % 5)) * corr (keccakRho.getD l 0) +
        colS eqL ((l % 5 + 1) % 5) * corr ((keccakRho.getD l 0 + 1) % 64)) := by
  simp only [weightedCF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, foldl_add_sum, pure_bind, zero_add]
  have hS : ∀ c < 5, ((Array.range 5).map fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 +
      eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0).getD c 0 = colS eqL c := by
    intro c hc
    simp only [Array.getD_eq_getD_getElem?, Array.size_map, Array.size_range, hc, getElem?_pos,
        Array.getElem_map, Array.getElem_range, Option.getD_some, colS, sum_range_succ, range_one,
        sum_singleton, mul_zero, add_zero, mul_one, Nat.reduceMul]
  show ((List.range' 0 25).map _).sum = _
  rw [← List.range_eq_range', list_sum_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hS _ (by (clear * -; omega)), hS _ (by (clear * -; omega)), rhoA_getD]

/-- `Σ_l S_{(x+k') mod 5}·f_l = Σ_l e_l·Σ_y f_{(x+k) mod 5 + 5y}` for `{k, k'} = {1, 4}`. -/
private theorem regroup (e f : ℕ → F) (k k' : ℕ) (hk : (k = 1 ∧ k' = 4) ∨ (k = 4 ∧ k' = 1)) :
    ∑ l ∈ Finset.range 25, (∑ y ∈ Finset.range 5, e ((l % 5 + k') % 5 + 5 * y)) * f l =
      ∑ l ∈ Finset.range 25, e l * ∑ y ∈ Finset.range 5, f ((l % 5 + k) % 5 + 5 * y) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceMod, zero_add]
    ring

/-- `g_{l,z}` of the outer product. -/
private def gO (A laneW : Array F) (l z : ℕ) : F :=
  A.getD ((z + keccakRho.getD l 0) % 64) 0 * laneW.getD (keccakPi l) 0

private theorem colW_outer (A laneW : Array F) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    colW (outerUGF A laneW) x z = ∑ y ∈ Finset.range 5, gO A laneW (x + 5 * y) z := by
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_range] at hy
  exact gW_outer A laneW (by (clear * - hx hy; omega)) hz

/-- Position `64 l + z` of `T(A ⊗ ℓ)`. -/
private theorem klt_outer (A laneW : Array F) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    (linearTransposeF (outerUGF A laneW)).getD (64 * l + z) 0 =
      gO A laneW l z + ∑ y ∈ Finset.range 5, gO A laneW ((l % 5 + 1) % 5 + 5 * y) z +
        ∑ y ∈ Finset.range 5, gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64) := by
  have e1 : (64 * l + z) / 64 = l := by (clear * - hz; omega)
  have e2 : (64 * l + z) % 64 = z := by (clear * - e1; omega)
  rw [klt_getD _ (by (clear * - hl e1; omega)), gW_outer A laneW hl hz, e1, e2,
    colW_outer A laneW (by (clear * - e1; omega)) hz, colW_outer A laneW (by (clear * - e1; omega)) (by (clear * -; omega))]
  rfl

private theorem weightedRef_closed (A B eqL laneW : Array F) :
    weightedRefF B eqL (linearTransposeF (outerUGF A laneW)) =
      ∑ l ∈ Finset.range 25, eqL.getD l 0 * ∑ z ∈ Finset.range 64, B.getD z 0 *
        (gO A laneW l z + ∑ y ∈ Finset.range 5, gO A laneW ((l % 5 + 1) % 5 + 5 * y) z +
          ∑ y ∈ Finset.range 5, gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64)) := by
  simp only [weightedRefF, sumE_range]
  refine Finset.sum_congr rfl fun l hl => congrArg (eqL.getD l 0 * ·) ?_
  refine Finset.sum_congr rfl fun z hz => congrArg (B.getD z 0 * ·) ?_
  simp only [Finset.mem_range] at hl hz
  rw [array_getD_toArray, klt_outer A laneW hl hz]

/-- `ℓ_{π l}·corr(ρ_l)`. -/
private def pO (A B laneW : Array F) (l : ℕ) : F :=
  laneW.getD (keccakPi l) 0 * corrGF A B (keccakRho.getD l 0)

/-- `ℓ_{π l}·corr(ρ_l + 1)`. -/
private def qO (A B laneW : Array F) (l : ℕ) : F :=
  laneW.getD (keccakPi l) 0 * corrGF A B ((keccakRho.getD l 0 + 1) % 64)

private theorem sumB_gO (A B laneW : Array F) (l : ℕ) :
    ∑ z ∈ Finset.range 64, B.getD z 0 * gO A laneW l z = pO A B laneW l := by
  rw [pO, corrGF, sumE_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [gO]; ring

private theorem sumB_gO1 (A B laneW : Array F) (l : ℕ) :
    ∑ z ∈ Finset.range 64, B.getD z 0 * gO A laneW l ((z + 1) % 64) = qO A B laneW l := by
  rw [qO, corrGF, sumE_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : ((z + 1) % 64 + keccakRho.getD l 0) % 64 = (z + (keccakRho.getD l 0 + 1) % 64) % 64 := by omega
  simp only [gO, this]; ring

private theorem inner_closed (A B laneW : Array F) (l : ℕ) :
    ∑ z ∈ Finset.range 64, B.getD z 0 *
        (gO A laneW l z + ∑ y ∈ Finset.range 5, gO A laneW ((l % 5 + 1) % 5 + 5 * y) z +
          ∑ y ∈ Finset.range 5, gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64)) =
      pO A B laneW l + ∑ y ∈ Finset.range 5, pO A B laneW ((l % 5 + 1) % 5 + 5 * y) +
        ∑ y ∈ Finset.range 5, qO A B laneW ((l % 5 + 4) % 5 + 5 * y) := by
  have h2 : ∑ z ∈ Finset.range 64, ∑ y ∈ Finset.range 5,
      B.getD z 0 * gO A laneW ((l % 5 + 1) % 5 + 5 * y) z =
      ∑ y ∈ Finset.range 5, pO A B laneW ((l % 5 + 1) % 5 + 5 * y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => sumB_gO A B laneW _
  have h3 : ∑ z ∈ Finset.range 64, ∑ y ∈ Finset.range 5,
      B.getD z 0 * gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64) =
      ∑ y ∈ Finset.range 5, qO A B laneW ((l % 5 + 4) % 5 + 5 * y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => sumB_gO1 A B laneW _
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h2, h3, sumB_gO]

end Helpers

/-! ## The statements -/

/-- **The adjoint identity** (θ, ρ, π transposed, then the inner product): for any arrays. -/
theorem weightedCF_eq (A B eqL laneW : Array F) :
    weightedCF (corrGF A B) eqL laneW = weightedRefF B eqL (linearTransposeF (outerUGF A laneW)) := by
  rw [weightedC_sum, weightedRef_closed]
  simp only [inner_closed]
  have hL : ∀ l, laneW.getD (keccakPi l) 0 *
      ((eqL.getD l 0 + colS eqL ((l % 5 + 4) % 5)) * corrGF A B (keccakRho.getD l 0) +
        colS eqL ((l % 5 + 1) % 5) * corrGF A B ((keccakRho.getD l 0 + 1) % 64)) =
      eqL.getD l 0 * pO A B laneW l + colS eqL ((l % 5 + 4) % 5) * pO A B laneW l +
        colS eqL ((l % 5 + 1) % 5) * qO A B laneW l := by
    intro l; simp only [pO, qO]; ring
  have r1 : ∑ l ∈ Finset.range 25, colS eqL ((l % 5 + 4) % 5) * pO A B laneW l =
      ∑ l ∈ Finset.range 25, eqL.getD l 0 *
        ∑ y ∈ Finset.range 5, pO A B laneW ((l % 5 + 1) % 5 + 5 * y) :=
    regroup (fun i => eqL.getD i 0) (pO A B laneW) 1 4 (Or.inl ⟨rfl, rfl⟩)
  have r2 : ∑ l ∈ Finset.range 25, colS eqL ((l % 5 + 1) % 5) * qO A B laneW l =
      ∑ l ∈ Finset.range 25, eqL.getD l 0 *
        ∑ y ∈ Finset.range 5, qO A B laneW ((l % 5 + 4) % 5 + 5 * y) :=
    regroup (fun i => eqL.getD i 0) (qO A B laneW) 4 1 (Or.inr ⟨rfl, rfl⟩)
  rw [Finset.sum_congr rfl fun l _ => hL l]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [r1, r2]

/-- **Lane 0 of the transpose**, summed over a round constant's bits: for any arrays. -/
theorem rcOuterF_eq (A laneW : Array F) (rc : UInt64) :
    rcOuterF A laneW rc = rcRefF (linearTransposeF (outerUGF A laneW)) rc := by
  have hR : rcRefF (linearTransposeF (outerUGF A laneW)) rc =
      ∑ z ∈ (Finset.range 64).filter (fun z => rc.toNat.testBit z = true),
        (gO A laneW 0 z + ∑ y ∈ Finset.range 5, gO A laneW (1 + 5 * y) z +
          ∑ y ∈ Finset.range 5, gO A laneW (4 + 5 * y) ((z + 1) % 64)) := by
    simp only [rcRefF, filterMap_ite, sumE_eq_sum, sum_filter_range]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z < 64 := by simp only [Finset.mem_filter, Finset.mem_range] at hz; exact hz.1
    have := klt_outer A laneW (l := 0) (by (clear * -; omega)) hz'
    simp only [mul_zero, zero_add, Nat.zero_mod] at this
    exact this
  simp only [rcOuterF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, foldl_add2_sum, pure_bind, sumE_eq_sum, sum_filter_range, rhoA_getD]
  show (_ : F) + ((List.range' 0 5).map _).sum = _
  rw [← List.range_eq_range', list_sum_range, hR]
  set F := (Finset.range 64).filter (fun z => rc.toNat.testBit z = true)
  have t1 : ∑ z ∈ F, gO A laneW 0 z =
      laneW.getD (keccakPi 0) 0 * ∑ z ∈ F, A.getD ((z + 0 + keccakRho.getD 0 0) % 64) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [gO, add_zero]; ring
  have t2 : ∑ z ∈ F, ∑ y ∈ Finset.range 5, gO A laneW (1 + 5 * y) z =
      ∑ y ∈ Finset.range 5, laneW.getD (keccakPi (1 + 5 * y)) 0 *
        ∑ z ∈ F, A.getD ((z + 0 + keccakRho.getD (1 + 5 * y) 0) % 64) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [gO, add_zero]; ring
  have t3 : ∑ z ∈ F, ∑ y ∈ Finset.range 5, gO A laneW (4 + 5 * y) ((z + 1) % 64) =
      ∑ y ∈ Finset.range 5, laneW.getD (keccakPi (4 + 5 * y)) 0 *
        ∑ z ∈ F, A.getD ((z + 1 + keccakRho.getD (4 + 5 * y) 0) % 64) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : ((z + 1) % 64 + keccakRho.getD (4 + 5 * y) 0) % 64 =
        (z + 1 + keccakRho.getD (4 + 5 * y) 0) % 64 := by (clear * -; omega)
    simp only [gO, this]; ring
  simp only [Finset.sum_add_distrib]
  rw [t1, t2, t3, add_assoc]



/-! ## The correlation automaton -/


/-- Per bit `k`: `(m₀₁, m₁₀, m₀₀ + m₁₁)` with `m_{zo} = eq(q_k, z)·eq(p_k, o)`. -/
def corrTabF (q p : List F) : Array (F × F × F) :=
  ((List.range 6).map fun k =>
    let qk := q.getD k 0
    let pk := p.getD k 0
    ((1 + qk) * pk, qk * (1 + pk), (1 + qk) * (1 + pk) + qk * pk)).toArray

/-- `corr(r)` by the carry of `z + r`, low bit first. State `(v₀, v₁)` = carry `0`, `1`. On a bit of `r` equal to 0:
`(v₀ (m₀₀ + m₁₁) + v₁ m₀₁, v₁ m₁₀)`. On a 1: `(v₀ m₀₁, v₀ m₁₀ + v₁ (m₀₀ + m₁₁))`. The carry out of bit 5 is
dropped (mod 64). -/
def corrAF (t : Array (F × F × F)) (r : Nat) : F := Id.run do
  let mut v0 : F := 1
  let mut v1 : F := 0
  for k in [:6] do
    let (m01, m10, d) := t.getD k (0, 0, 0)
    if (r >>> k) % 2 == 0 then
      (v0, v1) := (v0 * d + v1 * m01, v1 * m10)
    else
      (v0, v1) := (v0 * m01, v0 * m10 + v1 * d)
  return v0 + v1

/-! ## Proof helpers -/

open Finset

private theorem eqKernelA_snoc (l : List F) (x : F) :
    eqKernelAF (l ++ [x]) = (eqKernelAF l).map (· * (1 + x)) ++ (eqKernelAF l).map (· * x) := by
  simp only [eqKernelAF, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem size_eqKernelA' (l : List F) : (eqKernelAF l).size = 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [eqKernelA_snoc, Array.size_append, Array.size_map, Array.size_map, ih]
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, pow_succ, mul_two,
        Nat.add_left_cancel_iff]

/-- `eq(x, b)` for a bit `b`. -/
private def eqB (x : F) (b : Nat) : F := if b = 0 then 1 + x else x

private theorem getD_snoc (l : List F) (x : F) {n e o : Nat} (hn : l.length = n) (he : e < 2 ^ n)
    (ho : o < 2) : (eqKernelAF (l ++ [x])).getD (e + 2 ^ n * o) 0 = (eqKernelAF l).getD e 0 * eqB x o := by
  have hs := size_eqKernelA' l
  rw [hn] at hs
  rw [eqKernelA_snoc]
  rcases (by (clear * - ho; omega) : o = 0 ∨ o = 1) with rfl | rfl
  · simp only [mul_zero, add_zero, Array.getD_eq_getD_getElem?, Array.size_map, hs, he,
      Array.getElem?_append_left, getElem?_pos, Array.getElem_map, Option.getD_some, eqB,
      ↓reduceIte]
  · simp only [mul_one, Array.getD_eq_getD_getElem?, Array.size_append, Array.size_map, hs,
      add_lt_add_iff_right, he, getElem?_pos, le_add_iff_nonneg_left, zero_le,
      Array.getElem_append_right, add_tsub_cancel_right, Array.getElem_map, Option.getD_some, eqB,
      one_ne_zero, ↓reduceIte]

/-- The carry-`c` part of the `k`-bit correlation: `z < 2^k` with `⌊(z + ρ) / 2^k⌋ = c`. -/
private def S (qs ps : List F) (ρ c : Nat) : F :=
  ∑ z ∈ range (2 ^ qs.length), if (z + ρ) / 2 ^ qs.length = c then
    (eqKernelAF qs).getD z 0 * (eqKernelAF ps).getD ((z + ρ) % 2 ^ qs.length) 0 else 0

/-- One bit's transfer weight from carry `c` to carry `c'` on a bit `rk` of `r`. -/
private def T (x y : F) (rk c c' : Nat) : F :=
  ∑ b ∈ range 2, if (c + b + rk) / 2 = c' then eqB x b * eqB y ((c + b + rk) % 2) else 0

private theorem idx {N w m : Nat} (hN : 0 < N) :
    (w + N * m) / (2 * N) = (w / N + m) / 2 ∧ (w + N * m) % (2 * N) = w % N + N * ((w / N + m) % 2) := by
  rw [Nat.div_mod_unique (by omega)]
  have h1 := Nat.div_add_mod w N
  have h2 := Nat.div_add_mod (w / N + m) 2
  have h3 := Nat.mod_lt w hN
  have h4 := Nat.mod_lt (w / N + m) (by (clear * -; omega) : 0 < 2)
  constructor
  · calc w % N + N * ((w / N + m) % 2) + 2 * N * ((w / N + m) / 2)
        = w % N + N * (2 * ((w / N + m) / 2) + (w / N + m) % 2) := by ring
      _ = w + N * m := by rw [h2, mul_add]; (clear * - h1; omega)
  · have : N * ((w / N + m) % 2) ≤ N * 1 := Nat.mul_le_mul_left _ (by (clear * -; omega))
    (clear * - h3 this; omega)

private theorem S_step (qs ps : List F) (x y : F) {n : Nat} (hq : qs.length = n) (hp : ps.length = n)
    {ρ rk : Nat} (hρ : ρ < 2 ^ n) (hrk : rk < 2) (c' : Nat) :
    S (qs ++ [x]) (ps ++ [y]) (ρ + 2 ^ n * rk) c' =
      S qs ps ρ 0 * T x y rk 0 c' + S qs ps ρ 1 * T x y rk 1 c' := by
  have hl : (qs ++ [x]).length = n + 1 := by simp only [List.length_append, hq, List.length_cons,
      List.length_nil, zero_add, Nat.add_left_cancel_iff]
  unfold S
  rw [hl, hq, pow_succ, mul_two, Finset.sum_range_add, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := mem_range.mp hz
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have key : ∀ b, b < 2 → (if (z + 2 ^ n * b + (ρ + 2 ^ n * rk)) / (2 ^ n + 2 ^ n) = c' then
      (eqKernelAF (qs ++ [x])).getD (z + 2 ^ n * b) 0 *
        (eqKernelAF (ps ++ [y])).getD ((z + 2 ^ n * b + (ρ + 2 ^ n * rk)) % (2 ^ n + 2 ^ n)) 0 else 0) =
      if ((z + ρ) / 2 ^ n + (b + rk)) / 2 = c' then
        (eqKernelAF qs).getD z 0 * eqB x b *
          ((eqKernelAF ps).getD ((z + ρ) % 2 ^ n) 0 * eqB y (((z + ρ) / 2 ^ n + (b + rk)) % 2)) else 0 := by
    intro b hb
    have he : z + 2 ^ n * b + (ρ + 2 ^ n * rk) = (z + ρ) + 2 ^ n * (b + rk) := by ring
    obtain ⟨i1, i2⟩ := idx (w := z + ρ) (m := b + rk) hN
    rw [he, ← two_mul, i1, i2, getD_snoc qs x hq hz hb,
      getD_snoc ps y hp (Nat.mod_lt _ hN) (Nat.mod_lt _ (by (clear * -; omega)))]
  have k0 := key 0 (by (clear * -; omega))
  have k1 := key 1 (by (clear * -; omega))
  simp only [mul_zero, add_zero] at k0
  rw [show 2 ^ n + z = z + 2 ^ n * 1 by ring, k0, k1]
  have hc : (z + ρ) / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul hN]; (clear * - hρ hz; omega)
  generalize (z + ρ) / 2 ^ n = c at *
  generalize (eqKernelAF qs).getD z 0 = B
  generalize (eqKernelAF ps).getD ((z + ρ) % 2 ^ n) 0 = A
  unfold T
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  clear key k0 k1
  rcases (by (clear * - hc; omega) : c = 0 ∨ c = 1) with rfl | rfl <;> rcases (by (clear * - hrk; omega) : rk = 0 ∨ rk = 1) with rfl | rfl <;>
    rcases c' with _ | _ | c' <;> simp only [add_zero, Nat.zero_div, ↓reduceIte, eqB, Nat.zero_mod, zero_add, Nat.reduceDiv, one_ne_zero, Nat.mod_succ, zero_ne_one, Nat.reduceAdd, Order.lt_two_iff, zero_le, Nat.div_self, zero_mul, mul_zero, Nat.mod_self, Nat.right_eq_add, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, Nat.reduceMod] <;> ring

/-- One step of `corrAF`'s loop. -/
private def stepA (t : Array (F × F × F)) (r : Nat) (v : F × F) (k : Nat) : F × F :=
  let (m01, m10, d) := t.getD k (0, 0, 0)
  if (r >>> k) % 2 == 0 then (v.1 * d + v.2 * m01, v.2 * m10) else (v.1 * m01, v.1 * m10 + v.2 * d)

private theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

private theorem corrA_foldl (t : Array (F × F × F)) (r : Nat) :
    corrAF t r = ((List.range 6).foldl (stepA t r) (1, 0)).1 + ((List.range 6).foldl (stepA t r) (1, 0)).2 := by
  simp only [corrAF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  rfl

private theorem corrTab_getD (q p : List F) {k : Nat} (hk : k < 6) :
    (corrTabF q p).getD k (0, 0, 0) = ((1 + q.getD k 0) * p.getD k 0, q.getD k 0 * (1 + p.getD k 0),
      (1 + q.getD k 0) * (1 + p.getD k 0) + q.getD k 0 * p.getD k 0) := by
  simp only [corrTabF, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.size_toArray,
      List.length_map, List.length_range, hk, getElem?_pos, List.getElem_toArray, List.getElem_map,
      List.getElem_range, Option.getD_some]

private theorem take_succ' (l : List F) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private theorem inv (q p : List F) (hq : q.length = 6) (hp : p.length = 6) (r : Nat) :
    ∀ k, k ≤ 6 → (List.range k).foldl (stepA (corrTabF q p) r) (1, 0) =
      (S (q.take k) (p.take k) (r % 2 ^ k) 0, S (q.take k) (p.take k) (r % 2 ^ k) 1)
  | 0, _ => by simp only [List.range_zero, List.foldl_nil, S, List.take_zero, List.length_nil,
      pow_zero, range_one, Nat.mod_one, add_zero, Nat.div_one, eqKernelAF,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.size_toArray, List.length_cons,
      zero_add, Order.lt_one_iff, getElem?_pos, List.getElem_toArray, List.getElem_cons_zero,
      Option.getD_some, mul_one, sum_ite_eq', mem_singleton, ↓reduceIte, one_ne_zero]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, inv q p hq hp r k (by (clear * - hk; omega))]
    simp only [List.foldl_cons, List.foldl_nil]
    have hlq : (q.take k).length = k := by simp only [List.length_take, hq, inf_eq_left]; (clear * - hk; omega)
    have hlp : (p.take k).length = k := by simp only [List.length_take, hp, inf_eq_left]; (clear * - hk hlq; omega)
    have hρ : r % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hrk : r / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by (clear * -; omega))
    rw [take_succ' q (by (clear * - hq hk hlq hlp; omega)), take_succ' p (by (clear * - hp hk hlq hlp; omega)), Nat.mod_pow_succ,
      S_step _ _ _ _ hlq hlp hρ hrk, S_step _ _ _ _ hlq hlp hρ hrk]
    unfold stepA
    rw [corrTab_getD q p (by (clear * - hk hlq hlp; omega)), Nat.shiftRight_eq_div_pow]
    generalize r / 2 ^ k % 2 = rk at *
    generalize S (q.take k) (p.take k) (r % 2 ^ k) 0 = v0
    generalize S (q.take k) (p.take k) (r % 2 ^ k) 1 = v1
    generalize q.getD k 0 = x
    generalize p.getD k 0 = y
    unfold T
    rcases (by (clear * - hrk; omega) : rk = 0 ∨ rk = 1) with rfl | rfl <;>
      simp only [BEq.rfl, ↓reduceIte, zero_add, add_zero, Nat.div_eq_zero_iff, OfNat.ofNat_ne_zero,
          Order.lt_two_iff, false_or, eqB, mul_ite, ite_mul, sum_range_succ, range_one,
          sum_singleton, zero_le, Nat.zero_mod, Std.le_refl, Nat.mod_succ, one_ne_zero,
          add_le_iff_nonpos_right, nonpos_iff_eq_zero, sum_ite_eq', mem_range, Nat.zero_div,
          zero_ne_one, Nat.reduceDiv, mul_zero, Nat.reduceAdd, Nat.div_self, Nat.mod_self,
          Nat.reduceBEq, Bool.false_eq_true, add_le_iff_nonpos_left, Nat.add_eq_zero_iff, false_and,
          or_self, sum_const_zero, Nat.reduceMod]

private theorem sumE_sum (l : List F) : sumF l = l.sum := by
  suffices h : ∀ a : F, l.foldl (· + ·) a = a + l.sum by rw [sumF, h, zero_add]
  induction l with
  | nil => intro a; simp only [List.foldl_nil, List.sum_nil, add_zero]
  | cons x xs ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-! ## The statement -/

/-- **The correlation automaton** on two six-coordinate equality kernels. -/
theorem corrAF_eq (q p : List F) (hq : q.length = 6) (hp : p.length = 6) (r : Nat) :
    corrAF (corrTabF q p) r = corrGF (eqKernelAF p) (eqKernelAF q) r := by
  rw [corrA_foldl, inv q p hq hp r 6 le_rfl, List.take_of_length_le (by (clear * - hq; omega)),
    List.take_of_length_le (by (clear * - hp; omega))]
  simp only
  unfold S corrGF
  rw [hq, show (2 : Nat) ^ 6 = 64 from rfl, ← Finset.sum_add_distrib, sumE_sum, list_sum_range]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := mem_range.mp hz
  have hm : (z + r % 64) % 64 = (z + r) % 64 := by (clear * -; omega)
  have hc : (z + r % 64) / 64 < 2 := by (clear * - hz hm; omega)
  rw [hm]
  rcases (by (clear * - hz hm hc; omega) : (z + r % 64) / 64 = 0 ∨ (z + r % 64) / 64 = 1) with h | h <;> simp only [h,
      ↓reduceIte, Array.getD_eq_getD_getElem?, zero_ne_one, add_zero, one_ne_zero, zero_add]


end

end Lvm.E2V
end BroadLvmE2VFastK
