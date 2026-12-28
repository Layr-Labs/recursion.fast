import LvmRS
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree
import CompPoly.Fields.Binary.BF64.Ext3
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

section ScopeLvmMcaUd
-- WP-6 (UD). Section "One coordinate" is ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Fold.lean` (leanVM `0b850750`): `fold`, `foldBad`,
-- `McaBad`, `card_foldBad_le_of_mca` and their lemmas, without the ArkLib Johnson and exact-line
-- parts and without `foldMany` (unused downstream). The unique-decoding counts are new; their line
-- bound is `LvmUdBW.lineBad_cover` (after flock-recursive `mca_ud_line`).

-- ===== merged from `LvmUdBW` (GOLF module merge: `LvmUdBW.lean` is now a stub importing `LvmMcaUd`) =====
section
-- WP-6 (UD). Ported from flock-recursive `FRProximityFold.lean` sections `G6_FRProximityBW` and
-- `G6_FRProximityLine` (branch kk/base `c52529eb`): `mul_mem_degreeLT`, `poly_eq_zero_of_vanish`,
-- `bw_unique`, `polyOf`, `colPoly`, `rowPoly`, `bwRes`, `bwMap`, `bw_exists`, `bw_E_ne`,
-- `bw_few_zero_cols`, `line_eq_root`, `mca_ud_line_cover`. Changes: positions are any finite type
-- `ι` with an embedding `domain : ι ↪ F` (FR: `Fin n` and an injective `x`); the line is
-- `u₀ + z u₁` (FR: `u₀ + z (u₁ − u₀)`); the threshold is an agreement count `A` (FR: `n − e`).

/-!
# Correlated agreement on lines in the unique-decoding range (Berlekamp–Welch with a variable)

Generic over a field `F`, a finite position type `ι` (`n = |ι|`), `domain : ι ↪ F`, the code
`C = RS[F, domain, k]` and an error bound `e` with `2e + k ≤ n` (`2e < d = n − k + 1`).

For words `u₀ u₁ : ι → F`, `lineBad C e u₀ u₁` is the set of `z` for which `u₀ + z u₁` agrees with
a codeword `w` on at least `n − e` positions but **no** pair `v₀ v₁ ∈ C` has joint agreement with
`(u₀, u₁)` exactly equal to that agreement set. **`lineBad_cover`**: that set is covered by a
finite set of at most `lineMca n k e = k e + n` elements. No threshold on the number of close `z`
is needed; the bound holds in every field.

The proof (Berlekamp–Welch with a variable `Z`, solved by counting rather than by a rank argument
over `F(Z)`; FR's argument):

1. **Interpolation** (`bw_exists`). With `a := n − k − e ≥ e`, there are coefficient arrays
   `E` (`X`-degree `≤ a`, `Z`-degree `≤ e`) and `N` (`X`-degree `< n − e`, `Z`-degree `≤ e + 1`),
   not both zero, with `N(x_j, Z) = E(x_j, Z) · (u₀_j + Z u₁_j)` in `F[Z]` for every `j`:
   `(a+1)(e+1) + (n−e)(e+2)` unknowns against `n (e+2)` linear equations.
2. `E ≠ 0` (else `N` vanishes at `n` points with `X`-degree `< n`), so `E(x_j, Z) = 0` for at
   most `a` positions (`bw_few_zero_cols`); pick `k` positions `J` with `E(x_j, Z) ≠ 0`, and let
   `v₀, v₁ ∈ C` interpolate `u₀, u₁` on `J`.
3. For `z` off the `≤ k e` roots of the `E(x_j, Z)`, `j ∈ J`, and `u₀ + z u₁` close to `w = P(x)`:
   `bw_unique` gives `N(X, z) = E(X, z) P`, so `u₀ + z u₁ = P` on `J`, so `w = v₀ + z v₁`.
4. Off the joint agreement set of `(u₀, u₁)` with `(v₀, v₁)`, `u₀ + z u₁ − (v₀ + z v₁)` is a
   nonzero affine function of `z` at each position: at most `n` further values of `z` add an
   agreement. For every other close `z` the agreement set is exactly the joint one.
-/

namespace LeanVM.Protocol.Whir.Ud

open Polynomial Finset

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

variable [DecidableEq F]

end LeanVM.Protocol.Whir.Ud
end
-- ===== end of `LvmUdBW` =====

/-!
# Folding preserves lists in the unique-decoding range (per fold challenge)

leanVM's WHIR round-by-round analysis (`Whir/Sound/Code.lean`, `card_foldStep_bad_le`) folds one
coordinate per sumcheck round, and consumes, per level code, a list bound and a count of the
challenges at which folding creates a list member that is not the fold of one
(`foldBad`, Annex B `lem:fold-list`). This module proves both in the unique-decoding range
`n + k ≤ 2 A` for `RS[F, domain, k]` at agreement threshold `A`:

* `card_mcaBad_le_ud`: the MCA event of a pair of rows has at most `mcaUd n k A = k (n − A) + n`
  challenges (`McaBad ⊆ lineBad`, then `lineBad_cover`);
* `card_foldBad_le_ud`: **the fold-list count**, at most `|ρ| · mcaUd n k A` challenges for a word
  with rows `Bool × ρ` (leanVM's `card_foldBad_le_of_mca`, the row-by-row union);
* `CodeFacts`, `codeFacts_ud`: the per-level hypothesis of the WHIR analysis (uniqueness at `k`,
  `k ≤ thr`, `listMax`, `mcaMax`) and its unique-decoding instance `listMax = 1`,
  `mcaMax = mcaUd n k A`; `udThr`, `codeFacts_udLevel` for `n = 2^(κ+R)`, `k = 2^κ`;
* `card_foldLuck_le`: per fold challenge, at most `n` challenges make a column on which two
  interleaved words differ agree after the fold (the extractor's luck, BLUEPRINT §6.2).
-/

namespace LeanVM.Protocol.Whir

open Finset

variable {F : Type*} [Field F] {ι ρ σ : Type*}

/-! ## One coordinate (leanVM `ToArkLib/Whir/Fold`) -/

/-- **The fold at `s`** of an interleaved word with rows `Bool × ρ`:
`fold s O u = (1 - s) O (false, u) + s O (true, u)`. -/
def fold (s : F) (O : Bool × ρ → ι → F) : ρ → ι → F :=
  fun u x ↦ (1 - s) * O (false, u) x + s * O (true, u) x

section List

variable [Fintype F] [Fintype ι] [Fintype ρ]

/-- The challenges at which folding the list differs from the list of the fold: the bad event of
Annex B, `lem:fold-list`. -/
noncomputable def foldBad [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F)) (A : ℕ)
    (O : Bool × ρ → ι → F) : Finset F :=
  univ.filter fun s ↦ iList C A (fold s O) ≠ (iList C A O).image (fold s)

end List

section UniqueDecoding

variable [Fintype ι] [DecidableEq ι] [DecidableEq F]

end UniqueDecoding

/-! ## The per-level hypothesis of the WHIR analysis -/

section Facts

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- **The code facts a WHIR level needs** (leanVM `Whir/Sound/Code.lean`, `LevelCode`, with its
Johnson-specific parameters replaced by fields): codewords agreeing on `k` coordinates are equal,
the threshold is at least `k`, every list has at most `listMax` members, and every word with rows
`Bool × ρ` has at most `|ρ| · mcaMax` fold-bad challenges. -/
structure CodeFacts (C : Submodule F (ι → F)) (k thr listMax mcaMax : ℕ) : Prop where
  /-- Two codewords agreeing on `k` coordinates are equal. -/
  uniq : ∀ c ∈ C, ∀ c' ∈ C, ∀ S : Finset ι, k ≤ S.card → (∀ x ∈ S, c x = c' x) → c = c'
  /-- The threshold is at least the dimension (`LevelCode.two_pow_le_thr`). -/
  k_le_thr : k ≤ thr
  /-- **The list bound** (`LevelCode.card_iList_le`). -/
  card_iList_le : ∀ (ρ : Type) [Fintype ρ] (O : ρ → ι → F), (iList C thr O).card ≤ listMax
  /-- **The fold-list count** (`LevelCode.card_foldBad_le`). -/
  card_foldBad_le : ∀ (ρ : Type) [Fintype ρ] (O : Bool × ρ → ι → F),
    (foldBad C thr O).card ≤ Fintype.card ρ * mcaMax

end Facts

section Controls

end Controls

section Luck

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ρ]

end Luck

end LeanVM.Protocol.Whir

end ScopeLvmMcaUd

section ScopeLvmXDec
-- WP-13b: the pure decoder of `C_rec` (BLUEPRINT §6.2 steps 5–6) and its correctness. New on the model of
-- rf-k/submissions/flock-recursive/lean/FRXLevel.lean@8bff272b (`level_decode`: interpolate on the first `k`
-- agreeing positions, then the butterflies) and FRXBaryDefs.lean (`decode_agree`); the proof uses the ported
-- `Lvm.Nb.decode_row` (FR `decode_row`).

-- (GOLF2: 22 declarations that `certified` does not use moved verbatim to `LvmXDecUdOff`, outside its import closure.)

-- ===== merged from `LvmXEnc` (GOLF module merge: `LvmXEnc.lean` is now a stub importing `LvmXDec`) =====
section
-- WP-13b. adapted from rf-k/submissions/flock-recursive/lean@8bff272b, generic over the field:
-- FRRS.lean (sections Generic (`rsCode` part), Bits, Tensor, NovelBasis, Linear, Enc), FRSoundnessCoreTruths.lean
-- (section `Twin`, formerly `FRRSEval`), FRXBaryDefs.lean (sections `Bfly`, `Pure`) and FRXFwd.lean (section
-- `FRXEncB`, generalised from FR's domain `D` to any additive `pt`: `pt_block`, `normW_block`, `fwdRun_block`,
-- `fwdRun_enc`). Namespace `FR` → `Lvm.Nb`. Proofs verbatim except where the generalisation needs it.

/-!
# The novel basis, its encoder, the additive NTT and interpolation (generic)

Over a field `L` of characteristic 2 with a domain `pt : ℕ → L` additive in the bits
(`pt (a xor b) = pt a + pt b`) and injective on `[0, 2^N)`, and an extension `M ⊇ L`:

* `normW pt v = Ŵ_v` (LCH14's normalised subspace polynomial `W_v / W_v(pt 2^v)`,
  `W_v = Π_{a < 2^v} (X − pt a)`), `novelX pt x = X_x = Π_{v ∈ bits x} Ŵ_v`;
* `enc`, `encN`: `Enc_k(c)[j] = Σ_{x<k} c_x X_x(pt j)`, injective for `k ≤ n ≤ 2^N`
  (`enc_injective`); its range is the Reed–Solomon code on `pt` (`encCode_eq_rsCode`);
* `wRow`, `wAt`: the computable table `Ŵ_v(pt 2^i)` (LCH recursion) and `Ŵ_v(pt j)` by additivity
  (`wAt_eq`);
* `coeffsAt` (the inverse additive NTT, top-down) and `bflyRun` (the same, bottom-up in place):
  values on `pt [0, 2^ℓ)` to novel-basis coefficients (`coeffs_spec`, `coeffs_unique`,
  `bflyRun_coeffs`);
* `fwdRun` (the forward additive NTT, in place): `Enc` of a zero-padded message at every position
  (`fwdRun_enc`);
* `interpF` (Lagrange interpolation at `pt`), `interpF_eq`, `decode_row` (interpolate on `2^ℓ`
  agreeing positions, then take coefficients: the message), and the barycentric forms
  `interpF_self`, `interpF_bary`.

lvm's instance (`L = K = BF64`, `pt j = K.ofBits j`, `N = 15`) is in `LvmXDec`.
-/

namespace Lvm.Nb

open Polynomial Finset

section Generic

variable {K : Type*} [Field K] {n : ℕ}

variable [DecidableEq K]

/-- Two polynomials of degree `< k` agreeing at `k` distinct points `x j`, `j ∈ S`, are equal. -/
theorem poly_eq_of_agree {x : Fin n → K} (hx : Function.Injective x) {k : ℕ} {p q : K[X]}
    (hp : p.degree < k) (hq : q.degree < k) (S : Finset (Fin n)) (hS : k ≤ S.card)
    (h : ∀ j ∈ S, p.eval (x j) = q.eval (x j)) : p = q := by
  have hS' : (k : WithBot ℕ) ≤ (S.image x).card := by
    rw [card_image_of_injective _ hx]; exact_mod_cast hS
  exact eq_of_degrees_lt_of_eval_finset_eq _ (hp.trans_le hS') (hq.trans_le hS')
    (forall_mem_image.2 h)

end Generic

/-! ## Bit products, `eq` on the bits, the tensor identity -/

section Bits

variable {R : Type*} [CommMonoid R]

/-- `∏_{i<ℓ} (f_i if bit i of j else g_i)`. -/
def bitSel (f g : ℕ → R) (ℓ j : ℕ) : R := ∏ i ∈ range ℓ, if j.testBit i then f i else g i

/-- `∏_{i<ℓ} f_i^{bit_i j}` (spartan-srom's `bitProd`). -/
def bitProd (f : ℕ → R) (ℓ j : ℕ) : R := bitSel f 1 ℓ j

theorem bitSel_succ_lo (f g : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitSel f g (ℓ + 1) j = bitSel f g ℓ j * g ℓ := by
  simp only [bitSel, prod_range_succ, Nat.testBit_lt_two_pow hj, Bool.false_eq_true, ↓reduceIte]

theorem bitSel_succ_hi (f g : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitSel f g (ℓ + 1) (2 ^ ℓ + j) = bitSel f g ℓ j * f ℓ := by
  simp only [bitSel, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj,
    Bool.not_false, ite_true]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hi)]

theorem bitProd_succ_lo (f : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitProd f (ℓ + 1) j = bitProd f ℓ j := by
  simp only [bitProd, bitSel_succ_lo _ _ hj, Pi.one_apply, mul_one]

theorem bitProd_succ_hi (f : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitProd f (ℓ + 1) (2 ^ ℓ + j) = bitProd f ℓ j * f ℓ := bitSel_succ_hi _ _ hj

/-- Induction on `ℓ` for statements about `j < 2^ℓ`, splitting off the top bit (spartan-srom). -/
theorem bit_induction {P : ℕ → ℕ → Prop} (h0 : P 0 0)
    (hlo : ∀ ℓ j, j < 2 ^ ℓ → P ℓ j → P (ℓ + 1) j)
    (hhi : ∀ ℓ j, j < 2 ^ ℓ → P ℓ j → P (ℓ + 1) (2 ^ ℓ + j)) : ∀ ℓ j, j < 2 ^ ℓ → P ℓ j := by
  intro ℓ
  induction ℓ with
  | zero => intro j hj; rwa [Nat.lt_one_iff.1 hj]
  | succ ℓ ih =>
    intro j hj
    by_cases hlt : j < 2 ^ ℓ
    · exact hlo ℓ j hlt (ih j hlt)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      have : j' < 2 ^ ℓ := by rw [pow_succ] at hj; (clear * - hj; omega)
      exact hhi ℓ j' this (ih j' this)

/-- `bitProd f ℓ j` does not depend on `ℓ` once `j < 2^ℓ`. -/
theorem bitProd_congr (f : ℕ → R) {ℓ ℓ' j : ℕ} (hj : j < 2 ^ ℓ) (hj' : j < 2 ^ ℓ') :
    bitProd f ℓ j = bitProd f ℓ' j := by
  have key : ∀ a b, j < 2 ^ a → a ≤ b → bitProd f b j = bitProd f a j := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      rw [bitProd_succ_lo _ (ha.trans_le (Nat.pow_le_pow_right (by norm_num) hab)), ih]
  rcases le_total ℓ ℓ' with h | h
  · exact (key _ _ hj h).symm
  · exact key _ _ hj' h

end Bits

section Tensor

variable {R : Type*} [CommRing R]

end Tensor

/-! ## The novel basis (LCH14; BLUEPRINT §2.1, Appendix A.1) -/

section NovelBasis

variable {L : Type*} [Field L]

/-- The subspace vanishing polynomial `W_v(X) = ∏_{a < 2^v} (X − pt a)`. -/
noncomputable def subW (pt : ℕ → L) (v : ℕ) : L[X] := ∏ a ∈ range (2 ^ v), (X - C (pt a))

/-- The normalised `Ŵ_v = W_v / W_v(pt (2^v))`. -/
noncomputable def normW (pt : ℕ → L) (v : ℕ) : L[X] :=
  C ((subW pt v).eval (pt (2 ^ v)))⁻¹ * subW pt v

/-- The novel basis polynomial `X_x = ∏_{v ∈ bits x} Ŵ_v`. -/
noncomputable def novelX (pt : ℕ → L) (x : ℕ) : L[X] := bitProd (normW pt) x x

theorem eval_subW (pt : ℕ → L) (v : ℕ) (y : L) :
    (subW pt v).eval y = ∏ a ∈ range (2 ^ v), (y - pt a) := by
  simp only [subW, eval_prod, eval_sub, eval_X, eval_C]

theorem subW_monic (pt : ℕ → L) (v : ℕ) : (subW pt v).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (pt a)

theorem natDegree_subW (pt : ℕ → L) (v : ℕ) : (subW pt v).natDegree = 2 ^ v := by
  rw [subW, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (pt a)]
  simp only [natDegree_sub_C, natDegree_X, sum_const, card_range, smul_eq_mul, mul_one]

variable {pt : ℕ → L} {N : ℕ}

/-- `W_v(pt (2^v)) ≠ 0` for `v < N` when `pt` is injective on `[0, 2^N)`. -/
theorem subW_eval_ne (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v < N) :
    (subW pt v).eval (pt (2 ^ v)) ≠ 0 := by
  have hvN : 2 ^ v < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hv
  rw [eval_subW, prod_ne_zero_iff]
  intro a ha h
  have := hpt (Set.mem_Iio.2 hvN) (Set.mem_Iio.2 ((mem_range.1 ha).trans hvN)) (sub_eq_zero.1 h)
  exact absurd (mem_range.1 ha) (by (clear * - this; omega))

theorem normW_eval_self (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v < N) :
    (normW pt v).eval (pt (2 ^ v)) = 1 := by
  rw [normW, eval_mul, eval_C, inv_mul_cancel₀ (subW_eval_ne hpt hv)]

/-- `Ŵ_v` vanishes on `pt a`, `a < 2^v`. -/
theorem normW_eval_lt (pt : ℕ → L) {v a : ℕ} (ha : a < 2 ^ v) : (normW pt v).eval (pt a) = 0 := by
  rw [normW, eval_mul, eval_C, eval_subW pt v (pt a), prod_eq_zero (mem_range.2 ha) (sub_self _),
    mul_zero]

theorem normW_natDegree (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v < N) :
    normW pt v ≠ 0 ∧ (normW pt v).natDegree = 2 ^ v := by
  have hc : ((subW pt v).eval (pt (2 ^ v)))⁻¹ ≠ 0 := inv_ne_zero (subW_eval_ne hpt hv)
  refine ⟨mul_ne_zero (C_ne_zero.2 hc) (subW_monic pt v).ne_zero, ?_⟩
  rw [normW, natDegree_C_mul hc, natDegree_subW]

theorem novelX_eq_bitProd (pt : ℕ → L) {ℓ x : ℕ} (hx : x < 2 ^ ℓ) :
    novelX pt x = bitProd (normW pt) ℓ x :=
  bitProd_congr _ Nat.lt_two_pow_self hx

/-- **`novelX_natDegree`**: `X_x ≠ 0` has degree exactly `x` for `x < 2^N`. -/
theorem novelX_natDegree (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {x : ℕ} (hx : x < 2 ^ N) :
    novelX pt x ≠ 0 ∧ (novelX pt x).natDegree = x := by
  rw [novelX_eq_bitProd pt hx]
  have key : ∀ ℓ j, j < 2 ^ ℓ → ℓ ≤ N →
      bitProd (normW pt) ℓ j ≠ 0 ∧ (bitProd (normW pt) ℓ j).natDegree = j := by
    apply bit_induction
    · intro _; simp only [bitProd, bitSel, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, prod_const_one, ne_eq, one_ne_zero, not_false_eq_true, natDegree_one, and_self]
    · intro ℓ j hj ih hℓ; rw [bitProd_succ_lo _ hj]; exact ih (by (clear * - ℓ N x j hℓ; omega))
    · intro ℓ j hj ih hℓ
      obtain ⟨h0, hd⟩ := ih (by (clear * - ℓ N x j hℓ; omega))
      obtain ⟨hW0, hWd⟩ := normW_natDegree hpt (show ℓ < N by omega)
      rw [bitProd_succ_hi _ hj]
      exact ⟨mul_ne_zero h0 hW0, by rw [natDegree_mul h0 hW0, hd, hWd, add_comm]⟩
  exact key N x hx le_rfl

end NovelBasis

/-! ## `W_v` is additive on a subspace domain (`W_linear`) -/

section Linear

variable {L : Type*} [Field L] [CharP L 2] {pt : ℕ → L}

theorem two_pow_add_eq_xor {v a : ℕ} (ha : a < 2 ^ v) : 2 ^ v + a = 2 ^ v ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i v with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp only [h.ne', decide_false, Bool.false_bne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; simp only [Bool.not_false, decide_true, Bool.bne_false]
  · have h1 : 2 ^ v + a < 2 ^ i :=
      calc 2 ^ v + a < 2 ^ v + 2 ^ v := by (clear * - ha; omega)
        _ = 2 ^ (v + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.testBit_lt_two_pow h1,
      Nat.testBit_lt_two_pow (ha.trans (Nat.pow_lt_pow_right (by norm_num) h))]
    simp only [h.ne, decide_false, bne_self_eq_false]

omit [CharP L 2] in
/-- The recursion `W_{v+1}(y) = W_v(y) (W_v(y) − W_v(pt 2^v))`, given the additivity of `W_v`. -/
theorem eval_subW_succ (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) {v : ℕ}
    (hW : ∀ y z, (subW pt v).eval (y + z) = (subW pt v).eval y + (subW pt v).eval z) (y : L) :
    (subW pt (v + 1)).eval y =
      (subW pt v).eval y * ((subW pt v).eval y - (subW pt v).eval (pt (2 ^ v))) := by
  have hsh : (subW pt v).eval y - (subW pt v).eval (pt (2 ^ v)) =
      (subW pt v).eval (y - pt (2 ^ v)) := by
    rw [sub_eq_iff_eq_add, ← hW, sub_add_cancel]
  rw [hsh, eval_subW pt (v + 1) y, eval_subW pt v y, eval_subW pt v (y - pt (2 ^ v)), pow_succ,
    mul_two, prod_range_add]
  congr 1
  refine prod_congr rfl fun a ha => ?_
  rw [two_pow_add_eq_xor (mem_range.1 ha), hadd]
  ring

/-- **`W_linear`** (Appendix A.1): on a domain with `pt (a xor b) = pt a + pt b`, every `W_v` is
additive (a linearised polynomial). -/
theorem subW_add (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (v : ℕ) (y z : L) :
    (subW pt v).eval (y + z) = (subW pt v).eval y + (subW pt v).eval z := by
  induction v generalizing y z with
  | zero =>
    have h0 : pt 0 = 0 := by simpa only [Nat.xor_self, left_eq_add] using hadd 0 0
    simp only [eval_subW, pow_zero, range_one, prod_singleton, h0, sub_zero]
  | succ v ih =>
    rw [eval_subW_succ hadd ih, eval_subW_succ hadd ih, eval_subW_succ hadd ih, ih]
    linear_combination ((subW pt v).eval y * (subW pt v).eval z) * CharTwo.two_eq_zero (R := L)

theorem normW_add (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (v : ℕ) (y z : L) :
    (normW pt v).eval (y + z) = (normW pt v).eval y + (normW pt v).eval z := by
  simp only [normW, eval_mul, eval_C, subW_add hadd, mul_add]

/-- The LCH recursion on normalised values: with `p = pt 2^{v+1}`,
`Ŵ_{v+1}(y) = Ŵ_v(y)(Ŵ_v(y) − 1) / (Ŵ_v(p)(Ŵ_v(p) − 1))`. -/
theorem normW_succ (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) {N : ℕ}
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v + 1 < N) (y : L) :
    (normW pt (v + 1)).eval y =
      (normW pt v).eval y * ((normW pt v).eval y - 1) /
        ((normW pt v).eval (pt (2 ^ (v + 1))) * ((normW pt v).eval (pt (2 ^ (v + 1))) - 1)) := by
  have hc := subW_eval_ne hpt (show v < N by (clear * - hv; omega))
  have hc1 := subW_eval_ne hpt hv
  simp only [normW, eval_mul, eval_C] at hc1 ⊢
  rw [eval_subW_succ hadd (subW_add hadd v), eval_subW_succ hadd (subW_add hadd v)] at *
  set a := (subW pt v).eval y
  set b := (subW pt v).eval (pt (2 ^ (v + 1)))
  set c := (subW pt v).eval (pt (2 ^ v))
  have hb : b * (b - c) ≠ 0 := hc1
  have hb' : c⁻¹ * b * (c⁻¹ * b - 1) ≠ 0 := by
    rw [show c⁻¹ * b * (c⁻¹ * b - 1) = c⁻¹ * c⁻¹ * (b * (b - c)) by field_simp]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hc) (inv_ne_zero hc)) hb
  field_simp

end Linear

/-! ## The encoding `Enc_k` (BLUEPRINT §2.1) -/

section Enc

variable {L M : Type*} [Field L] [Field M] [Algebra L M]

/-- **`Enc_k`**: `Enc_k(c)[j] = Σ_{x<k} c_x X_x(pt j)` for `c ∈ M^k`, `j < n`; the message is the
vector of novel-basis coefficients. -/
noncomputable def enc (pt : ℕ → L) (n k : ℕ) (c : Fin k → M) : Fin n → M :=
  fun j => ∑ x : Fin k, c x * algebraMap L M ((novelX pt x).eval (pt j))

/-- The polynomial `Σ_x c_x X_x ∈ M[X]` that `Enc_k(c)` evaluates. -/
noncomputable def encPoly (pt : ℕ → L) {k : ℕ} (c : Fin k → M) : M[X] :=
  ∑ x : Fin k, C (c x) * (novelX pt x).map (algebraMap L M)

theorem encPoly_eval (pt : ℕ → L) (n k : ℕ) (c : Fin k → M) (j : Fin n) :
    (encPoly pt c).eval (algebraMap L M (pt j)) = enc pt n k c j := by
  simp only [encPoly, enc, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply]

variable {pt : ℕ → L} {N : ℕ}

theorem novelX_map (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {x : ℕ} (hx : x < 2 ^ N) :
    ((novelX pt x).map (algebraMap L M)).natDegree = x ∧
      ((novelX pt x).map (algebraMap L M)).leadingCoeff ≠ 0 := by
  obtain ⟨h0, hd⟩ := novelX_natDegree hpt hx
  refine ⟨by rw [natDegree_map, hd], ?_⟩
  rw [leadingCoeff_map, ne_eq, map_eq_zero, leadingCoeff_eq_zero]
  exact h0

theorem encPoly_mem (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {k : ℕ} (hk : k ≤ 2 ^ N)
    (c : Fin k → M) : encPoly pt c ∈ degreeLT M k := by
  refine sum_mem fun x _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_le_natDegree.trans_lt ?_))
  rw [(novelX_map (M := M) hpt (x.2.trans_le hk)).1]; exact_mod_cast x.2

/-- `Σ_x c_x X_x ≠ 0` for `c ≠ 0`: its coefficient at the top nonzero index `t` is
`c_t · lc(X_t) ≠ 0`. -/
theorem encPoly_ne_zero (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {k : ℕ} (hk : k ≤ 2 ^ N)
    {c : Fin k → M} (h : c ≠ 0) : encPoly pt c ≠ 0 := by
  classical
  have hne : (univ.filter fun x => c x ≠ 0).Nonempty := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h; exact ⟨x, by simpa only [ne_eq, mem_filter, mem_univ, true_and, Pi.zero_apply] using hx⟩
  set t := (univ.filter fun x => c x ≠ 0).max' hne
  have ht : c t ≠ 0 := by simpa only [ne_eq, mem_filter, mem_univ, true_and] using (univ.filter fun x => c x ≠ 0).max'_mem hne
  intro h0
  have hc := congrArg (fun p => p.coeff t) h0
  simp only [encPoly, finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
  rw [sum_eq_single t] at hc
  · obtain ⟨hdeg, hlc⟩ := novelX_map (M := M) hpt (t.2.trans_le hk)
    rw [leadingCoeff, hdeg] at hlc
    exact mul_ne_zero ht hlc hc
  · intro x _ hxt
    by_cases hx : c x = 0
    · simp only [hx, coeff_map, zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by
      rw [(novelX_map (M := M) hpt (x.2.trans_le hk)).1]
      exact (le_max' _ x (by simpa only [ne_eq, mem_filter, mem_univ, true_and] using hx)).lt_of_ne hxt), mul_zero]
  · simp only [mem_univ, not_true_eq_false, coeff_map, mul_eq_zero, map_eq_zero, IsEmpty.forall_iff]

/-- **`enc_injective`** (`coeffs_of_values` is well defined): with `k ≤ n` points, `Enc_k` is
injective, so a codeword has one message. -/
theorem enc_injective (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {n k : ℕ} (hk : k ≤ 2 ^ N)
    (hn : n ≤ 2 ^ N) (hkn : k ≤ n) : Function.Injective (enc (M := M) pt n k) := by
  classical
  intro c c' h
  by_contra hne
  apply encPoly_ne_zero hpt hk (sub_ne_zero.2 hne)
  have hinj : Function.Injective fun j : Fin n => algebraMap L M (pt j) := fun a b e =>
    Fin.ext (hpt (Set.mem_Iio.2 (a.2.trans_le hn)) (Set.mem_Iio.2 (b.2.trans_le hn))
      ((algebraMap L M).injective e))
  have hc := poly_eq_of_agree hinj (mem_degreeLT.1 (encPoly_mem hpt hk c))
    (mem_degreeLT.1 (encPoly_mem hpt hk c')) univ (by simpa only [card_univ, Fintype.card_fin] using hkn) fun j _ => by
      rw [encPoly_eval pt n k, encPoly_eval pt n k, h]
  rw [show encPoly pt (c - c') = encPoly pt c - encPoly pt c' by
    simp only [encPoly, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib], hc, sub_self]

end Enc
section Twin

variable {L : Type*} [Field L]

/-- **The basis table row** `v`: `(Ŵ_v(pt 2^i))_{i<N}`, by the LCH recursion on values. -/
def wRow (pt : ℕ → L) (N : ℕ) : ℕ → List L
  | 0 => (List.range N).map fun i => (pt (2 ^ i) - pt 0) / (pt 1 - pt 0)
  | v + 1 =>
    let r := wRow pt N v
    let b := r.getD (v + 1) 0
    r.map fun a => a * (a - 1) / (b * (b - 1))

/-- **`Ŵ_v(pt j)`** from the table: the sum over the set bits `i` of `j` of `Ŵ_v(pt 2^i)`. -/
def wAt (pt : ℕ → L) (N v j : ℕ) : L :=
  ∑ i ∈ range N, if j.testBit i then (wRow pt N v).getD i 0 else 0

theorem wRow_length (pt : ℕ → L) (N : ℕ) : ∀ v, (wRow pt N v).length = N
  | 0 => by simp only [wRow, List.length_map, List.length_range]
  | v + 1 => by simp only [wRow, List.getD_eq_getElem?_getD, List.length_map, wRow_length pt N v]

theorem normW_zero_eval (pt : ℕ → L) (y : L) :
    (normW pt 0).eval y = (y - pt 0) / (pt 1 - pt 0) := by
  simp only [normW, pow_zero, eval_subW, range_one, prod_singleton, mul_comm, eval_mul, eval_C, div_eq_mul_inv]

variable [CharP L 2] {pt : ℕ → L} {N : ℕ}

/-- The table holds the values of `Ŵ_v` at the basis points. -/
theorem wRow_spec (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ v, v < N → ∀ i, i < N → (wRow pt N v).getD i 0 = (normW pt v).eval (pt (2 ^ i)) := by
  intro v
  induction v with
  | zero =>
    intro _ i hi
    simp only [wRow, List.getD_eq_getElem?_getD, List.length_map, List.length_range, hi, getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some, normW_zero_eval]
  | succ v ih =>
    intro hv i hi
    have hlen := wRow_length pt N v
    rw [wRow, List.getD_eq_getElem _ _ (by simpa only [List.getD_eq_getElem?_getD, List.length_map, hlen]), List.getElem_map,
      ← List.getD_eq_getElem _ 0, ih (by omega) i hi, ih (by omega) (v + 1) hv,
      normW_succ hadd hpt hv]

omit [CharP L 2] in
/-- `pt j` is the sum of `pt 2^i` over the set bits `i` of `j < 2^ℓ`. -/
theorem pt_bits (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) :
    ∀ ℓ j, j < 2 ^ ℓ → pt j = ∑ i ∈ range ℓ, if j.testBit i then pt (2 ^ i) else 0 := by
  have h0 : pt 0 = 0 := by simpa only [Nat.xor_self, left_eq_add] using hadd 0 0
  apply bit_induction
  · simp only [h0, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  · intro ℓ j hj ih
    rw [sum_range_succ, Nat.testBit_lt_two_pow hj, ih]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  · intro ℓ j hj ih
    rw [two_pow_add_eq_xor hj, hadd, ← two_pow_add_eq_xor hj, sum_range_succ,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj, ih]
    simp only [Bool.not_false, ite_true]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hi)]

theorem normW_eval_sum (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (v : ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → L) :
    (normW pt v).eval (∑ i ∈ s, g i) = ∑ i ∈ s, (normW pt v).eval (g i) := by
  classical
  have h0 : (normW pt v).eval 0 = 0 := by simpa only [add_zero, left_eq_add] using normW_add hadd v 0 0
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, h0]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, normW_add hadd, ih]

/-- **`wAt_eq`**: the table value is `Ŵ_v(pt j)` (`v < N`, `j < 2^N`). -/
theorem wAt_eq (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (hpt : Set.InjOn pt (Set.Iio (2 ^ N)))
    {v j : ℕ} (hv : v < N) (hj : j < 2 ^ N) : wAt pt N v j = (normW pt v).eval (pt j) := by
  rw [pt_bits hadd N j hj, normW_eval_sum hadd, wAt]
  refine sum_congr rfl fun i hi => ?_
  split_ifs
  · exact wRow_spec hadd hpt v hv i (mem_range.1 hi)
  · simpa only [sum_const, card_empty, zero_nsmul, sum_const_zero] using (normW_eval_sum hadd v (∅ : Finset ℕ) fun _ => (0 : L)).symm

variable {M : Type*} [Field M] [Algebra L M]

/-! ## Values to coefficients, interpolation (S-D2; BLUEPRINT §6.2) -/

/-- `Enc` as a word indexed by `ℕ`: `encN pt c j = Σ_x c_x X_x(pt j)` (`enc pt n k c j` for
`j < n`, `enc_eq_encN`). -/
noncomputable def encN (pt : ℕ → L) {k : ℕ} (c : Fin k → M) (j : ℕ) : M :=
  ∑ x : Fin k, c x * algebraMap L M ((novelX pt x).eval (pt j))

omit [CharP L 2] in
theorem enc_eq_encN (pt : ℕ → L) {n k : ℕ} (c : Fin k → M) (j : Fin n) :
    enc pt n k c j = encN pt c j := rfl

omit [CharP L 2] in
theorem novelX_two_pow_add (pt : ℕ → L) {ℓ x : ℕ} (hx : x < 2 ^ ℓ) :
    novelX pt (2 ^ ℓ + x) = novelX pt x * normW pt ℓ := by
  rw [novelX_eq_bitProd pt (show 2 ^ ℓ + x < 2 ^ (ℓ + 1) by rw [pow_succ]; (clear * - ℓ x hx; omega)),
    bitProd_succ_hi _ hx, ← novelX_eq_bitProd pt hx]

/-- **The inverse additive NTT** on the coset `pt s + pt [0, 2^ℓ)`: from the values `y j` at
`pt (s + j)`, `j < 2^ℓ`, the novel-basis coefficients (`coeffsAt_spec`). One level: with
`α = Ŵ_ℓ(pt s)`, the halves give `u = c_lo + α c_hi` and `w = c_lo + (α + 1) c_hi`. -/
def coeffsAt (pt : ℕ → L) (N : ℕ) : ℕ → ℕ → (ℕ → M) → ℕ → M
  | 0, _, y => y
  | ℓ + 1, s, y => fun x =>
    let u := coeffsAt pt N ℓ s y
    let w := coeffsAt pt N ℓ (s + 2 ^ ℓ) fun j => y (2 ^ ℓ + j)
    let α := algebraMap L M (wAt pt N ℓ s)
    if x < 2 ^ ℓ then u x - α * (w x - u x) else w (x - 2 ^ ℓ) - u (x - 2 ^ ℓ)

omit [CharP L 2] in
theorem sum_novel_succ (pt : ℕ → L) (ℓ : ℕ) (c : ℕ → M) (P : L) :
    ∑ x ∈ range (2 ^ (ℓ + 1)), c x * algebraMap L M ((novelX pt x).eval P) =
      ∑ x ∈ range (2 ^ ℓ), (c x + c (2 ^ ℓ + x) * algebraMap L M ((normW pt ℓ).eval P)) *
        algebraMap L M ((novelX pt x).eval P) := by
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [novelX_two_pow_add pt (mem_range.1 hx), eval_mul, map_mul]
  ring

/-- **`coeffsAt_spec`**: on a coset `pt s + pt [0, 2^ℓ)` (`pt (s + j) = pt s + pt j`), the
coefficients reproduce the values. -/
theorem coeffsAt_spec (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ ℓ s (y : ℕ → M), ℓ ≤ N → s + 2 ^ ℓ ≤ 2 ^ N → (∀ j < 2 ^ ℓ, pt (s + j) = pt s + pt j) →
      ∀ j < 2 ^ ℓ, ∑ x ∈ range (2 ^ ℓ),
        coeffsAt pt N ℓ s y x * algebraMap L M ((novelX pt x).eval (pt (s + j))) = y j := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro s y _ _ _ j hj
    obtain rfl : j = 0 := by simpa only [pow_zero, Order.lt_one_iff] using hj
    simp only [pow_zero, range_one, coeffsAt, add_zero, novelX, bitProd, bitSel, Pi.one_apply, sum_singleton, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, prod_const_one, eval_one, map_one, mul_one]
  | succ ℓ ih =>
    intro s y hN hs H j hj
    have hsN : s < 2 ^ N := by have := Nat.one_le_two_pow (n := ℓ + 1); (clear * - hs this; omega)
    have hα : (normW pt ℓ).eval (pt s) = wAt pt N ℓ s := (wAt_eq hadd hpt (by (clear * - hN; omega)) hsN).symm
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    have hW : ∀ i < 2 ^ ℓ, (normW pt ℓ).eval (pt i) = 0 := fun i hi => normW_eval_lt pt hi
    have hup : ∀ j' < 2 ^ ℓ, pt (2 ^ ℓ + j') = pt (2 ^ ℓ) + pt j' := fun j' h' => by
      rw [two_pow_add_eq_xor h', hadd]
    rw [sum_novel_succ]
    simp only [coeffsAt]
    by_cases hlo : j < 2 ^ ℓ
    · rw [H j (by (clear * - hj; omega)), normW_add hadd, hW j hlo, add_zero, hα, ← H j (by (clear * - hj; omega))]
      rw [← ih s y (by (clear * - hN; omega)) (by (clear * - hs hsN; omega)) (fun i hi => H i (by (clear * - hj hi; omega))) j hlo]
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      simp only [hx', ite_true, show ¬ (2 ^ ℓ + x < 2 ^ ℓ) from Nat.not_lt.2 (Nat.le_add_right _ _), ite_false,
        Nat.add_sub_cancel_left]
      ring
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlo)
      have hj' : j' < 2 ^ ℓ := by (clear * - hj; omega)
      have hP : pt (s + (2 ^ ℓ + j')) = pt (s + 2 ^ ℓ + j') := by rw [Nat.add_assoc]
      have H' : ∀ i < 2 ^ ℓ, pt (s + 2 ^ ℓ + i) = pt (s + 2 ^ ℓ) + pt i := fun i hi => by
        rw [Nat.add_assoc, H _ (by (clear * - hi; omega)), H _ (by (clear * - hi; omega)), hup i hi, add_assoc]
      have hWv : (normW pt ℓ).eval (pt (s + (2 ^ ℓ + j'))) = wAt pt N ℓ s + 1 := by
        rw [H _ (by (clear * - hj; omega)), normW_add hadd, hup j' hj', normW_add hadd, hW j' hj',
          normW_eval_self hpt (by (clear * - hN; omega)), add_zero, hα]
      rw [hWv, hP]
      rw [← ih (s + 2 ^ ℓ) (fun i => y (2 ^ ℓ + i)) (by (clear * - hN; omega)) (by (clear * - hs; omega)) H' j' hj']
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      simp only [hx', ite_true, show ¬ (2 ^ ℓ + x < 2 ^ ℓ) from Nat.not_lt.2 (Nat.le_add_right _ _), ite_false,
        Nat.add_sub_cancel_left, map_add, map_one]
      ring

/-- **`coeffs_of_values`**: the novel-basis message of the codeword whose values on
`pt 0, …, pt (2^ℓ − 1)` are `y` (the inverse additive NTT, `O(ℓ 2^ℓ)` butterflies). -/
def coeffsOfValues (pt : ℕ → L) (N ℓ : ℕ) (y : ℕ → M) : Fin (2 ^ ℓ) → M :=
  fun x => coeffsAt pt N ℓ 0 y x

/-- **`coeffs_spec`**: `Enc(coeffs_of_values y)` takes the values `y` on `pt [0, 2^ℓ)`. -/
theorem coeffs_spec (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ : ℕ} (hℓ : ℓ ≤ N) (y : ℕ → M) {j : ℕ}
    (hj : j < 2 ^ ℓ) : encN pt (coeffsOfValues pt N ℓ y) j = y j := by
  have h0 : pt 0 = 0 := by simpa only [Nat.xor_self, left_eq_add] using hadd 0 0
  have := coeffsAt_spec hadd hpt ℓ 0 y hℓ (by simpa only [zero_add] using Nat.pow_le_pow_right two_pos hℓ)
    (fun i _ => by simp only [zero_add, h0]) j hj
  rw [zero_add] at this
  rw [encN, ← this]
  exact Fin.sum_univ_eq_sum_range (fun x => coeffsAt pt N ℓ 0 y x *
    algebraMap L M ((novelX pt x).eval (pt j))) _

/-- The message is determined by the values on `pt [0, 2^ℓ)`: `coeffs_of_values` inverts
`Enc`. -/
theorem coeffs_unique (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ : ℕ} (hℓ : ℓ ≤ N) (y : ℕ → M)
    (c : Fin (2 ^ ℓ) → M) (hc : ∀ j < 2 ^ ℓ, encN pt c j = y j) :
    coeffsOfValues pt N ℓ y = c := by
  have hk : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos hℓ
  refine enc_injective (n := 2 ^ ℓ) hpt hk hk le_rfl (funext fun j => ?_)
  rw [enc_eq_encN, enc_eq_encN, coeffs_spec hadd hpt hℓ y j.2, hc j j.2]

end Twin
section Bfly

variable {L : Type*} [Field L] {M : Type*} [Field M] [Algebra L M]

/-- **One butterfly level** `l`: in each block of `2^(l+1)` at `base`, the halves' coefficients
`u` (low) and `w` (high) merge into `u − α (w − u)` (low) and `w − u` (high), with
`α = Ŵ_l(pt (s₀ + base))` (`coeffsAt`'s step). -/
def bflyLevel (pt : ℕ → L) (N s0 l : ℕ) (A : ℕ → M) (i : ℕ) : M :=
  let base := i / 2 ^ (l + 1) * 2 ^ (l + 1)
  let x := i % 2 ^ (l + 1)
  let u := A (base + x % 2 ^ l)
  let w := A (base + 2 ^ l + x % 2 ^ l)
  let α := algebraMap L M (wAt pt N l (s0 + base))
  if x < 2 ^ l then u - α * (w - u) else w - u

/-- **The iteration**: levels `0, …, ℓ − 1`. -/
def bflyRun (pt : ℕ → L) (N s0 : ℕ) : ℕ → (ℕ → M) → ℕ → M
  | 0, A => A
  | l + 1, A => bflyLevel pt N s0 l (bflyRun pt N s0 l A)

/-- **The block invariant**: after `l` levels, block `b` holds `coeffsAt` of its coset. -/
theorem bflyRun_block (pt : ℕ → L) (N s0 : ℕ) (y : ℕ → M) :
    ∀ l b x, x < 2 ^ l → bflyRun pt N s0 l y (b * 2 ^ l + x) =
      coeffsAt pt N l (s0 + b * 2 ^ l) (fun j => y (b * 2 ^ l + j)) x := by
  intro l
  induction l with
  | zero =>
    intro b x hx
    obtain rfl : x = 0 := by simpa only [pow_zero, Order.lt_one_iff] using hx
    simp only [bflyRun, pow_zero, mul_one, add_zero, coeffsAt]
  | succ l ih =>
    intro b x hx
    have hp : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ l := by positivity
    have hdiv : (b * 2 ^ (l + 1) + x) / 2 ^ (l + 1) = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx,
        Nat.zero_add]
    have hmod : (b * 2 ^ (l + 1) + x) % 2 ^ (l + 1) = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hu := ih (2 * b) (x % 2 ^ l) (Nat.mod_lt _ hpos)
    have hw := ih (2 * b + 1) (x % 2 ^ l) (Nat.mod_lt _ hpos)
    have e1 : 2 * b * 2 ^ l = b * 2 ^ (l + 1) := by rw [hp]; ring
    have e2 : (2 * b + 1) * 2 ^ l = b * 2 ^ (l + 1) + 2 ^ l := by rw [hp]; ring
    rw [e1] at hu
    rw [e2] at hw
    simp only [bflyRun, bflyLevel, hdiv, hmod, coeffsAt]
    rw [hu, hw]
    have hY : (fun j => y (b * 2 ^ (l + 1) + 2 ^ l + j)) =
        fun j => (fun j => y (b * 2 ^ (l + 1) + j)) (2 ^ l + j) := by
      funext j; rw [Nat.add_assoc]
    rw [hY, ← Nat.add_assoc]
    by_cases hx' : x < 2 ^ l
    · rw [if_pos hx', if_pos hx', Nat.mod_eq_of_lt hx']
    · rw [if_neg hx', if_neg hx', show x % 2 ^ l = x - 2 ^ l by
        rw [Nat.mod_eq_sub_mod (by (clear * - hmod e2 hx'; omega)), Nat.mod_eq_of_lt (by (clear * - hx hmod e2 hx'; omega))]]

/-- **The iteration is `coeffsAt`** on the array's first `2^ℓ` entries. -/
theorem bflyRun_eq (pt : ℕ → L) (N s0 ℓ : ℕ) (y : ℕ → M) {i : ℕ} (hi : i < 2 ^ ℓ) :
    bflyRun pt N s0 ℓ y i = coeffsAt pt N ℓ s0 y i := by
  simpa only [zero_mul, zero_add, add_zero] using bflyRun_block pt N s0 y ℓ 0 i hi

end Bfly

/-! ## The pure form -/

section Pure

variable {L : Type*} [Field L] {M : Type*} [Field M] [Algebra L M]

end Pure

/-- `b·2^k + j = b·2^k ⊕ j` for `j < 2^k`. -/
theorem mul_two_pow_add_eq_xor {b k j : ℕ} (hj : j < 2 ^ k) : b * 2 ^ k + j = b * 2 ^ k ^^^ j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases h : i < k
  · simp only [h, ↓reduceIte, ge_iff_le, show ¬(k ≤ i) by (clear * - h; omega), decide_false, Bool.false_and, Bool.false_bne]
  · rw [if_neg h, Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by norm_num)
      (by (clear * - h; omega))))]
    simp only [ge_iff_le, show k ≤ i by (clear * - h; omega), decide_true, Bool.true_and, Bool.bne_false]

/-- `pt` is additive on an aligned block: `pt (b·2^k + j) = pt (b·2^k) + pt j` (`j < 2^k`). -/
theorem pt_block {L : Type*} [Field L] {pt : ℕ → L} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    {b k j : ℕ} (hj : j < 2 ^ k) : pt (b * 2 ^ k + j) = pt (b * 2 ^ k) + pt j := by
  rw [mul_two_pow_add_eq_xor hj, hadd]

section Fwd

variable {L : Type*} [Field L] [CharP L 2] {M : Type*} [Field M] [Algebra L M]

/-- **One forward level** `l`: in each block of `2^(l+1)` at `base`, the halves `u` (low) and
`w` (high) become `u + α w` (low) and `u + α w + w` (high), `α = Ŵ_l(pt base)` (`bflyLevel`'s
inverse). -/
def fwdLevel (pt : ℕ → L) (N : ℕ) (l : ℕ) (A : ℕ → M) (i : ℕ) : M :=
  let base := i / 2 ^ (l + 1) * 2 ^ (l + 1)
  let x := i % 2 ^ (l + 1)
  let u := A (base + x % 2 ^ l)
  let w := A (base + 2 ^ l + x % 2 ^ l)
  let α := algebraMap L M (wAt pt N l base)
  if x < 2 ^ l then u + α * w else u + α * w + w

/-- **The forward iteration**: levels `ℓ − 1, ℓ − 2, …, 0`. -/
def fwdRun (pt : ℕ → L) (N : ℕ) : ℕ → (ℕ → M) → ℕ → M
  | 0, A => A
  | l + 1, A => fwdRun pt N l (fwdLevel pt N l A)

/-- `Ŵ_ℓ` on the block `b` of size `2^(ℓ+1)`: `Ŵ_ℓ(pt(b·2^(ℓ+1) + j))` is `α` on the low half
and `α + 1` on the high half. -/
theorem normW_block {pt : ℕ → L} {N : ℕ} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ b j : ℕ} (hN : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ N)
    (hj : j < 2 ^ (ℓ + 1)) :
    (normW pt ℓ).eval (pt (b * 2 ^ (ℓ + 1) + j)) =
      wAt pt N ℓ (b * 2 ^ (ℓ + 1)) + if j < 2 ^ ℓ then 0 else 1 := by
  have hℓ : ℓ < N := by
    by_contra h
    have : 2 ^ (N + 1) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (by (clear * - h; omega))
    have h2 : 2 ^ (ℓ + 1) ≤ (b + 1) * 2 ^ (ℓ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    have h3 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N)
    (clear * - hN this h2 h3; omega)
  have hb : b * 2 ^ (ℓ + 1) < 2 ^ N := by
    have : 0 < 2 ^ (ℓ + 1) := by positivity
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) this) hN
  rw [pt_block hadd hj, normW_add hadd, wAt_eq hadd hpt hℓ hb]
  congr 1
  split_ifs with h
  · exact normW_eval_lt pt h
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [two_pow_add_eq_xor (show j' < 2 ^ ℓ by (clear * - hj; omega)), hadd, normW_add hadd,
      normW_eval_lt pt (show j' < 2 ^ ℓ by (clear * - hj; omega)), add_zero]
    exact normW_eval_self hpt hℓ

/-- **The block invariant**: after the levels `ℓ − 1, …, 0`, position `j` of block `b` holds the
value at `pt(b·2^ℓ + j)` of the block's coefficients. -/
theorem fwdRun_block {pt : ℕ → L} {N : ℕ} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ (ℓ : ℕ) (A : ℕ → M) (b j : ℕ), j < 2 ^ ℓ → (b + 1) * 2 ^ ℓ ≤ 2 ^ N →
    fwdRun pt N ℓ A (b * 2 ^ ℓ + j) = ∑ x ∈ range (2 ^ ℓ),
      A (b * 2 ^ ℓ + x) * algebraMap L M ((novelX pt x).eval (pt (b * 2 ^ ℓ + j))) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro A b j hj _
    obtain rfl : j = 0 := by simpa only [pow_zero, Order.lt_one_iff] using hj
    simp only [fwdRun, pow_zero, mul_one, add_zero, range_one, novelX, bitProd, bitSel, Pi.one_apply, sum_singleton, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, prod_const_one, eval_one, map_one]
  | succ ℓ ih =>
    intro A b j hj hN
    have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ ℓ := by positivity
    -- the level's value at the two halves
    have hval : ∀ x < 2 ^ ℓ, ∀ e < 2, fwdLevel pt N ℓ A ((2 * b + e) * 2 ^ ℓ + x) =
        A (b * 2 ^ (ℓ + 1) + x) + algebraMap L M (wAt pt N ℓ (b * 2 ^ (ℓ + 1))) *
          A (b * 2 ^ (ℓ + 1) + 2 ^ ℓ + x) + if e = 0 then 0 else A (b * 2 ^ (ℓ + 1) + 2 ^ ℓ + x) := by
      intro x hx e he
      have hi : (2 * b + e) * 2 ^ ℓ + x = b * 2 ^ (ℓ + 1) + (e * 2 ^ ℓ + x) := by rw [hp]; ring
      have hlt : e * 2 ^ ℓ + x < 2 ^ (ℓ + 1) := by
        rw [hp]; interval_cases e <;> (clear * - hx hi; omega)
      have hdiv : (b * 2 ^ (ℓ + 1) + (e * 2 ^ ℓ + x)) / 2 ^ (ℓ + 1) = b := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
          Nat.zero_add]
      have hmod : (b * 2 ^ (ℓ + 1) + (e * 2 ^ ℓ + x)) % 2 ^ (ℓ + 1) = e * 2 ^ ℓ + x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hxm : (e * 2 ^ ℓ + x) % 2 ^ ℓ = x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      rw [hi, fwdLevel]
      simp only [hdiv, hmod, hxm]
      interval_cases e
      · simp only [zero_mul, zero_add, hx, ↓reduceIte, add_zero]
      · rw [if_neg (by (clear * - hi hmod hxm; omega)), if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))]
    -- the target, split by the top coefficient bit
    have hN' : (2 * b + 1 + 1) * 2 ^ ℓ ≤ 2 ^ N := by
      have : (2 * b + 1 + 1) * 2 ^ ℓ = (b + 1) * 2 ^ (ℓ + 1) := by rw [hp]; ring
      (clear * - hN this; omega)
    have key : ∀ e < 2, ∀ j' < 2 ^ ℓ, j = e * 2 ^ ℓ + j' →
        fwdRun pt N (ℓ + 1) A (b * 2 ^ (ℓ + 1) + j) = ∑ x ∈ range (2 ^ (ℓ + 1)),
          A (b * 2 ^ (ℓ + 1) + x) * algebraMap L M ((novelX pt x).eval (pt (b * 2 ^ (ℓ + 1) + j))) := by
      intro e he j' hj' hjj
      have hpos2 : b * 2 ^ (ℓ + 1) + j = (2 * b + e) * 2 ^ ℓ + j' := by rw [hjj, hp]; ring
      rw [fwdRun, hpos2, ih (fwdLevel pt N ℓ A) (2 * b + e) j' hj' (by
        have : (2 * b + e + 1) * 2 ^ ℓ ≤ (2 * b + 1 + 1) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ (by (clear * - he; omega))
        (clear * - hN' this; omega))]
      rw [← hpos2, sum_novel_succ, normW_block hadd hpt (by rwa [show (b + 1) * 2 ^ (ℓ + 1) =
        (2 * b + 1 + 1) * 2 ^ ℓ by rw [hp]; ring]) hj]
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      rw [hval x hx' e he]
      have hjlt : (j < 2 ^ ℓ) ↔ e = 0 := by
        constructor
        · intro h; by_contra h'; have : e = 1 := by (clear * - he h'; omega)
          subst this; (clear * - h hjj; omega)
        · intro h; subst h; (clear * - hj' hjj; omega)
      by_cases h0 : e = 0
      · rw [if_pos h0, if_pos (hjlt.2 h0), Nat.add_assoc, add_zero, add_zero]; ring
      · rw [if_neg h0, if_neg (fun h => h0 (hjlt.1 h)), Nat.add_assoc, map_add, map_one]; ring
    by_cases hlo : j < 2 ^ ℓ
    · exact key 0 (by norm_num) j hlo (by ring)
    · exact key 1 (by norm_num) (j - 2 ^ ℓ) (by rw [hp] at hj; (clear * - hj hlo; omega)) (by (clear * - hlo; omega))

/-- **The forward run is `Enc`**: on a message `c` of `2^m` coefficients zero-padded to `2^n`
(`m ≤ n ≤ N`), the `n` forward levels give `encN pt c j` at every position `j < 2^n`. -/
theorem fwdRun_enc {pt : ℕ → L} {N : ℕ} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
    (c : Fin (2 ^ m) → M)
    (A : ℕ → M) (hA : ∀ x, A x = if h : x < 2 ^ m then c ⟨x, h⟩ else 0) {j : ℕ} (hj : j < 2 ^ n) :
    fwdRun pt N n A j = encN pt c j := by
  have hnN : 2 ^ n ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hn
  have hN : (0 + 1) * 2 ^ n ≤ 2 ^ N := by (clear * - hnN; omega)
  have h := fwdRun_block hadd hpt n A 0 j hj hN
  simp only [Nat.zero_mul, Nat.zero_add] at h
  have hm : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
  rw [h, encN, ← sum_range_add_sum_Ico _ hm, sum_eq_zero (s := Ico _ _) (fun x hx => by
      rw [hA x, dif_neg (by have := (mem_Ico.1 hx).1; (clear * - this; omega)), zero_mul]), add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun x => A x * algebraMap L M ((novelX pt x).eval (pt j)))]
  exact sum_congr rfl fun x _ => by rw [hA x, dif_pos x.2]

end Fwd

end Lvm.Nb
end
-- ===== end of `LvmXEnc` =====

/-!
# Decoding `C_rec`: the pure specification and its correctness

`C_rec` (BLUEPRINT §3.1, §11 A11) commits `2^19` words of `K = BF64` as 64 lane blocks ("rows")
of `k = 2^13` novel-basis coefficients; row `l` is words `l·2^13 + v`, `v < 2^13`. Its codeword
has `n₀ = 2^15` positions (rate `1/4`): position `q` is the point `x_q = K.ofBits q` (`ptK q`), and
the leaf at `q` holds 64 words, **leaf word `t` = row `63 − t`** (`rowW`). The extractor reads a
word `wd` (`wd q t` = leaf word `t` at position `q`; a missing leaf reads as zeros, as in WP-5's
`wordOf`) and decodes it with the fold challenges `α ∈ E^6` and the final `f₁` (`2^13` `E`
coefficients) of the proof:

* `foldAt α wd q = Σ_{l<64} eq(α, l)·w[l, q]`, `eq(α, l) = Π_i (l_i ? α_i : 1 − α_i)` (bit 0
  first: the first fold challenge is on the lowest lane bit, WP-0);
* `enc0 f₁ q = Σ_{v<2^13} f₁(v)·X_v(x_q)` (`Enc₀`, leanVM's novel-basis encoder);
* `agreeL`: the positions `q < 2^15`, increasing, with `foldAt α wd q = enc0 f₁ q`;
  `selJ`: its first `2^13`;
* `decWord i`: row `l = i / 2^13`, interpolated on `selJ` at the points `x_s`, `s < 2^13`
  (`interpF`), then converted to novel-basis coefficients by the inverse additive NTT
  (`coeffsAt`); `decWord i` is coefficient `i % 2^13`;
* **`decodeRec wd α f₁`**: `none` if fewer than `2^13` positions agree, else the `2^19` words
  `decWord 0, …, decWord (2^19 − 1)`.

## Correctness (`decodeRec_correct`, what WP-14 consumes)

Let `msg` be a message (`2^19` words) with codeword `cwRec msg` (row `l` = `Enc(row l of msg)`).
If

* (`hclose`) at least `2^13` positions agree with `cwRec msg` on all 64 rows (WP-6: in the UD regime
  the close codeword has `udThr 13 2 = 20480 ≥ 2^13` such positions, `decodeRec_correct_ud`),
* (`hf`) `f₁` is the fold of `msg` by `α`: `f₁(v) = Σ_l eq(α, l)·msg(l·2^13 + v)`,
* (`hluck`) the luck event fails: every position where the fold of `wd` agrees with `Enc₀(f₁)`
  agrees with `cwRec msg` on all rows (WP-6's `Ud.card_foldAllLuck_le` prices its complement),

then `decodeRec wd α f₁ = some [msg 0, …, msg (2^19 − 1)]`. Proof: the agreement set contains the
close positions (`Enc₀` is linear, so `fold(cwRec msg) = Enc₀(f₁)`), so it has `≥ 2^13` members;
it is contained in them (`hluck`); interpolation on `2^13` agreeing points and the inverse NTT
return the message (`Lvm.Nb.decode_row`).

## Equality with leanVM's encoder

`lvNovelAt` is leanVM's `novelAt` (`Protocol/Whir/NovelBasis.lean`, with `Subspace.lean`'s
`vanishingAt`, `normVanishingAt`, `basisVec`), transcribed; **`nbAt_eq_lvNovelAt`**: `X_v(x_q)`
here is `novelAt v (K.ofBits q)` there, so `enc0` and `cwRec` are leanVM's `enc`/`encK` at `κ = 13`,
`R = 2` (up to the reindexing `bitsToNat` of cube points). WP-7's `LvmNovelBasis` ports the same
definitions; the identification of the two copies is a later obligation (definitional when they
match leanVM's text).
-/

namespace Lvm.X

open Polynomial Finset Lvm.Nb CompPoly.Extension BF64

/-! ## The domain -/

/-- **The domain point** of index `j`: the `K` word whose bit `c` is the coefficient of `x^c`
(leanVM's `K.ofBits`). -/
def ptK (j : ℕ) : BF64 := BF64.ofBitVec (BitVec.ofNat 64 j)

theorem ptK_xor (a b : ℕ) : ptK (a ^^^ b) = ptK a + ptK b := by
  simp only [ptK, BitVec.ofNat_xor]; rfl

theorem ptK_zero : ptK 0 = 0 := rfl

theorem ptK_injOn64 : Set.InjOn ptK (Set.Iio (2 ^ 64)) := by
  intro a ha b hb h
  have h' := congrArg (fun x : BF64 => (BF64.toBitVec x).toNat) h
  simp only [ptK, BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt (Set.mem_Iio.1 ha), Nat.mod_eq_of_lt (Set.mem_Iio.1 hb)] at h'

/-- `ptK` is injective below `2^N` for `N ≤ 64`. -/
theorem ptK_injOn {N : ℕ} (hN : N ≤ 64) : Set.InjOn ptK (Set.Iio (2 ^ N)) := fun a ha b hb h =>
  ptK_injOn64 (Set.mem_Iio.2 ((Set.mem_Iio.1 ha).trans_le (Nat.pow_le_pow_right (by norm_num) hN)))
    (Set.mem_Iio.2 ((Set.mem_Iio.1 hb).trans_le (Nat.pow_le_pow_right (by norm_num) hN))) h

end Lvm.X

end ScopeLvmXDec

section ScopeLvm6XFold
-- lvm6 X2 (part 2): the descent's re-indexing question (X1 §5, FORMAT6 v2.5.1 §5). New.

/-!
# A fold round keeps the positions and raises the degree bound by one

FORMAT6 §5: a fold round pairs **lanes** `2m` (`F`) and `2m + 1` (`G`) of a row into `G + (α + β·x)·F`, `x = K(p)`
the position's point; positions are not paired. So the folded lanes of rounds 2–6 (level 0) and of every round at
levels 1–4 are functions on the **same** positions `pt [0, 2^ht)` as the committed lanes, and no re-indexing is
needed. What changes is the degree: **`fold_encN`**: the fold of two `encN pt` codewords with `k` coefficients is
an `encN pt` codeword with `k + 1` coefficients (BLUEPRINT §3's `k' = 2^κ + j` in round `j`). This is the form
FD1's `OneErr ℓ k' S y c` takes (`y j = encN ptK c j`). The challenges and lanes may live in an extension `M`
(`E`), the points in `L` (`K`). Between levels the domain changes (`pt [0, 2^ht_{i+1})`), and the next level's lanes
are codewords of its own message, read on its own positions.

* **`novel_expand`**: a polynomial over `M` of degree `< m ≤ 2^N` is a combination of the first `m` novel
  polynomials (they are triangular: `natDegree (novelX pt x) = x`, nonzero leading coefficient).
* **`encN_eq_eval`**: `encN pt c j` evaluates `Σ c_x X_x` at `pt j`.
-/

set_option autoImplicit false

namespace Lvm.Nb

open Polynomial Finset

variable {L M : Type*} [Field L] [Field M] [Algebra L M] {pt : ℕ → L} {N : ℕ}

/-- The novel polynomial `X_x` over `M`. -/
noncomputable def novM (pt : ℕ → L) (x : ℕ) : M[X] := (novelX pt x).map (algebraMap L M)

/-- **Triangular expansion** in the novel basis. -/
theorem novel_expand (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ m : ℕ, m ≤ 2 ^ N → ∀ P : M[X], P.degree < (m : WithBot ℕ) → ∃ c : Fin m → M, P = ∑ x : Fin m, C (c x) * novM pt x
  | 0, _, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext j
    rw [degree_lt_iff_coeff_zero] at hP
    simpa using hP j (by simp)
  | m + 1, hm, P, hP => by
    obtain ⟨hd, hl⟩ := novelX_map (M := M) hpt (x := m) (by omega)
    set Q : M[X] := novM pt m with hQ
    have hQd : Q.natDegree = m := hd
    have hQl : Q.leadingCoeff ≠ 0 := hl
    set d := P.coeff m / Q.leadingCoeff
    have hP' : (P - C d * Q).degree < (m : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero] at hP ⊢
      intro j hj
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.eq_or_lt_of_le (show m ≤ j by exact_mod_cast hj) with hjm | hlt
      · subst hjm
        have : Q.coeff m = Q.leadingCoeff := by rw [leadingCoeff, hQd]
        rw [this, div_mul_cancel₀ _ hQl, sub_self]
      · rw [hP j (by exact_mod_cast hlt), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := novel_expand hpt m (by omega) _ hP'
    refine ⟨Fin.lastCases d c', ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.coe_castSucc, Fin.val_last]
    rw [← hc', ← hQ]
    ring

/-- `encN` evaluates the message polynomial. -/
theorem encN_eq_eval {k : ℕ} (c : Fin k → M) (j : ℕ) :
    encN pt c j = (∑ x : Fin k, C (c x) * novM pt x).eval (algebraMap L M (pt j)) := by
  rw [encN, eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_mul, eval_C, novM, eval_map, eval₂_at_apply]

end Lvm.Nb

end ScopeLvm6XFold
