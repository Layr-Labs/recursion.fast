import LvmMPXNtt4
import LvmLog
import LvmMPXNtt

section BroadPackedBundle0111
section ScopeLvm6FDSpec
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the pure specification of the quasi-linear one-error Reed–Solomon
-- decoder. New; built on season 1's novel basis and additive NTTs (`LvmXDec`: `bflyRun`, `fwdRun`,
-- `encN`, `ptK`).


/-!
# `FD1`: one-error Reed–Solomon decoding in quasi-linear time (the pure form)

The code is the Reed–Solomon code of messages `c : Fin k → K` in the novel basis on the domain
`V = ptK [0, 2^ℓ)` (`encN ptK c j = Σ_x c_x X_x(ptK j)`, season 1's `Enc`). The decoder is given
a list `S` of `k + 2` positions of `V` and values `y` that agree with `Enc(c)` on `S` except at
most at one position (`OneErr`), and returns `c` (`fd1_correct`, in `Lvm6FDCorrect`).

## Algorithm (BLUEPRINT §3, review RV1 §2)

With `n = 2^ℓ` and `Λ = Π_{j < n, j ∉ S} (X − ptK j)`:

1. **Product tree** (`lam`): leaf `j < n` is `X − ptK j`, or `1` when `j ∈ S` (a dummy leaf);
   a node of height `h` is kept as its values on `ptK [0, 2^(h+1))`, twice its degree bound.
   A level extends both children to `ptK [0, 2^(h+2))` (`ext`: inverse NTT, zero padding, forward
   NTT) and multiplies pointwise (`treeLevel`). The root (`lam N S ℓ`) holds `Λ` on
   `ptK [0, 2n)`, that is on `V` and on the next coset.
2. **Syndromes** `s₀ = Σ_{j ∈ S} y_j Λ(ptK j)`, `s₁ = Σ_{j ∈ S} y_j Λ(ptK j) ptK j` (the dual of a
   generalised RS code on `S` has multipliers `Λ(a)/c_V`). If `s₀ ≠ 0` the error sits at the
   position whose word is `s₁/s₀`; correcting it adds `s₀` to `y Λ` there (`gIn`).
3. **The `f·Λ` step**: `g = f·Λ` has degree `< n` and the values `gIn` on `V`: inverse NTT, zero
   padding, forward NTT gives `g` on `ptK [0, 2n)` (`gEval`); dividing by `Λ` on the coset gives `f`
   there (`fCos`); an inverse NTT of size `2n` whose low half is zero leaves `f`'s coefficients in
   its high half (`fd1`).

Every function below mirrors the extractor program of `Lvm6FDIR` step for step (sums in list
order, the correction guarded by `idx < n`), so that the program's semantics is this function.
-/

namespace Lvm6.FD

open Lvm.Nb Lvm.X Finset

/-- **Leaves** at height 0: node `j` (`X − ptK j`, or `1` for `j ∈ S`) as its values at
`ptK 0 = 0`, `ptK 1 = 1`, in cells `2j`, `2j + 1`. -/
def leafRow (S : List ℕ) (i : ℕ) : BF64 :=
  if i / 2 ∈ S then 1 else ptK (i / 2) + ptK (i % 2)

/-- **Extension** of a row of values on `ptK [0, 2^(h+1))` to `ptK [0, 2^(h+2))`: inverse NTT,
zero padding, forward NTT. -/
def ext (N h : ℕ) (A : ℕ → BF64) : ℕ → BF64 :=
  fwdRun ptK N (h + 2) fun i => if i < 2 ^ (h + 1) then bflyRun ptK N 0 (h + 1) A i else 0

/-- **One tree level** `h → h + 1`: parent `p` (cells `p·2^(h+2) + x`) is the pointwise product
of its two extended children. -/
def treeLevel (N h : ℕ) (T : ℕ → BF64) (i : ℕ) : BF64 :=
  ext N h (fun j => T (i / 2 ^ (h + 2) * 2 ^ (h + 2) + j)) (i % 2 ^ (h + 2)) *
    ext N h (fun j => T (i / 2 ^ (h + 2) * 2 ^ (h + 2) + 2 ^ (h + 1) + j)) (i % 2 ^ (h + 2))

/-- **The product tree** after `h` levels; `lam N S ℓ` holds `Λ` on `ptK [0, 2^(ℓ+1))`. -/
def lam (N : ℕ) (S : List ℕ) : ℕ → ℕ → BF64
  | 0 => leafRow S
  | h + 1 => treeLevel N h (lam N S h)

/-- The syndrome `s₀ = Σ_{j ∈ S} y_j Λ(ptK j)` (list order). -/
def syn0 (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : BF64 :=
  (S.map fun j => y j * lam N S ℓ j).sum

/-- The syndrome `s₁ = Σ_{j ∈ S} y_j Λ(ptK j) ptK j` (list order). -/
def syn1 (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : BF64 :=
  (S.map fun j => y j * lam N S ℓ j * ptK j).sum

/-- The located position: the word `s₁ / s₀` read as a natural number. -/
def errIdx (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : ℕ :=
  (syn1 N ℓ S y * (syn0 N ℓ S y)⁻¹).toBitVec.toNat

/-- Whether the correction applies at position `j`: `s₀ ≠ 0` and `j = s₁/s₀ < n`. -/
def corrAt (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (j : ℕ) : Prop :=
  syn0 N ℓ S y ≠ 0 ∧ errIdx N ℓ S y < 2 ^ ℓ ∧ errIdx N ℓ S y = j

instance (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (j : ℕ) : Decidable (corrAt N ℓ S y j) := by
  unfold corrAt; infer_instance

/-- **The values of `f·Λ` on `V`** after the correction: `y_j Λ(ptK j)` on `S`, `0` elsewhere,
plus `s₀` at the located position. -/
def gIn (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (j : ℕ) : BF64 :=
  (if j ∈ S then y j * lam N S ℓ j else 0) + if corrAt N ℓ S y j then syn0 N ℓ S y else 0

/-- `f·Λ` on `ptK [0, 2^(ℓ+1))`: inverse NTT of `gIn`, zero padding, forward NTT. -/
def gEval (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : ℕ → BF64 :=
  fwdRun ptK N (ℓ + 1) fun i => if i < 2 ^ ℓ then bflyRun ptK N 0 ℓ (gIn N ℓ S y) i else 0

/-- `f` on the coset `ptK [2^ℓ, 2^(ℓ+1))` (`(f·Λ)/Λ`), and `0` on `V`. -/
def fCos (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (i : ℕ) : BF64 :=
  if i < 2 ^ ℓ then 0 else gEval N ℓ S y i * (lam N S ℓ i)⁻¹

/-- **`FD1`**: coefficient `x < 2^ℓ` of the decoded message, from the high half of the size-`2^(ℓ+1)`
inverse NTT of `fCos`. -/
def fd1 (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (x : ℕ) : BF64 :=
  bflyRun ptK N 0 (ℓ + 1) (fCos N ℓ S y) (2 ^ ℓ + x)

/-- **At most one error**: `S` lists `k + 2` distinct positions of `V = ptK [0, 2^ℓ)`, and `y`
agrees with `Enc(c)` on `S` except possibly at one position `e`. -/
def OneErr (ℓ k : ℕ) (S : List ℕ) (y : ℕ → BF64) (c : Fin k → BF64) : Prop :=
  S.Nodup ∧ S.length = k + 2 ∧ (∀ j ∈ S, j < 2 ^ ℓ) ∧
    ∃ e, ∀ j ∈ S, j ≠ e → y j = encN ptK c j

/-- Non-vacuity of `OneErr`: a word with one wrong value (`y 0 = 1`, `Enc(c) = 0`). -/
theorem oneErr_example : OneErr 1 0 [0, 1] (fun j => if j = 0 then 1 else 0) Fin.elim0 := by
  refine ⟨by decide, rfl, by decide, 0, fun j hj hj0 => ?_⟩
  simp [encN, hj0]

end Lvm6.FD

end ScopeLvm6FDSpec

section ScopeSubfield32FDSpec
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the pure specification of the quasi-linear one-error Reed–Solomon
-- decoder. New; built on season 1's novel basis and additive NTTs (`LvmXDec`: `bflyRun`, `fwdRun`,
-- `encN`, `point`).



/-!
# `FD1`: one-error Reed–Solomon decoding in quasi-linear time (the pure form)

The code is the Reed–Solomon code of messages `c : Fin k → K` in the novel basis on the domain
`V = point [0, 2^ℓ)` (`encN point c j = Σ_x c_x X_x(point j)`, season 1's `Enc`). The decoder is given
a list `S` of `k + 2` positions of `V` and values `y` that agree with `Enc(c)` on `S` except at
most at one position (`OneErr`), and returns `c` (`fd1_correct`, in `Lvm6FDCorrect`).

## Algorithm (BLUEPRINT §3, review RV1 §2)

With `n = 2^ℓ` and `Λ = Π_{j < n, j ∉ S} (X − point j)`:

1. **Product tree** (`lam`): leaf `j < n` is `X − point j`, or `1` when `j ∈ S` (a dummy leaf);
   a node of height `h` is kept as its values on `point [0, 2^(h+1))`, twice its degree bound.
   A level extends both children to `point [0, 2^(h+2))` (`ext`: inverse NTT, zero padding, forward
   NTT) and multiplies pointwise (`treeLevel`). The root (`lam N S ℓ`) holds `Λ` on
   `point [0, 2n)`, that is on `V` and on the next coset.
2. **Syndromes** `s₀ = Σ_{j ∈ S} y_j Λ(point j)`, `s₁ = Σ_{j ∈ S} y_j Λ(point j) point j` (the dual of a
   generalised RS code on `S` has multipliers `Λ(a)/c_V`). If `s₀ ≠ 0` the error sits at the
   position whose word is `s₁/s₀`; correcting it adds `s₀` to `y Λ` there (`gIn`).
3. **The `f·Λ` step**: `g = f·Λ` has degree `< n` and the values `gIn` on `V`: inverse NTT, zero
   padding, forward NTT gives `g` on `point [0, 2n)` (`gEval`); dividing by `Λ` on the coset gives `f`
   there (`fCos`); an inverse NTT of size `2n` whose low half is zero leaves `f`'s coefficients in
   its high half (`fd1`).

Every function below mirrors the extractor program of `Lvm6FDIR` step for step (sums in list
order, the correction guarded by `idx < n`), so that the program's semantics is this function.
-/

namespace Lvm6.Subfield32.FD

open Lvm.Nb Lvm.X Finset

/-- **Leaves** at height 0: node `j` (`X − point j`, or `1` for `j ∈ S`) as its values at
`point 0 = 0`, `point 1 = 1`, in cells `2j`, `2j + 1`. -/
def leafRow (S : List ℕ) (i : ℕ) : BF64 :=
  if i / 2 ∈ S then 1 else point (i / 2) + point (i % 2)

/-- **Extension** of a row of values on `point [0, 2^(h+1))` to `point [0, 2^(h+2))`: inverse NTT,
zero padding, forward NTT. -/
def ext (N h : ℕ) (A : ℕ → BF64) : ℕ → BF64 :=
  fwdRun point N (h + 2) fun i => if i < 2 ^ (h + 1) then bflyRun point N 0 (h + 1) A i else 0

/-- **One tree level** `h → h + 1`: parent `p` (cells `p·2^(h+2) + x`) is the pointwise product
of its two extended children. -/
def treeLevel (N h : ℕ) (T : ℕ → BF64) (i : ℕ) : BF64 :=
  ext N h (fun j => T (i / 2 ^ (h + 2) * 2 ^ (h + 2) + j)) (i % 2 ^ (h + 2)) *
    ext N h (fun j => T (i / 2 ^ (h + 2) * 2 ^ (h + 2) + 2 ^ (h + 1) + j)) (i % 2 ^ (h + 2))

/-- **The product tree** after `h` levels; `lam N S ℓ` holds `Λ` on `point [0, 2^(ℓ+1))`. -/
def lam (N : ℕ) (S : List ℕ) : ℕ → ℕ → BF64
  | 0 => leafRow S
  | h + 1 => treeLevel N h (lam N S h)

/-- The syndrome `s₀ = Σ_{j ∈ S} y_j Λ(point j)` (list order). -/
def syn0 (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : BF64 :=
  (S.map fun j => y j * lam N S ℓ j).sum

/-- The syndrome `s₁ = Σ_{j ∈ S} y_j Λ(point j) point j` (list order). -/
def syn1 (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : BF64 :=
  (S.map fun j => y j * lam N S ℓ j * point j).sum

/-- The located position: the word `s₁ / s₀` read as a natural number. -/
def errIdx (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : ℕ :=
  decode (syn1 N ℓ S y * (syn0 N ℓ S y)⁻¹).toBitVec.toNat

/-- Whether the correction applies at position `j`: `s₀ ≠ 0` and `j = s₁/s₀ < n`. -/
def corrAt (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (j : ℕ) : Prop :=
  syn0 N ℓ S y ≠ 0 ∧ errIdx N ℓ S y < 2 ^ ℓ ∧ errIdx N ℓ S y = j

instance (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (j : ℕ) : Decidable (corrAt N ℓ S y j) := by
  unfold corrAt; infer_instance

/-- **The values of `f·Λ` on `V`** after the correction: `y_j Λ(point j)` on `S`, `0` elsewhere,
plus `s₀` at the located position. -/
def gIn (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (j : ℕ) : BF64 :=
  (if j ∈ S then y j * lam N S ℓ j else 0) + if corrAt N ℓ S y j then syn0 N ℓ S y else 0

/-- `f·Λ` on `point [0, 2^(ℓ+1))`: inverse NTT of `gIn`, zero padding, forward NTT. -/
def gEval (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) : ℕ → BF64 :=
  fwdRun point N (ℓ + 1) fun i => if i < 2 ^ ℓ then bflyRun point N 0 ℓ (gIn N ℓ S y) i else 0

/-- `f` on the coset `point [2^ℓ, 2^(ℓ+1))` (`(f·Λ)/Λ`), and `0` on `V`. -/
def fCos (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (i : ℕ) : BF64 :=
  if i < 2 ^ ℓ then 0 else gEval N ℓ S y i * (lam N S ℓ i)⁻¹

/-- **`FD1`**: coefficient `x < 2^ℓ` of the decoded message, from the high half of the size-`2^(ℓ+1)`
inverse NTT of `fCos`. -/
def fd1 (N ℓ : ℕ) (S : List ℕ) (y : ℕ → BF64) (x : ℕ) : BF64 :=
  bflyRun point N 0 (ℓ + 1) (fCos N ℓ S y) (2 ^ ℓ + x)

/-- **At most one error**: `S` lists `k + 2` distinct positions of `V = point [0, 2^ℓ)`, and `y`
agrees with `Enc(c)` on `S` except possibly at one position `e`. -/
def OneErr (ℓ k : ℕ) (S : List ℕ) (y : ℕ → BF64) (c : Fin k → BF64) : Prop :=
  S.Nodup ∧ S.length = k + 2 ∧ (∀ j ∈ S, j < 2 ^ ℓ) ∧
    ∃ e, ∀ j ∈ S, j ≠ e → y j = encN point c j

/-- Non-vacuity of `OneErr`: a word with one wrong value (`y 0 = 1`, `Enc(c) = 0`). -/
theorem oneErr_example : OneErr 1 0 [0, 1] (fun j => if j = 0 then 1 else 0) Fin.elim0 := by
  refine ⟨by decide, rfl, by decide, 0, fun j hj hj0 => ?_⟩
  simp [encN, hj0]

end Lvm6.Subfield32.FD

end ScopeSubfield32FDSpec

section ScopeLvm6FDTree
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the product tree computes `Λ`. New; on season 1's `coeffsAt_spec`,
-- `coeffs_spec`, `bflyRun_eq`, `fwdRun_enc`, `encPoly_mem` (`LvmXDec`).


/-!
# The product tree of `FD1`

* `coeffsAt_congr`, `coeffsAt_zero`: the inverse NTT of a block reads only the block.
* **`extend_eval`**: inverse NTT, zero padding and forward NTT extend the values of a polynomial
  of degree `< 2^ℓ` on `ptK [0, 2^ℓ)` to its values on `ptK [0, 2^(ℓ+1))`.
* `nodePoly S h p`: the product of the leaves of node `p` at height `h`; **`lam_eval`**: the tree
  level `h` holds `nodePoly S h p` on `ptK [0, 2^(h+1))` in block `p`; `lamPoly S ℓ = Λ`.
-/

namespace Lvm6.FD

open Lvm.Nb Lvm.X Finset Polynomial

/-! ## The inverse NTT reads only its block -/

theorem coeffsAt_congr (N : ℕ) : ∀ (ℓ s : ℕ) (y y' : ℕ → BF64), (∀ j < 2 ^ ℓ, y j = y' j) →
    ∀ x < 2 ^ ℓ, coeffsAt ptK N ℓ s y x = coeffsAt ptK N ℓ s y' x
  | 0, _, _, _, h, x, hx => h x hx
  | ℓ + 1, s, y, y', h, x, hx => by
    have hp : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    have hu := coeffsAt_congr N ℓ s y y' (fun j hj => h j (by omega))
    have hw := coeffsAt_congr N ℓ (s + 2 ^ ℓ) (fun j => y (2 ^ ℓ + j)) (fun j => y' (2 ^ ℓ + j))
      (fun j hj => h _ (by omega))
    simp only [coeffsAt]
    split_ifs with hlt
    · rw [hu x hlt, hw x hlt]
    · rw [hu (x - 2 ^ ℓ) (by omega), hw (x - 2 ^ ℓ) (by omega)]

theorem coeffsAt_zero (N : ℕ) : ∀ (ℓ s : ℕ) (y : ℕ → BF64), (∀ j < 2 ^ ℓ, y j = 0) →
    ∀ x < 2 ^ ℓ, coeffsAt ptK N ℓ s y x = 0
  | 0, _, _, h, x, hx => h x hx
  | ℓ + 1, s, y, h, x, hx => by
    have hp : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    have hu := coeffsAt_zero N ℓ s y (fun j hj => h j (by omega))
    have hw := coeffsAt_zero N ℓ (s + 2 ^ ℓ) (fun j => y (2 ^ ℓ + j)) (fun j hj => h _ (by omega))
    simp only [coeffsAt]
    split_ifs with hlt
    · rw [hu x hlt, hw x hlt]; ring
    · rw [hu (x - 2 ^ ℓ) (by omega), hw (x - 2 ^ ℓ) (by omega)]; ring

/-! ## Extension of values -/

theorem algebraMap_self_K (a : BF64) : algebraMap BF64 BF64 a = a := rfl

/-- The novel-basis polynomial of `c` evaluates to `encN`. -/
theorem encPoly_eval_K {k : ℕ} (c : Fin k → BF64) (i : ℕ) : (encPoly ptK c).eval (ptK i) = encN ptK c i :=
  encPoly_eval ptK (i + 1) k c ⟨i, by omega⟩

/-- `ptK` is injective on `range (2^ℓ)` for `ℓ ≤ 64`. -/
theorem ptK_injOn_range {ℓ : ℕ} (h : ℓ ≤ 64) : Set.InjOn ptK (range (2 ^ ℓ) : Set ℕ) :=
  fun _ ha _ hb e => ptK_injOn h (Set.mem_Iio.2 (mem_range.1 ha)) (Set.mem_Iio.2 (mem_range.1 hb)) e

/-- **Extension**: if `A` holds the values of `Q` (degree `< 2^ℓ`) on `ptK [0, 2^ℓ)`, the inverse
NTT, zero padding and the forward NTT of size `2^(ℓ+1)` give `Q` on `ptK [0, 2^(ℓ+1))`. -/
theorem extend_eval {N ℓ : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (Q : BF64[X])
    (hQ : Q.degree < (2 ^ ℓ : ℕ)) (A : ℕ → BF64) (hA : ∀ x < 2 ^ ℓ, A x = Q.eval (ptK x)) :
    ∀ i < 2 ^ (ℓ + 1), fwdRun ptK N (ℓ + 1)
      (fun i => if i < 2 ^ ℓ then bflyRun ptK N 0 ℓ A i else 0) i = Q.eval (ptK i) := by
  intro i hi
  have hpt := ptK_injOn hN64
  set c : Fin (2 ^ ℓ) → BF64 := coeffsOfValues ptK N ℓ A with hc
  rw [fwdRun_enc ptK_xor hpt (m := ℓ) (n := ℓ + 1) (by omega) hN c _ (fun x => by
      by_cases hx : x < 2 ^ ℓ
      · rw [if_pos hx, dif_pos hx, bflyRun_eq ptK N 0 ℓ A hx]; rfl
      · rw [if_neg hx, dif_neg hx]) hi, ← encPoly_eval_K]
  congr 1
  have hk : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := range (2 ^ ℓ)) (v := ptK)
    (ptK_injOn_range (by omega)) ?_ ?_ fun j hj => ?_
  · rw [card_range]; exact mem_degreeLT.1 (encPoly_mem hpt hk c)
  · rwa [card_range]
  · rw [encPoly_eval_K, coeffs_spec ptK_xor hpt (by omega) A (mem_range.1 hj), hA j (mem_range.1 hj)]

/-! ## The tree's polynomials -/

/-- The product of the leaves of node `p` at height `h`: `X − ptK j` for the positions
`j ∈ [p·2^h, (p+1)·2^h)` outside `S`. -/
noncomputable def nodePoly (S : List ℕ) (h p : ℕ) : BF64[X] :=
  ∏ j ∈ range (2 ^ h), if p * 2 ^ h + j ∈ S then 1 else X - C (ptK (p * 2 ^ h + j))

/-- **`Λ = Π_{j < 2^ℓ, j ∉ S} (X − ptK j)`.** -/
noncomputable def lamPoly (S : List ℕ) (ℓ : ℕ) : BF64[X] :=
  ∏ j ∈ range (2 ^ ℓ), if j ∈ S then 1 else X - C (ptK j)

theorem lamPoly_eq (S : List ℕ) (ℓ : ℕ) : lamPoly S ℓ = nodePoly S ℓ 0 := by
  simp [lamPoly, nodePoly]

theorem nodePoly_succ (S : List ℕ) (h p : ℕ) :
    nodePoly S (h + 1) p = nodePoly S h (2 * p) * nodePoly S h (2 * p + 1) := by
  rw [nodePoly, pow_succ, mul_two, prod_range_add, nodePoly, nodePoly]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [show p * (2 ^ h + 2 ^ h) + j = 2 * p * 2 ^ h + j by ring]
  · refine prod_congr rfl fun j _ => ?_
    rw [show p * (2 ^ h + 2 ^ h) + (2 ^ h + j) = (2 * p + 1) * 2 ^ h + j by ring]

theorem natDegree_nodePoly_le (S : List ℕ) (h p : ℕ) : (nodePoly S h p).natDegree ≤ 2 ^ h := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ range (2 ^ h), (if p * 2 ^ h + j ∈ S then (1 : BF64[X]) else X - C (ptK (p * 2 ^ h + j))).natDegree
      ≤ ∑ _j ∈ range (2 ^ h), 1 := sum_le_sum fun j _ => by
        split_ifs
        · simp
        · rw [natDegree_X_sub_C]
    _ = 2 ^ h := by simp

theorem degree_nodePoly_lt (S : List ℕ) (h p : ℕ) : (nodePoly S h p).degree < (2 ^ (h + 1) : ℕ) :=
  degree_le_natDegree.trans_lt (by
    have := natDegree_nodePoly_le S h p
    have h2 : 2 ^ h < 2 ^ (h + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast this.trans_lt h2)

/-- **The tree**: after `h` levels, block `p` holds `nodePoly S h p` on `ptK [0, 2^(h+1))`. -/
theorem lam_eval {N : ℕ} (hN64 : N ≤ 64) (S : List ℕ) : ∀ h, h + 1 ≤ N → ∀ p x, x < 2 ^ (h + 1) →
    lam N S h (p * 2 ^ (h + 1) + x) = (nodePoly S h p).eval (ptK x)
  | 0, _, p, x, hx => by
    have hx2 : x < 2 := by simpa using hx
    have e1 : (p * 2 ^ (0 + 1) + x) / 2 = p := by omega
    have e2 : (p * 2 ^ (0 + 1) + x) % 2 = x := by omega
    simp only [lam, leafRow, e1, e2, nodePoly, pow_zero, range_one, prod_singleton, mul_one,
      add_zero]
    split_ifs
    · simp
    · simp only [eval_sub, eval_X, eval_C]
      rw [add_comm, CharTwo.sub_eq_add]
  | h + 1, hh, p, x, hx => by
    have ih := lam_eval hN64 S h (by omega)
    have hp2 : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [pow_succ]; ring
    have e1 : (p * 2 ^ (h + 1 + 1) + x) / 2 ^ (h + 2) = p := by
      rw [show h + 1 + 1 = h + 2 from rfl, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (p * 2 ^ (h + 1 + 1) + x) % 2 ^ (h + 2) = x := by
      rw [show h + 1 + 1 = h + 2 from rfl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    simp only [lam, treeLevel, e1, e2]
    rw [nodePoly_succ, eval_mul]
    congr 1
    · refine extend_eval (ℓ := h + 1) (by omega) hN64 _ (degree_nodePoly_lt S h (2 * p)) _ (fun j hj => ?_) x hx
      rw [← ih (2 * p) j hj]
      congr 1
      rw [pow_succ]; ring
    · refine extend_eval (ℓ := h + 1) (by omega) hN64 _ (degree_nodePoly_lt S h (2 * p + 1)) _
        (fun j hj => ?_) x hx
      rw [← ih (2 * p + 1) j hj]
      congr 1
      rw [pow_succ]; ring

/-- **The root holds `Λ`** on `ptK [0, 2^(ℓ+1))`. -/
theorem lam_root {N ℓ : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (S : List ℕ) {i : ℕ}
    (hi : i < 2 ^ (ℓ + 1)) : lam N S ℓ i = (lamPoly S ℓ).eval (ptK i) := by
  have := lam_eval hN64 S ℓ hN 0 i hi
  rwa [Nat.zero_mul, Nat.zero_add, ← lamPoly_eq] at this

end Lvm6.FD

end ScopeLvm6FDTree

section ScopeSubfield32FDTree
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the product tree computes `Λ`. New; on season 1's `coeffsAt_spec`,
-- `coeffs_spec`, `bflyRun_eq`, `fwdRun_enc`, `encPoly_mem` (`LvmXDec`).


/-!
# The product tree of `FD1`

* `coeffsAt_congr`, `coeffsAt_zero`: the inverse NTT of a block reads only the block.
* **`extend_eval`**: inverse NTT, zero padding and forward NTT extend the values of a polynomial
  of degree `< 2^ℓ` on `point [0, 2^ℓ)` to its values on `point [0, 2^(ℓ+1))`.
* `nodePoly S h p`: the product of the leaves of node `p` at height `h`; **`lam_eval`**: the tree
  level `h` holds `nodePoly S h p` on `point [0, 2^(h+1))` in block `p`; `lamPoly S ℓ = Λ`.
-/

namespace Lvm6.Subfield32.FD

open Lvm.Nb Lvm.X Finset Polynomial

/-! ## The inverse NTT reads only its block -/

theorem coeffsAt_congr (N : ℕ) : ∀ (ℓ s : ℕ) (y y' : ℕ → BF64), (∀ j < 2 ^ ℓ, y j = y' j) →
    ∀ x < 2 ^ ℓ, coeffsAt point N ℓ s y x = coeffsAt point N ℓ s y' x
  | 0, _, _, _, h, x, hx => h x hx
  | ℓ + 1, s, y, y', h, x, hx => by
    have hp : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    have hu := coeffsAt_congr N ℓ s y y' (fun j hj => h j (by omega))
    have hw := coeffsAt_congr N ℓ (s + 2 ^ ℓ) (fun j => y (2 ^ ℓ + j)) (fun j => y' (2 ^ ℓ + j))
      (fun j hj => h _ (by omega))
    simp only [coeffsAt]
    split_ifs with hlt
    · rw [hu x hlt, hw x hlt]
    · rw [hu (x - 2 ^ ℓ) (by omega), hw (x - 2 ^ ℓ) (by omega)]

theorem coeffsAt_zero (N : ℕ) : ∀ (ℓ s : ℕ) (y : ℕ → BF64), (∀ j < 2 ^ ℓ, y j = 0) →
    ∀ x < 2 ^ ℓ, coeffsAt point N ℓ s y x = 0
  | 0, _, _, h, x, hx => h x hx
  | ℓ + 1, s, y, h, x, hx => by
    have hp : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    have hu := coeffsAt_zero N ℓ s y (fun j hj => h j (by omega))
    have hw := coeffsAt_zero N ℓ (s + 2 ^ ℓ) (fun j => y (2 ^ ℓ + j)) (fun j hj => h _ (by omega))
    simp only [coeffsAt]
    split_ifs with hlt
    · rw [hu x hlt, hw x hlt]; ring
    · rw [hu (x - 2 ^ ℓ) (by omega), hw (x - 2 ^ ℓ) (by omega)]; ring

/-! ## Extension of values -/

theorem algebraMap_self_K (a : BF64) : algebraMap BF64 BF64 a = a := rfl

/-- The novel-basis polynomial of `c` evaluates to `encN`. -/
theorem encPoly_eval_K {k : ℕ} (c : Fin k → BF64) (i : ℕ) : (encPoly point c).eval (point i) = encN point c i :=
  encPoly_eval point (i + 1) k c ⟨i, by omega⟩

/-- `point` is injective on `range (2^ℓ)` for `ℓ ≤ 64`. -/
theorem ptK_injOn_range {ℓ : ℕ} (h : ℓ ≤ 64) : Set.InjOn point (range (2 ^ ℓ) : Set ℕ) :=
  fun _ ha _ hb e => point_injOn_N h (Set.mem_Iio.2 (mem_range.1 ha)) (Set.mem_Iio.2 (mem_range.1 hb)) e

/-- **Extension**: if `A` holds the values of `Q` (degree `< 2^ℓ`) on `point [0, 2^ℓ)`, the inverse
NTT, zero padding and the forward NTT of size `2^(ℓ+1)` give `Q` on `point [0, 2^(ℓ+1))`. -/
theorem extend_eval {N ℓ : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (Q : BF64[X])
    (hQ : Q.degree < (2 ^ ℓ : ℕ)) (A : ℕ → BF64) (hA : ∀ x < 2 ^ ℓ, A x = Q.eval (point x)) :
    ∀ i < 2 ^ (ℓ + 1), fwdRun point N (ℓ + 1)
      (fun i => if i < 2 ^ ℓ then bflyRun point N 0 ℓ A i else 0) i = Q.eval (point i) := by
  intro i hi
  have hpt := point_injOn_N hN64
  set c : Fin (2 ^ ℓ) → BF64 := coeffsOfValues point N ℓ A with hc
  rw [fwdRun_enc point_xor hpt (m := ℓ) (n := ℓ + 1) (by omega) hN c _ (fun x => by
      by_cases hx : x < 2 ^ ℓ
      · rw [if_pos hx, dif_pos hx, bflyRun_eq point N 0 ℓ A hx]; rfl
      · rw [if_neg hx, dif_neg hx]) hi, ← encPoly_eval_K]
  congr 1
  have hk : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := range (2 ^ ℓ)) (v := point)
    (ptK_injOn_range (by omega)) ?_ ?_ fun j hj => ?_
  · rw [card_range]; exact mem_degreeLT.1 (encPoly_mem hpt hk c)
  · rwa [card_range]
  · rw [encPoly_eval_K, coeffs_spec point_xor hpt (by omega) A (mem_range.1 hj), hA j (mem_range.1 hj)]

/-! ## The tree's polynomials -/

/-- The product of the leaves of node `p` at height `h`: `X − point j` for the positions
`j ∈ [p·2^h, (p+1)·2^h)` outside `S`. -/
noncomputable def nodePoly (S : List ℕ) (h p : ℕ) : BF64[X] :=
  ∏ j ∈ range (2 ^ h), if p * 2 ^ h + j ∈ S then 1 else X - C (point (p * 2 ^ h + j))

/-- **`Λ = Π_{j < 2^ℓ, j ∉ S} (X − point j)`.** -/
noncomputable def lamPoly (S : List ℕ) (ℓ : ℕ) : BF64[X] :=
  ∏ j ∈ range (2 ^ ℓ), if j ∈ S then 1 else X - C (point j)

theorem lamPoly_eq (S : List ℕ) (ℓ : ℕ) : lamPoly S ℓ = nodePoly S ℓ 0 := by
  simp [lamPoly, nodePoly]

theorem nodePoly_succ (S : List ℕ) (h p : ℕ) :
    nodePoly S (h + 1) p = nodePoly S h (2 * p) * nodePoly S h (2 * p + 1) := by
  rw [nodePoly, pow_succ, mul_two, prod_range_add, nodePoly, nodePoly]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [show p * (2 ^ h + 2 ^ h) + j = 2 * p * 2 ^ h + j by ring]
  · refine prod_congr rfl fun j _ => ?_
    rw [show p * (2 ^ h + 2 ^ h) + (2 ^ h + j) = (2 * p + 1) * 2 ^ h + j by ring]

theorem natDegree_nodePoly_le (S : List ℕ) (h p : ℕ) : (nodePoly S h p).natDegree ≤ 2 ^ h := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ range (2 ^ h), (if p * 2 ^ h + j ∈ S then (1 : BF64[X]) else X - C (point (p * 2 ^ h + j))).natDegree
      ≤ ∑ _j ∈ range (2 ^ h), 1 := sum_le_sum fun j _ => by
        split_ifs
        · simp
        · rw [natDegree_X_sub_C]
    _ = 2 ^ h := by simp

theorem degree_nodePoly_lt (S : List ℕ) (h p : ℕ) : (nodePoly S h p).degree < (2 ^ (h + 1) : ℕ) :=
  degree_le_natDegree.trans_lt (by
    have := natDegree_nodePoly_le S h p
    have h2 : 2 ^ h < 2 ^ (h + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast this.trans_lt h2)

/-- **The tree**: after `h` levels, block `p` holds `nodePoly S h p` on `point [0, 2^(h+1))`. -/
theorem lam_eval {N : ℕ} (hN64 : N ≤ 64) (S : List ℕ) : ∀ h, h + 1 ≤ N → ∀ p x, x < 2 ^ (h + 1) →
    lam N S h (p * 2 ^ (h + 1) + x) = (nodePoly S h p).eval (point x)
  | 0, _, p, x, hx => by
    have hx2 : x < 2 := by simpa using hx
    have e1 : (p * 2 ^ (0 + 1) + x) / 2 = p := by omega
    have e2 : (p * 2 ^ (0 + 1) + x) % 2 = x := by omega
    simp only [lam, leafRow, e1, e2, nodePoly, pow_zero, range_one, prod_singleton, mul_one,
      add_zero]
    split_ifs
    · simp
    · simp only [eval_sub, eval_X, eval_C]
      rw [add_comm, CharTwo.sub_eq_add]
  | h + 1, hh, p, x, hx => by
    have ih := lam_eval hN64 S h (by omega)
    have hp2 : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [pow_succ]; ring
    have e1 : (p * 2 ^ (h + 1 + 1) + x) / 2 ^ (h + 2) = p := by
      rw [show h + 1 + 1 = h + 2 from rfl, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hx, Nat.zero_add]
    have e2 : (p * 2 ^ (h + 1 + 1) + x) % 2 ^ (h + 2) = x := by
      rw [show h + 1 + 1 = h + 2 from rfl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    simp only [lam, treeLevel, e1, e2]
    rw [nodePoly_succ, eval_mul]
    congr 1
    · refine extend_eval (ℓ := h + 1) (by omega) hN64 _ (degree_nodePoly_lt S h (2 * p)) _ (fun j hj => ?_) x hx
      rw [← ih (2 * p) j hj]
      congr 1
      rw [pow_succ]; ring
    · refine extend_eval (ℓ := h + 1) (by omega) hN64 _ (degree_nodePoly_lt S h (2 * p + 1)) _
        (fun j hj => ?_) x hx
      rw [← ih (2 * p + 1) j hj]
      congr 1
      rw [pow_succ]; ring

/-- **The root holds `Λ`** on `point [0, 2^(ℓ+1))`. -/
theorem lam_root {N ℓ : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (S : List ℕ) {i : ℕ}
    (hi : i < 2 ^ (ℓ + 1)) : lam N S ℓ i = (lamPoly S ℓ).eval (point i) := by
  have := lam_eval hN64 S ℓ hN 0 i hi
  rwa [Nat.zero_mul, Nat.zero_add, ← lamPoly_eq] at this

end Lvm6.Subfield32.FD

end ScopeSubfield32FDTree

section ScopeLvm6FDCorrect
-- lvm6 X1 (BLUEPRINT §3 `FD1`): correctness of the pure decoder. New; the dual-code step uses
-- Mathlib's `Lagrange.coeff_eq_sum`.


/-!
# `FD1` is correct

**`fd1_correct`**: if `y` agrees with `Enc(c)` on the `k + 2` positions `S` except possibly at one
(`OneErr`), `fd1` returns `c` (zero-padded to `2^ℓ`).

The steps, with `Λ = lamPoly S ℓ`, `T = S.toFinset`, `f = encPoly ptK c`:

* `Λ` vanishes on `V ∖ S` and nowhere else on `ptK [0, 2^N)` (`lamPoly_eval_out`,
  `lamPoly_eval_ne`); its degree is `2^ℓ − |T|` (`natDegree_lamPoly`).
* The dual multipliers: `Λ(ptK i) · Π_{j ∈ T∖i} (ptK i − ptK j) = c_V` for `i ∈ T`, with
  `c_V = Π_{0 < c < 2^ℓ} ptK c` independent of `i` (`lam_mul_prod_eq`, `V` is additive).
* **`dual_sum`**: `Σ_{i ∈ T} F(ptK i) Λ(ptK i) = 0` for `deg F < |T| − 1` (Lagrange: the
  coefficient `|T| − 1` of the interpolant). With `F = f` and `F = f·X`: the syndromes of a
  codeword vanish, so `s₀ = δ Λ(a*)`, `s₁ = δ Λ(a*) a*` for the error `δ` at `a*`.
* `gIn` are the values of `f·Λ` on `V` (`gIn_eq`), `deg (f·Λ) < 2^ℓ`, so `gEval` is `f·Λ` on
  `ptK [0, 2^(ℓ+1))` (`extend_eval`) and `fCos` is `f` on the coset; the coset's inverse NTT gives
  `f`'s coefficients, unique since the novel basis is triangular (`encPoly_ne_zero`).
-/

namespace Lvm6.FD

open Lvm.Nb Lvm.X Finset Polynomial

/-! ## `Λ` -/

section Lam
variable (S : List ℕ) (ℓ : ℕ)

theorem eval_lamPoly (x : BF64) :
    (lamPoly S ℓ).eval x = ∏ j ∈ range (2 ^ ℓ), if j ∈ S then 1 else x - ptK j := by
  simp only [lamPoly, eval_prod]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem lamPoly_eval_out {j : ℕ} (hj : j < 2 ^ ℓ) (hjS : j ∉ S) : (lamPoly S ℓ).eval (ptK j) = 0 := by
  rw [eval_lamPoly]
  exact prod_eq_zero (mem_range.2 hj) (by simp [hjS])

theorem lamPoly_eval_ne (hℓ : ℓ ≤ 64) {i : ℕ} (hi : i < 2 ^ 64) (h : i ∈ S ∨ 2 ^ ℓ ≤ i) :
    (lamPoly S ℓ).eval (ptK i) ≠ 0 := by
  rw [eval_lamPoly]
  refine prod_ne_zero_iff.2 fun j hj => ?_
  split_ifs with hjS
  · exact one_ne_zero
  · have hj' := mem_range.1 hj
    have hij : i ≠ j := by rintro rfl; rcases h with h | h <;> [exact hjS h; omega]
    have h64 : j < 2 ^ 64 := hj'.trans_le (Nat.pow_le_pow_right (by norm_num) hℓ)
    exact sub_ne_zero.2 fun e => hij (ptK_injOn64 (Set.mem_Iio.2 hi) (Set.mem_Iio.2 h64) e)

theorem natDegree_lamPoly (hS : ∀ j ∈ S, j < 2 ^ ℓ) :
    (lamPoly S ℓ).natDegree = 2 ^ ℓ - S.toFinset.card := by
  classical
  rw [lamPoly, natDegree_prod_of_monic _ _ (fun j _ => by split_ifs <;> simp [monic_X_sub_C])]
  have e1 : ∀ j ∈ range (2 ^ ℓ), (if j ∈ S then (1 : BF64[X]) else X - C (ptK j)).natDegree =
      if j ∈ S then 0 else 1 := fun j _ => by split_ifs <;> simp
  rw [sum_congr rfl e1, sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add]
  have e2 : (range (2 ^ ℓ)).filter (fun j => j ∈ S) = S.toFinset := by
    ext j; simp only [mem_filter, mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hS j h, h⟩⟩
  have := card_filter_add_card_filter_not (s := range (2 ^ ℓ)) (fun j => j ∈ S)
  rw [e2, card_range] at this
  omega

/-- `c_V`: the product of the nonzero points of `V = ptK [0, 2^ℓ)`. -/
noncomputable def cV : BF64 := ∏ c ∈ (range (2 ^ ℓ)).erase 0, ptK c

theorem prod_erase_eq_cV {i : ℕ} (hi : i < 2 ^ ℓ) :
    ∏ j ∈ (range (2 ^ ℓ)).erase i, (ptK i - ptK j) = cV ℓ := by
  rw [cV]
  refine prod_nbij' (fun j => i ^^^ j) (fun c => i ^^^ c) (fun j hj => ?_) (fun c hc => ?_)
    (fun j _ => by simp) (fun c _ => by simp) (fun j _ => ?_)
  · obtain ⟨hji, hj⟩ := mem_erase.1 hj
    refine mem_erase.2 ⟨fun h => hji ?_, mem_range.2 (Nat.xor_lt_two_pow hi (mem_range.1 hj))⟩
    have := congrArg (fun z => i ^^^ z) h
    simpa [← Nat.xor_assoc] using this
  · obtain ⟨hc0, hc⟩ := mem_erase.1 hc
    refine mem_erase.2 ⟨fun h => hc0 ?_, mem_range.2 (Nat.xor_lt_two_pow hi (mem_range.1 hc))⟩
    have := congrArg (fun z => i ^^^ z) h
    simpa [← Nat.xor_assoc] using this
  · rw [ptK_xor, CharTwo.sub_eq_add]

theorem pt_lt64 (hℓ : ℓ ≤ 64) {j : ℕ} (hj : j < 2 ^ ℓ) : j < 2 ^ 64 :=
  hj.trans_le (Nat.pow_le_pow_right (by norm_num) hℓ)

theorem injOn_S (hℓ : ℓ ≤ 64) (hS : ∀ j ∈ S, j < 2 ^ ℓ) : Set.InjOn ptK (S.toFinset : Set ℕ) :=
  fun a ha b hb e => ptK_injOn64 (Set.mem_Iio.2 (pt_lt64 ℓ hℓ (hS a (by simpa using ha))))
    (Set.mem_Iio.2 (pt_lt64 ℓ hℓ (hS b (by simpa using hb)))) e

theorem prodS_ne (hℓ : ℓ ≤ 64) (hS : ∀ j ∈ S, j < 2 ^ ℓ) {i : ℕ} (hi : i ∈ S) :
    ∏ j ∈ S.toFinset.erase i, (ptK i - ptK j) ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun e => (mem_erase.1 hj).1
    (injOn_S S ℓ hℓ hS (by simpa using (mem_erase.1 hj).2) (by simpa using hi) e.symm)

/-- **The dual multipliers**: `Λ(ptK i) · Π_{j ∈ S∖i} (ptK i − ptK j) = c_V` for `i ∈ S`. -/
theorem lam_mul_prod_eq (hS : ∀ j ∈ S, j < 2 ^ ℓ) {i : ℕ} (hi : i ∈ S) :
    (lamPoly S ℓ).eval (ptK i) * ∏ j ∈ S.toFinset.erase i, (ptK i - ptK j) = cV ℓ := by
  classical
  rw [← prod_erase_eq_cV ℓ (hS i hi), eval_lamPoly]
  have e1 : ∏ j ∈ range (2 ^ ℓ), (if j ∈ S then (1 : BF64) else ptK i - ptK j) =
      ∏ j ∈ (range (2 ^ ℓ)).filter (fun j => j ∉ S), (ptK i - ptK j) := by
    rw [prod_filter]; exact prod_congr rfl fun j _ => by split_ifs <;> simp_all
  rw [e1, ← prod_union]
  · congr 1
    ext j
    simp only [mem_union, mem_filter, mem_range, mem_erase, List.mem_toFinset]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h => h2 (h ▸ hi), h1⟩
      · exact ⟨h1, hS j h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hj : j ∈ S
      · exact Or.inr ⟨h1, hj⟩
      · exact Or.inl ⟨h2, hj⟩
  · refine disjoint_left.2 fun j h1 h2 => ?_
    simp only [mem_filter, mem_erase, List.mem_toFinset] at h1 h2
    exact h1.2 h2.2

/-- **The dual code** (generalised RS on `S` with multipliers `Λ/c_V`): `Σ_{i ∈ S} F(ptK i) Λ(ptK i)
= 0` for `deg F < |S| − 1`. -/
theorem dual_sum (hℓ : ℓ ≤ 64) (hS : ∀ j ∈ S, j < 2 ^ ℓ) (F : BF64[X])
    (hF : F.degree < (S.toFinset.card - 1 : ℕ)) :
    ∑ i ∈ S.toFinset, F.eval (ptK i) * (lamPoly S ℓ).eval (ptK i) = 0 := by
  have hc := Lagrange.coeff_eq_sum (injOn_S S ℓ hℓ hS) (P := F)
    (hF.trans_le (by exact_mod_cast Nat.sub_le _ _))
  rw [coeff_eq_zero_of_degree_lt hF] at hc
  have e : ∀ i ∈ S.toFinset, F.eval (ptK i) * (lamPoly S ℓ).eval (ptK i) =
      cV ℓ * (F.eval (ptK i) / ∏ j ∈ S.toFinset.erase i, (ptK i - ptK j)) := fun i hi => by
    have hi' : i ∈ S := by simpa using hi
    rw [← lam_mul_prod_eq S ℓ hS hi']
    field_simp [prodS_ne S ℓ hℓ hS hi']
  rw [sum_congr rfl e, ← mul_sum, ← hc, mul_zero]

end Lam

/-! ## Uniqueness of novel-basis coefficients on the coset -/

theorem encPoly_pad {n k : ℕ} (hk : k ≤ n) (c : Fin k → BF64) :
    encPoly ptK (fun x : Fin n => if h : (x : ℕ) < k then c ⟨x, h⟩ else 0) = encPoly ptK c := by
  let g : ℕ → BF64[X] := fun x =>
    C (if h : x < k then c ⟨x, h⟩ else 0) * (novelX ptK x).map (algebraMap BF64 BF64)
  have e1 : encPoly ptK (fun x : Fin n => if h : (x : ℕ) < k then c ⟨x, h⟩ else 0) =
      ∑ x ∈ range n, g x := Fin.sum_univ_eq_sum_range g n
  have e2 : encPoly ptK c = ∑ x ∈ range k, g x := by
    rw [← Fin.sum_univ_eq_sum_range g k, encPoly]
    exact sum_congr rfl fun x _ => by simp [g, x.2]
  rw [e1, e2]
  exact (sum_subset (range_subset_range.2 hk) fun x _ hx => by
    simp [g, show ¬ x < k from fun h => hx (mem_range.2 h)]).symm

/-- The coset's inverse NTT returns the novel-basis coefficients of a message of length
`k ≤ 2^ℓ`. -/
theorem coset_coeffs {N ℓ k : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hk : k ≤ 2 ^ ℓ)
    (c : Fin k → BF64) {x : ℕ} (hx : x < 2 ^ ℓ) :
    coeffsAt ptK N ℓ (2 ^ ℓ) (fun j => (encPoly ptK c).eval (ptK (2 ^ ℓ + j))) x =
      if h : x < k then c ⟨x, h⟩ else 0 := by
  classical
  have hpt := ptK_injOn hN64
  have h2N : 2 ^ ℓ + 2 ^ ℓ ≤ 2 ^ N := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hN; rw [pow_succ] at this; omega
  set w : Fin (2 ^ ℓ) → BF64 := fun x =>
    coeffsAt ptK N ℓ (2 ^ ℓ) (fun j => (encPoly ptK c).eval (ptK (2 ^ ℓ + j))) x with hw
  set cp : Fin (2 ^ ℓ) → BF64 := fun x => if h : (x : ℕ) < k then c ⟨x, h⟩ else 0 with hcp
  have hnN : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly : encPoly ptK w = encPoly ptK cp := by
    rw [hcp, encPoly_pad hk c]
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := range (2 ^ ℓ))
      (v := fun j => ptK (2 ^ ℓ + j)) (fun a ha b hb e => ?_) ?_ ?_ fun j hj => ?_
    · have := hpt (Set.mem_Iio.2 (show 2 ^ ℓ + a < 2 ^ N by have := mem_range.1 ha; omega))
        (Set.mem_Iio.2 (show 2 ^ ℓ + b < 2 ^ N by have := mem_range.1 hb; omega)) e
      omega
    · rw [card_range]; exact mem_degreeLT.1 (encPoly_mem hpt hnN w)
    · rw [card_range]
      exact (mem_degreeLT.1 (encPoly_mem hpt (hk.trans hnN) c)).trans_le (by exact_mod_cast hk)
    · have hj' := mem_range.1 hj
      have hsp := coeffsAt_spec ptK_xor hpt ℓ (2 ^ ℓ) (fun j => (encPoly ptK c).eval (ptK (2 ^ ℓ + j)))
        (by omega) h2N (fun i hi => by rw [two_pow_add_eq_xor hi, ptK_xor]) j hj'
      rw [encPoly_eval_K, encN, ← hsp]
      exact Fin.sum_univ_eq_sum_range (fun x => coeffsAt ptK N ℓ (2 ^ ℓ)
        (fun j => (encPoly ptK c).eval (ptK (2 ^ ℓ + j))) x *
          algebraMap BF64 BF64 ((novelX ptK x).eval (ptK (2 ^ ℓ + j)))) _
  have hwc : w = cp := by
    by_contra hne
    apply encPoly_ne_zero hpt hnN (sub_ne_zero.2 hne)
    rw [show encPoly ptK (w - cp) = encPoly ptK w - encPoly ptK cp by
      simp [encPoly, sub_mul, sum_sub_distrib], hpoly, sub_self]
  have := congrFun hwc ⟨x, hx⟩
  simpa [hw, hcp] using this

/-! ## The main theorem -/

theorem two_eq_zero_K : (2 : BF64) = 0 := CharTwo.two_eq_zero

/-- **`fd1_correct`**: with at most one error on the `k + 2` positions `S`, `FD1` returns the
message (zero-padded to `2^ℓ`). -/
theorem fd1_correct {N ℓ k : ℕ} {S : List ℕ} {y : ℕ → BF64} {c : Fin k → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (h : OneErr ℓ k S y c) :
    ∀ x < 2 ^ ℓ, fd1 N ℓ S y x = if hx : x < k then c ⟨x, hx⟩ else 0 := by
  classical
  obtain ⟨hnd, hlen, hSn, e, he⟩ := h
  have hℓ64 : ℓ ≤ 64 := by omega
  have hT : S.toFinset.card = k + 2 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hTn : k + 2 ≤ 2 ^ ℓ := by
    rw [← hT, ← card_range (2 ^ ℓ)]
    exact card_le_card fun j hj => mem_range.2 (hSn j (by simpa using hj))
  have hnN : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
  have h2N : 2 ^ (ℓ + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hN64' : 2 ^ N ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hN64
  set f := encPoly ptK c with hf
  set L := lamPoly S ℓ with hLdef
  have hfdeg : f.degree < k := mem_degreeLT.1 (encPoly_mem (ptK_injOn hN64) (by omega) c)
  have hfe : ∀ j, f.eval (ptK j) = encN ptK c j := encPoly_eval_K c
  have hlam : ∀ i < 2 ^ (ℓ + 1), lam N S ℓ i = L.eval (ptK i) := fun i hi => lam_root hN hN64 S hi
  have hL0 : ∀ j < 2 ^ ℓ, j ∉ S → L.eval (ptK j) = 0 := fun j hj hjS => lamPoly_eval_out S ℓ hj hjS
  have hLne : ∀ j ∈ S, L.eval (ptK j) ≠ 0 := fun j hj =>
    lamPoly_eval_ne S ℓ hℓ64 (pt_lt64 ℓ hℓ64 (hSn j hj)) (Or.inl hj)
  -- the dual sums
  have d0 : ∑ j ∈ S.toFinset, f.eval (ptK j) * L.eval (ptK j) = 0 :=
    dual_sum S ℓ hℓ64 hSn f (by rw [hT]; exact hfdeg.trans_le (by exact_mod_cast (by omega : k ≤ k + 2 - 1)))
  have d1 : ∑ j ∈ S.toFinset, (f * X).eval (ptK j) * L.eval (ptK j) = 0 := by
    refine dual_sum S ℓ hℓ64 hSn (f * X) ?_
    rw [hT]
    rcases eq_or_ne f 0 with hf0 | hf0
    · rw [hf0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_mul_X, degree_eq_natDegree hf0]
      have := (natDegree_lt_iff_degree_lt hf0).2 hfdeg
      exact_mod_cast (by omega : f.natDegree + 1 < k + 2 - 1)
  -- the syndromes
  have hs0 : syn0 N ℓ S y = ∑ j ∈ S.toFinset, y j * L.eval (ptK j) := by
    rw [syn0, ← List.sum_toFinset _ hnd]
    exact sum_congr rfl fun j hj => by rw [hlam j (by have := hSn j (by simpa using hj); omega)]
  have hs1 : syn1 N ℓ S y = ∑ j ∈ S.toFinset, y j * L.eval (ptK j) * ptK j := by
    rw [syn1, ← List.sum_toFinset _ hnd]
    exact sum_congr rfl fun j hj => by rw [hlam j (by have := hSn j (by simpa using hj); omega)]
  set δ : ℕ → BF64 := fun j => y j - f.eval (ptK j) with hδ
  have hδ0 : ∀ j ∈ S, j ≠ e → δ j = 0 := fun j hj hje => by
    simp only [hδ, he j hj hje, hfe, sub_self]
  set D : BF64 := if e ∈ S then δ e * L.eval (ptK e) else 0 with hD
  have hsumδ : ∀ g : ℕ → BF64, ∑ j ∈ S.toFinset, δ j * g j = if e ∈ S then δ e * g e else 0 := by
    intro g
    split_ifs with heS
    · exact sum_eq_single_of_mem e (by simpa using heS) fun j hj hje => by
        rw [hδ0 j (by simpa using hj) hje, zero_mul]
    · exact sum_eq_zero fun j hj => by
        rw [hδ0 j (by simpa using hj) (fun h => heS (h ▸ by simpa using hj)), zero_mul]
  have hs0D : syn0 N ℓ S y = D := by
    rw [hs0]
    calc ∑ j ∈ S.toFinset, y j * L.eval (ptK j)
        = ∑ j ∈ S.toFinset, (f.eval (ptK j) * L.eval (ptK j) + δ j * L.eval (ptK j)) :=
          sum_congr rfl fun j _ => by simp only [hδ]; ring
      _ = D := by rw [sum_add_distrib, d0, zero_add, hsumδ]
  have hs1D : syn1 N ℓ S y = D * ptK e := by
    have d1' : ∑ j ∈ S.toFinset, f.eval (ptK j) * (L.eval (ptK j) * ptK j) = 0 := by
      rw [← d1]; exact sum_congr rfl fun j _ => by rw [eval_mul, eval_X]; ring
    rw [hs1]
    calc ∑ j ∈ S.toFinset, y j * L.eval (ptK j) * ptK j
        = ∑ j ∈ S.toFinset, (f.eval (ptK j) * (L.eval (ptK j) * ptK j) +
            δ j * (L.eval (ptK j) * ptK j)) :=
          sum_congr rfl fun j _ => by simp only [hδ]; ring
      _ = D * ptK e := by
          rw [sum_add_distrib, d1', zero_add, hsumδ, hD]
          split_ifs <;> ring
  -- `gIn` is `f·Λ` on `V`
  have hg : ∀ j < 2 ^ ℓ, gIn N ℓ S y j = (f * L).eval (ptK j) := by
    by_cases hD0 : D = 0
    · have hnc : ∀ j, ¬ corrAt N ℓ S y j := fun j hc => hc.1 (hs0D.trans hD0)
      have hyS : ∀ j ∈ S, y j = f.eval (ptK j) := fun j hj => by
        by_cases hje : j = e
        · subst hje
          have : δ j * L.eval (ptK j) = 0 := by rw [hD, if_pos hj] at hD0; exact hD0
          have := (mul_eq_zero.1 this).resolve_right (hLne j hj)
          simpa [hδ, sub_eq_zero] using this
        · rw [he j hj hje, hfe]
      intro j hj
      simp only [gIn, hnc, if_false, add_zero, hlam j (by omega), eval_mul]
      split_ifs with hjS
      · rw [hyS j hjS]
      · rw [hL0 j hj hjS, mul_zero]
    · have heS : e ∈ S := by by_contra h'; exact hD0 (by rw [hD, if_neg h'])
      have hs0ne : syn0 N ℓ S y ≠ 0 := hs0D ▸ hD0
      have hidx : errIdx N ℓ S y = e := by
        rw [errIdx, hs1D, hs0D, show D * ptK e * D⁻¹ = ptK e by field_simp]
        simp only [ptK, BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (pt_lt64 ℓ hℓ64 (hSn e heS))
      have hcorr : ∀ j, corrAt N ℓ S y j ↔ j = e := fun j =>
        ⟨fun hc => hc.2.2.symm.trans hidx, fun hje => ⟨hs0ne, hidx ▸ hSn e heS, hidx.trans hje.symm⟩⟩
      intro j hj
      simp only [gIn, hlam j (by omega), eval_mul]
      by_cases hje : j = e
      · subst hje
        rw [if_pos heS, if_pos ((hcorr j).2 rfl), hs0D, hD, if_pos heS]
        simp only [hδ]
        linear_combination (y j - f.eval (ptK j)) * L.eval (ptK j) * two_eq_zero_K
      · rw [if_neg (fun hc => hje ((hcorr j).1 hc)), add_zero]
        split_ifs with hjS
        · rw [he j hjS hje, hfe]
        · rw [hL0 j hj hjS, mul_zero]
  -- `deg (f·Λ) < 2^ℓ`
  have hgdeg : (f * L).degree < (2 ^ ℓ : ℕ) := by
    rcases eq_or_ne f 0 with hf0 | hf0
    · rw [hf0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    have hLm : L.Monic := monic_prod_of_monic _ _ fun j _ => by split_ifs <;> simp [monic_X_sub_C]
    rw [degree_eq_natDegree (mul_ne_zero hf0 hLm.ne_zero), natDegree_mul hf0 hLm.ne_zero,
      natDegree_lamPoly S ℓ hSn, hT]
    have := (natDegree_lt_iff_degree_lt hf0).2 hfdeg
    exact_mod_cast (by omega : f.natDegree + (2 ^ ℓ - (k + 2)) < 2 ^ ℓ)
  have hge : ∀ i < 2 ^ (ℓ + 1), gEval N ℓ S y i = (f * L).eval (ptK i) :=
    extend_eval hN hN64 _ hgdeg _ hg
  have hfc : ∀ j < 2 ^ ℓ, fCos N ℓ S y (2 ^ ℓ + j) = f.eval (ptK (2 ^ ℓ + j)) := fun j hj => by
    have hne : L.eval (ptK (2 ^ ℓ + j)) ≠ 0 :=
      lamPoly_eval_ne S ℓ hℓ64 (by omega) (Or.inr (by omega))
    rw [fCos, if_neg (by omega), hge _ (by omega), hlam _ (by omega), eval_mul, mul_assoc,
      mul_inv_cancel₀ hne, mul_one]
  have hfc0 : ∀ j < 2 ^ ℓ, fCos N ℓ S y j = 0 := fun j hj => by rw [fCos, if_pos hj]
  intro x hx
  rw [fd1, bflyRun_eq ptK N 0 (ℓ + 1) _ (by omega)]
  simp only [coeffsAt]
  rw [if_neg (by omega), Nat.add_sub_cancel_left, coeffsAt_zero N ℓ 0 _ hfc0 x hx, sub_zero, Nat.zero_add,
    coeffsAt_congr N ℓ (2 ^ ℓ) _ (fun j => f.eval (ptK (2 ^ ℓ + j))) (fun j hj => hfc j hj) x hx]
  exact coset_coeffs hN hN64 (by omega) c hx

/-- Non-vacuity with a nonzero message and a real error: the constant message `1` (`k = 1`) on
`S = [0, 1, 2]`, with the value at position `2` wrong. -/
theorem oneErr_example1 :
    OneErr 2 1 [0, 1, 2] (fun j => if j = 2 then 0 else 1) (fun _ => 1) := by
  refine ⟨by decide, rfl, by decide, 2, fun j hj hj2 => ?_⟩
  simp [encN, novelX, bitProd, bitSel, hj2]

/-- `FD1` corrects that error: the decoded message is `1`. -/
theorem fd1_example1 : fd1 3 2 [0, 1, 2] (fun j => if j = 2 then 0 else 1) 0 = 1 := by
  rw [fd1_correct (k := 1) (c := fun _ => 1) (by norm_num) (by norm_num) oneErr_example1 0 (by norm_num)]
  rfl

end Lvm6.FD

end ScopeLvm6FDCorrect

section ScopeSubfield32FDCorrect
-- lvm6 X1 (BLUEPRINT §3 `FD1`): correctness of the pure decoder. New; the dual-code step uses
-- Mathlib's `Lagrange.coeff_eq_sum`.


/-!
# `FD1` is correct

**`fd1_correct`**: if `y` agrees with `Enc(c)` on the `k + 2` positions `S` except possibly at one
(`OneErr`), `fd1` returns `c` (zero-padded to `2^ℓ`).

The steps, with `Λ = lamPoly S ℓ`, `T = S.toFinset`, `f = encPoly point c`:

* `Λ` vanishes on `V ∖ S` and nowhere else on `point [0, 2^N)` (`lamPoly_eval_out`,
  `lamPoly_eval_ne`); its degree is `2^ℓ − |T|` (`natDegree_lamPoly`).
* The dual multipliers: `Λ(point i) · Π_{j ∈ T∖i} (point i − point j) = c_V` for `i ∈ T`, with
  `c_V = Π_{0 < c < 2^ℓ} point c` independent of `i` (`lam_mul_prod_eq`, `V` is additive).
* **`dual_sum`**: `Σ_{i ∈ T} F(point i) Λ(point i) = 0` for `deg F < |T| − 1` (Lagrange: the
  coefficient `|T| − 1` of the interpolant). With `F = f` and `F = f·X`: the syndromes of a
  codeword vanish, so `s₀ = δ Λ(a*)`, `s₁ = δ Λ(a*) a*` for the error `δ` at `a*`.
* `gIn` are the values of `f·Λ` on `V` (`gIn_eq`), `deg (f·Λ) < 2^ℓ`, so `gEval` is `f·Λ` on
  `point [0, 2^(ℓ+1))` (`extend_eval`) and `fCos` is `f` on the coset; the coset's inverse NTT gives
  `f`'s coefficients, unique since the novel basis is triangular (`encPoly_ne_zero`).
-/

namespace Lvm6.Subfield32.FD

open Lvm.Nb Lvm.X Finset Polynomial

/-! ## `Λ` -/

section Lam
variable (S : List ℕ) (ℓ : ℕ)

theorem eval_lamPoly (x : BF64) :
    (lamPoly S ℓ).eval x = ∏ j ∈ range (2 ^ ℓ), if j ∈ S then 1 else x - point j := by
  simp only [lamPoly, eval_prod]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem lamPoly_eval_out {j : ℕ} (hj : j < 2 ^ ℓ) (hjS : j ∉ S) : (lamPoly S ℓ).eval (point j) = 0 := by
  rw [eval_lamPoly]
  exact prod_eq_zero (mem_range.2 hj) (by simp [hjS])

theorem lamPoly_eval_ne (hℓ : ℓ ≤ 64) {i : ℕ} (hi : i < 2 ^ 64) (h : i ∈ S ∨ 2 ^ ℓ ≤ i) :
    (lamPoly S ℓ).eval (point i) ≠ 0 := by
  rw [eval_lamPoly]
  refine prod_ne_zero_iff.2 fun j hj => ?_
  split_ifs with hjS
  · exact one_ne_zero
  · have hj' := mem_range.1 hj
    have hij : i ≠ j := by rintro rfl; rcases h with h | h <;> [exact hjS h; omega]
    have h64 : j < 2 ^ 64 := hj'.trans_le (Nat.pow_le_pow_right (by norm_num) hℓ)
    exact sub_ne_zero.2 fun e => hij (point_injOn (Set.mem_Iio.2 hi) (Set.mem_Iio.2 h64) e)

theorem natDegree_lamPoly (hS : ∀ j ∈ S, j < 2 ^ ℓ) :
    (lamPoly S ℓ).natDegree = 2 ^ ℓ - S.toFinset.card := by
  classical
  rw [lamPoly, natDegree_prod_of_monic _ _ (fun j _ => by split_ifs <;> simp [monic_X_sub_C])]
  have e1 : ∀ j ∈ range (2 ^ ℓ), (if j ∈ S then (1 : BF64[X]) else X - C (point j)).natDegree =
      if j ∈ S then 0 else 1 := fun j _ => by split_ifs <;> simp
  rw [sum_congr rfl e1, sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add]
  have e2 : (range (2 ^ ℓ)).filter (fun j => j ∈ S) = S.toFinset := by
    ext j; simp only [mem_filter, mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hS j h, h⟩⟩
  have := card_filter_add_card_filter_not (s := range (2 ^ ℓ)) (fun j => j ∈ S)
  rw [e2, card_range] at this
  omega

/-- `c_V`: the product of the nonzero points of `V = point [0, 2^ℓ)`. -/
noncomputable def cV : BF64 := ∏ c ∈ (range (2 ^ ℓ)).erase 0, point c

theorem prod_erase_eq_cV {i : ℕ} (hi : i < 2 ^ ℓ) :
    ∏ j ∈ (range (2 ^ ℓ)).erase i, (point i - point j) = cV ℓ := by
  rw [cV]
  refine prod_nbij' (fun j => i ^^^ j) (fun c => i ^^^ c) (fun j hj => ?_) (fun c hc => ?_)
    (fun j _ => by simp) (fun c _ => by simp) (fun j _ => ?_)
  · obtain ⟨hji, hj⟩ := mem_erase.1 hj
    refine mem_erase.2 ⟨fun h => hji ?_, mem_range.2 (Nat.xor_lt_two_pow hi (mem_range.1 hj))⟩
    have := congrArg (fun z => i ^^^ z) h
    simpa [← Nat.xor_assoc] using this
  · obtain ⟨hc0, hc⟩ := mem_erase.1 hc
    refine mem_erase.2 ⟨fun h => hc0 ?_, mem_range.2 (Nat.xor_lt_two_pow hi (mem_range.1 hc))⟩
    have := congrArg (fun z => i ^^^ z) h
    simpa [← Nat.xor_assoc] using this
  · rw [point_xor, CharTwo.sub_eq_add]

theorem pt_lt64 (hℓ : ℓ ≤ 64) {j : ℕ} (hj : j < 2 ^ ℓ) : j < 2 ^ 64 :=
  hj.trans_le (Nat.pow_le_pow_right (by norm_num) hℓ)

theorem injOn_S (hℓ : ℓ ≤ 64) (hS : ∀ j ∈ S, j < 2 ^ ℓ) : Set.InjOn point (S.toFinset : Set ℕ) :=
  fun a ha b hb e => point_injOn (Set.mem_Iio.2 (pt_lt64 ℓ hℓ (hS a (by simpa using ha))))
    (Set.mem_Iio.2 (pt_lt64 ℓ hℓ (hS b (by simpa using hb)))) e

theorem prodS_ne (hℓ : ℓ ≤ 64) (hS : ∀ j ∈ S, j < 2 ^ ℓ) {i : ℕ} (hi : i ∈ S) :
    ∏ j ∈ S.toFinset.erase i, (point i - point j) ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun e => (mem_erase.1 hj).1
    (injOn_S S ℓ hℓ hS (by simpa using (mem_erase.1 hj).2) (by simpa using hi) e.symm)

/-- **The dual multipliers**: `Λ(point i) · Π_{j ∈ S∖i} (point i − point j) = c_V` for `i ∈ S`. -/
theorem lam_mul_prod_eq (hS : ∀ j ∈ S, j < 2 ^ ℓ) {i : ℕ} (hi : i ∈ S) :
    (lamPoly S ℓ).eval (point i) * ∏ j ∈ S.toFinset.erase i, (point i - point j) = cV ℓ := by
  classical
  rw [← prod_erase_eq_cV ℓ (hS i hi), eval_lamPoly]
  have e1 : ∏ j ∈ range (2 ^ ℓ), (if j ∈ S then (1 : BF64) else point i - point j) =
      ∏ j ∈ (range (2 ^ ℓ)).filter (fun j => j ∉ S), (point i - point j) := by
    rw [prod_filter]; exact prod_congr rfl fun j _ => by split_ifs <;> simp_all
  rw [e1, ← prod_union]
  · congr 1
    ext j
    simp only [mem_union, mem_filter, mem_range, mem_erase, List.mem_toFinset]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h => h2 (h ▸ hi), h1⟩
      · exact ⟨h1, hS j h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hj : j ∈ S
      · exact Or.inr ⟨h1, hj⟩
      · exact Or.inl ⟨h2, hj⟩
  · refine disjoint_left.2 fun j h1 h2 => ?_
    simp only [mem_filter, mem_erase, List.mem_toFinset] at h1 h2
    exact h1.2 h2.2

/-- **The dual code** (generalised RS on `S` with multipliers `Λ/c_V`): `Σ_{i ∈ S} F(point i) Λ(point i)
= 0` for `deg F < |S| − 1`. -/
theorem dual_sum (hℓ : ℓ ≤ 64) (hS : ∀ j ∈ S, j < 2 ^ ℓ) (F : BF64[X])
    (hF : F.degree < (S.toFinset.card - 1 : ℕ)) :
    ∑ i ∈ S.toFinset, F.eval (point i) * (lamPoly S ℓ).eval (point i) = 0 := by
  have hc := Lagrange.coeff_eq_sum (injOn_S S ℓ hℓ hS) (P := F)
    (hF.trans_le (by exact_mod_cast Nat.sub_le _ _))
  rw [coeff_eq_zero_of_degree_lt hF] at hc
  have e : ∀ i ∈ S.toFinset, F.eval (point i) * (lamPoly S ℓ).eval (point i) =
      cV ℓ * (F.eval (point i) / ∏ j ∈ S.toFinset.erase i, (point i - point j)) := fun i hi => by
    have hi' : i ∈ S := by simpa using hi
    rw [← lam_mul_prod_eq S ℓ hS hi']
    field_simp [prodS_ne S ℓ hℓ hS hi']
  rw [sum_congr rfl e, ← mul_sum, ← hc, mul_zero]

end Lam

/-! ## Uniqueness of novel-basis coefficients on the coset -/

theorem encPoly_pad {n k : ℕ} (hk : k ≤ n) (c : Fin k → BF64) :
    encPoly point (fun x : Fin n => if h : (x : ℕ) < k then c ⟨x, h⟩ else 0) = encPoly point c := by
  let g : ℕ → BF64[X] := fun x =>
    C (if h : x < k then c ⟨x, h⟩ else 0) * (novelX point x).map (algebraMap BF64 BF64)
  have e1 : encPoly point (fun x : Fin n => if h : (x : ℕ) < k then c ⟨x, h⟩ else 0) =
      ∑ x ∈ range n, g x := Fin.sum_univ_eq_sum_range g n
  have e2 : encPoly point c = ∑ x ∈ range k, g x := by
    rw [← Fin.sum_univ_eq_sum_range g k, encPoly]
    exact sum_congr rfl fun x _ => by simp [g, x.2]
  rw [e1, e2]
  exact (sum_subset (range_subset_range.2 hk) fun x _ hx => by
    simp [g, show ¬ x < k from fun h => hx (mem_range.2 h)]).symm

/-- The coset's inverse NTT returns the novel-basis coefficients of a message of length
`k ≤ 2^ℓ`. -/
theorem coset_coeffs {N ℓ k : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hk : k ≤ 2 ^ ℓ)
    (c : Fin k → BF64) {x : ℕ} (hx : x < 2 ^ ℓ) :
    coeffsAt point N ℓ (2 ^ ℓ) (fun j => (encPoly point c).eval (point (2 ^ ℓ + j))) x =
      if h : x < k then c ⟨x, h⟩ else 0 := by
  classical
  have hpt := point_injOn_N hN64
  have h2N : 2 ^ ℓ + 2 ^ ℓ ≤ 2 ^ N := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hN; rw [pow_succ] at this; omega
  set w : Fin (2 ^ ℓ) → BF64 := fun x =>
    coeffsAt point N ℓ (2 ^ ℓ) (fun j => (encPoly point c).eval (point (2 ^ ℓ + j))) x with hw
  set cp : Fin (2 ^ ℓ) → BF64 := fun x => if h : (x : ℕ) < k then c ⟨x, h⟩ else 0 with hcp
  have hnN : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly : encPoly point w = encPoly point cp := by
    rw [hcp, encPoly_pad hk c]
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := range (2 ^ ℓ))
      (v := fun j => point (2 ^ ℓ + j)) (fun a ha b hb e => ?_) ?_ ?_ fun j hj => ?_
    · have := hpt (Set.mem_Iio.2 (show 2 ^ ℓ + a < 2 ^ N by have := mem_range.1 ha; omega))
        (Set.mem_Iio.2 (show 2 ^ ℓ + b < 2 ^ N by have := mem_range.1 hb; omega)) e
      omega
    · rw [card_range]; exact mem_degreeLT.1 (encPoly_mem hpt hnN w)
    · rw [card_range]
      exact (mem_degreeLT.1 (encPoly_mem hpt (hk.trans hnN) c)).trans_le (by exact_mod_cast hk)
    · have hj' := mem_range.1 hj
      have hsp := coeffsAt_spec point_xor hpt ℓ (2 ^ ℓ) (fun j => (encPoly point c).eval (point (2 ^ ℓ + j)))
        (by omega) h2N (fun i hi => by rw [two_pow_add_eq_xor hi, point_xor]) j hj'
      rw [encPoly_eval_K, encN, ← hsp]
      exact Fin.sum_univ_eq_sum_range (fun x => coeffsAt point N ℓ (2 ^ ℓ)
        (fun j => (encPoly point c).eval (point (2 ^ ℓ + j))) x *
          algebraMap BF64 BF64 ((novelX point x).eval (point (2 ^ ℓ + j)))) _
  have hwc : w = cp := by
    by_contra hne
    apply encPoly_ne_zero hpt hnN (sub_ne_zero.2 hne)
    rw [show encPoly point (w - cp) = encPoly point w - encPoly point cp by
      simp [encPoly, sub_mul, sum_sub_distrib], hpoly, sub_self]
  have := congrFun hwc ⟨x, hx⟩
  simpa [hw, hcp] using this

/-! ## The main theorem -/

theorem two_eq_zero_K : (2 : BF64) = 0 := CharTwo.two_eq_zero

/-- **`fd1_correct`**: with at most one error on the `k + 2` positions `S`, `FD1` returns the
message (zero-padded to `2^ℓ`). -/
theorem fd1_correct {N ℓ k : ℕ} {S : List ℕ} {y : ℕ → BF64} {c : Fin k → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (h : OneErr ℓ k S y c) :
    ∀ x < 2 ^ ℓ, fd1 N ℓ S y x = if hx : x < k then c ⟨x, hx⟩ else 0 := by
  classical
  obtain ⟨hnd, hlen, hSn, e, he⟩ := h
  have hℓ64 : ℓ ≤ 64 := by omega
  have hT : S.toFinset.card = k + 2 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hTn : k + 2 ≤ 2 ^ ℓ := by
    rw [← hT, ← card_range (2 ^ ℓ)]
    exact card_le_card fun j hj => mem_range.2 (hSn j (by simpa using hj))
  have hnN : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
  have h2N : 2 ^ (ℓ + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hN64' : 2 ^ N ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hN64
  set f := encPoly point c with hf
  set L := lamPoly S ℓ with hLdef
  have hfdeg : f.degree < k := mem_degreeLT.1 (encPoly_mem (point_injOn_N hN64) (by omega) c)
  have hfe : ∀ j, f.eval (point j) = encN point c j := encPoly_eval_K c
  have hlam : ∀ i < 2 ^ (ℓ + 1), lam N S ℓ i = L.eval (point i) := fun i hi => lam_root hN hN64 S hi
  have hL0 : ∀ j < 2 ^ ℓ, j ∉ S → L.eval (point j) = 0 := fun j hj hjS => lamPoly_eval_out S ℓ hj hjS
  have hLne : ∀ j ∈ S, L.eval (point j) ≠ 0 := fun j hj =>
    lamPoly_eval_ne S ℓ hℓ64 (pt_lt64 ℓ hℓ64 (hSn j hj)) (Or.inl hj)
  -- the dual sums
  have d0 : ∑ j ∈ S.toFinset, f.eval (point j) * L.eval (point j) = 0 :=
    dual_sum S ℓ hℓ64 hSn f (by rw [hT]; exact hfdeg.trans_le (by exact_mod_cast (by omega : k ≤ k + 2 - 1)))
  have d1 : ∑ j ∈ S.toFinset, (f * X).eval (point j) * L.eval (point j) = 0 := by
    refine dual_sum S ℓ hℓ64 hSn (f * X) ?_
    rw [hT]
    rcases eq_or_ne f 0 with hf0 | hf0
    · rw [hf0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_mul_X, degree_eq_natDegree hf0]
      have := (natDegree_lt_iff_degree_lt hf0).2 hfdeg
      exact_mod_cast (by omega : f.natDegree + 1 < k + 2 - 1)
  -- the syndromes
  have hs0 : syn0 N ℓ S y = ∑ j ∈ S.toFinset, y j * L.eval (point j) := by
    rw [syn0, ← List.sum_toFinset _ hnd]
    exact sum_congr rfl fun j hj => by rw [hlam j (by have := hSn j (by simpa using hj); omega)]
  have hs1 : syn1 N ℓ S y = ∑ j ∈ S.toFinset, y j * L.eval (point j) * point j := by
    rw [syn1, ← List.sum_toFinset _ hnd]
    exact sum_congr rfl fun j hj => by rw [hlam j (by have := hSn j (by simpa using hj); omega)]
  set δ : ℕ → BF64 := fun j => y j - f.eval (point j) with hδ
  have hδ0 : ∀ j ∈ S, j ≠ e → δ j = 0 := fun j hj hje => by
    simp only [hδ, he j hj hje, hfe, sub_self]
  set D : BF64 := if e ∈ S then δ e * L.eval (point e) else 0 with hD
  have hsumδ : ∀ g : ℕ → BF64, ∑ j ∈ S.toFinset, δ j * g j = if e ∈ S then δ e * g e else 0 := by
    intro g
    split_ifs with heS
    · exact sum_eq_single_of_mem e (by simpa using heS) fun j hj hje => by
        rw [hδ0 j (by simpa using hj) hje, zero_mul]
    · exact sum_eq_zero fun j hj => by
        rw [hδ0 j (by simpa using hj) (fun h => heS (h ▸ by simpa using hj)), zero_mul]
  have hs0D : syn0 N ℓ S y = D := by
    rw [hs0]
    calc ∑ j ∈ S.toFinset, y j * L.eval (point j)
        = ∑ j ∈ S.toFinset, (f.eval (point j) * L.eval (point j) + δ j * L.eval (point j)) :=
          sum_congr rfl fun j _ => by simp only [hδ]; ring
      _ = D := by rw [sum_add_distrib, d0, zero_add, hsumδ]
  have hs1D : syn1 N ℓ S y = D * point e := by
    have d1' : ∑ j ∈ S.toFinset, f.eval (point j) * (L.eval (point j) * point j) = 0 := by
      rw [← d1]; exact sum_congr rfl fun j _ => by rw [eval_mul, eval_X]; ring
    rw [hs1]
    calc ∑ j ∈ S.toFinset, y j * L.eval (point j) * point j
        = ∑ j ∈ S.toFinset, (f.eval (point j) * (L.eval (point j) * point j) +
            δ j * (L.eval (point j) * point j)) :=
          sum_congr rfl fun j _ => by simp only [hδ]; ring
      _ = D * point e := by
          rw [sum_add_distrib, d1', zero_add, hsumδ, hD]
          split_ifs <;> ring
  -- `gIn` is `f·Λ` on `V`
  have hg : ∀ j < 2 ^ ℓ, gIn N ℓ S y j = (f * L).eval (point j) := by
    by_cases hD0 : D = 0
    · have hnc : ∀ j, ¬ corrAt N ℓ S y j := fun j hc => hc.1 (hs0D.trans hD0)
      have hyS : ∀ j ∈ S, y j = f.eval (point j) := fun j hj => by
        by_cases hje : j = e
        · subst hje
          have : δ j * L.eval (point j) = 0 := by rw [hD, if_pos hj] at hD0; exact hD0
          have := (mul_eq_zero.1 this).resolve_right (hLne j hj)
          simpa [hδ, sub_eq_zero] using this
        · rw [he j hj hje, hfe]
      intro j hj
      simp only [gIn, hnc, if_false, add_zero, hlam j (by omega), eval_mul]
      split_ifs with hjS
      · rw [hyS j hjS]
      · rw [hL0 j hj hjS, mul_zero]
    · have heS : e ∈ S := by by_contra h'; exact hD0 (by rw [hD, if_neg h'])
      have hs0ne : syn0 N ℓ S y ≠ 0 := hs0D ▸ hD0
      have hidx : errIdx N ℓ S y = e := by
        rw [errIdx, hs1D, hs0D, show D * point e * D⁻¹ = point e by field_simp]
        apply decode_point
        exact (pt_lt64 ℓ hℓ64 (hSn e heS))
      have hcorr : ∀ j, corrAt N ℓ S y j ↔ j = e := fun j =>
        ⟨fun hc => hc.2.2.symm.trans hidx, fun hje => ⟨hs0ne, hidx ▸ hSn e heS, hidx.trans hje.symm⟩⟩
      intro j hj
      simp only [gIn, hlam j (by omega), eval_mul]
      by_cases hje : j = e
      · subst hje
        rw [if_pos heS, if_pos ((hcorr j).2 rfl), hs0D, hD, if_pos heS]
        simp only [hδ]
        linear_combination (y j - f.eval (point j)) * L.eval (point j) * two_eq_zero_K
      · rw [if_neg (fun hc => hje ((hcorr j).1 hc)), add_zero]
        split_ifs with hjS
        · rw [he j hjS hje, hfe]
        · rw [hL0 j hj hjS, mul_zero]
  -- `deg (f·Λ) < 2^ℓ`
  have hgdeg : (f * L).degree < (2 ^ ℓ : ℕ) := by
    rcases eq_or_ne f 0 with hf0 | hf0
    · rw [hf0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    have hLm : L.Monic := monic_prod_of_monic _ _ fun j _ => by split_ifs <;> simp [monic_X_sub_C]
    rw [degree_eq_natDegree (mul_ne_zero hf0 hLm.ne_zero), natDegree_mul hf0 hLm.ne_zero,
      natDegree_lamPoly S ℓ hSn, hT]
    have := (natDegree_lt_iff_degree_lt hf0).2 hfdeg
    exact_mod_cast (by omega : f.natDegree + (2 ^ ℓ - (k + 2)) < 2 ^ ℓ)
  have hge : ∀ i < 2 ^ (ℓ + 1), gEval N ℓ S y i = (f * L).eval (point i) :=
    extend_eval hN hN64 _ hgdeg _ hg
  have hfc : ∀ j < 2 ^ ℓ, fCos N ℓ S y (2 ^ ℓ + j) = f.eval (point (2 ^ ℓ + j)) := fun j hj => by
    have hne : L.eval (point (2 ^ ℓ + j)) ≠ 0 :=
      lamPoly_eval_ne S ℓ hℓ64 (by omega) (Or.inr (by omega))
    rw [fCos, if_neg (by omega), hge _ (by omega), hlam _ (by omega), eval_mul, mul_assoc,
      mul_inv_cancel₀ hne, mul_one]
  have hfc0 : ∀ j < 2 ^ ℓ, fCos N ℓ S y j = 0 := fun j hj => by rw [fCos, if_pos hj]
  intro x hx
  rw [fd1, bflyRun_eq point N 0 (ℓ + 1) _ (by omega)]
  simp only [coeffsAt]
  rw [if_neg (by omega), Nat.add_sub_cancel_left, coeffsAt_zero N ℓ 0 _ hfc0 x hx, sub_zero, Nat.zero_add,
    coeffsAt_congr N ℓ (2 ^ ℓ) _ (fun j => f.eval (point (2 ^ ℓ + j))) (fun j hj => hfc j hj) x hx]
  exact coset_coeffs hN hN64 (by omega) c hx

/-- Non-vacuity with a nonzero message and a real error: the constant message `1` (`k = 1`) on
`S = [0, 1, 2]`, with the value at position `2` wrong. -/
theorem oneErr_example1 :
    OneErr 2 1 [0, 1, 2] (fun j => if j = 2 then 0 else 1) (fun _ => 1) := by
  refine ⟨by decide, rfl, by decide, 2, fun j hj hj2 => ?_⟩
  simp [encN, novelX, bitProd, bitSel, hj2]

/-- `FD1` corrects that error: the decoded message is `1`. -/
theorem fd1_example1 : fd1 3 2 [0, 1, 2] (fun j => if j = 2 then 0 else 1) 0 = 1 := by
  rw [fd1_correct (k := 1) (c := fun _ => 1) (by norm_num) (by norm_num) oneErr_example1 0 (by norm_num)]
  rfl

end Lvm6.Subfield32.FD

end ScopeSubfield32FDCorrect
end BroadPackedBundle0111

section BroadPackedBundle0111Part1
section ScopeLvm6FDIR
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the decoder as an `XIR` program of season 1's extractor language.
-- New; it calls season 1's NTT programs `wtabNIR`, `bflyNIR`, `fwdNIR` (`LvmMPXNtt`) unchanged.


/-!
# `FD1` as an extractor program

Two programs, so that the extractor builds `Λ` once per fold round and decodes every lane of the
round against it:

* `lamIR N ℓ m B`: the basis table, the leaves, the `ℓ` tree levels and `Λ⁻¹` on the coset
  (`LamOk` afterwards: the state `laneIR` needs);
* `laneIR N ℓ m B`: one lane: the syndromes, the correction, the `f·Λ` step; the message's
  `2^ℓ` coefficients are left at `outA B ℓ`.

All loops are `loopK` with constant counts, so the cost is a constant (`Lvm6FDCost`).

## Layout (base `B`, `n = 2^ℓ`)

| region | address | words |
|---|---|---|
| basis table (`N × N`, `N ≤ 64`) | `tbA B = B` | `4096` |
| `S` (one position per word) | `sA B` | `n` |
| the lane's values `y` (by position) | `yA B ℓ` | `n` |
| lane workspace; the output is its high half `outA` | `gA B ℓ` | `2n` |
| the tree, then `Λ` on `ptK [0, 2n)` | `tA B ℓ` | `2n` |
| `Λ⁻¹` on the coset | `iA B ℓ` | `n` |
| two child workspaces | `xA B ℓ`, `wA B ℓ` | `2n` each |

`laneIR` writes only `[gA, gA + 2n)` of the heap; `lamIR` leaves `[sA, tA)` (that is `S`, `y` and
the lane workspace) alone.

## Registers

`190 … 207` (`z*`). Season 1's NTT programs write only registers below `187` (`bflyNIR_nw_hi`);
the field blocks use the scratch `5 … 11`.
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

/-! ## Layout -/

/-- The basis table. -/ def tbA (B : ℕ) : ℕ := B
/-- The positions `S`. -/ def sA (B : ℕ) : ℕ := B + 4096
/-- The lane's values. -/ def yA (B ℓ : ℕ) : ℕ := B + 4096 + 2 ^ ℓ
/-- The lane workspace. -/ def gA (B ℓ : ℕ) : ℕ := B + 4096 + 2 * 2 ^ ℓ
/-- The output: the lane workspace's high half. -/ def outA (B ℓ : ℕ) : ℕ := B + 4096 + 3 * 2 ^ ℓ
/-- The tree and `Λ`. -/ def tA (B ℓ : ℕ) : ℕ := B + 4096 + 4 * 2 ^ ℓ
/-- `Λ⁻¹` on the coset. -/ def iA (B ℓ : ℕ) : ℕ := B + 4096 + 6 * 2 ^ ℓ
/-- Child workspace `X`. -/ def xA (B ℓ : ℕ) : ℕ := B + 4096 + 7 * 2 ^ ℓ
/-- Child workspace `W`. -/ def wA (B ℓ : ℕ) : ℕ := B + 4096 + 9 * 2 ^ ℓ
/-- The end of the layout. -/ def fdEnd (B ℓ : ℕ) : ℕ := B + 4096 + 11 * 2 ^ ℓ

/-! ## Registers -/

/-- Index. -/ def zI : ℕ := 190
/-- Address. -/ def zA : ℕ := 191
/-- Address. -/ def zB : ℕ := 192
/-- Address. -/ def zC : ℕ := 193
/-- Scratch. -/ def zT : ℕ := 194
/-- Value. -/ def zU : ℕ := 195
/-- Value. -/ def zV : ℕ := 196
/-- Value. -/ def zW : ℕ := 197
/-- `s₀`. -/ def zS0 : ℕ := 198
/-- `s₁`. -/ def zS1 : ℕ := 199
/-- Parent address. -/ def zP : ℕ := 200
/-- Outer loop counter. -/ def zC1 : ℕ := 201
/-- Outer loop count. -/ def zN1 : ℕ := 202
/-- Inner loop counter. -/ def zC2 : ℕ := 203
/-- Inner loop count. -/ def zN2 : ℕ := 204
/-- A constant. -/ def zK : ℕ := 205
/-- Scratch. -/ def zD : ℕ := 206
/-- Address. -/ def zE : ℕ := 207

/-! ## `lamIR` -/

/-- Leaf `j`: `T[2j] := j`, `T[2j+1] := j xor 1` (the values of `X − ptK j` at `0`, `1`). -/
def leafBody : XIR :=
  .seq (.store zA zI) (.seq (.blk [.op .xor zT zI cOne, .op .add zB zA cOne])
    (.seq (.store zB zT) (.blk [.op .add zI zI cOne, .op .add zA zA cOne, .op .add zA zA cOne])))

/-- The `2^ℓ` leaves. -/
def leavesIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zI 0, .const zA (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) leafBody)

/-- Dummy leaf `S[i]`: `T[2j] := 1`, `T[2j+1] := 1`. -/
def dummyBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.op .add zA zI zI, .const zD (toWord (tA B ℓ)), .op .add zA zA zD,
    .op .add zB zA cOne]) (.seq (.store zA cOne) (.seq (.store zB cOne) (.blk [.op .add zC zC cOne]))))

/-- The `m` dummy leaves. -/
def dummiesIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zN1 (toWord m)]) (.loopK zC1 zN1 (toWord m) (dummyBody ℓ B))

/-- Copy one entry of each child of size `c` into the workspaces and zero the entry `c` on. -/
def copyBody (c : ℕ) : XIR :=
  .seq (.load zU zA) (.seq (.store zC zU) (.seq (.load zU zB) (.seq (.store zE zU)
    (.seq (.blk [.const zV 0, .const zD (toWord c), .op .add zT zC zD]) (.seq (.store zT zV)
      (.seq (.blk [.op .add zT zE zD]) (.seq (.store zT zV)
        (.blk [.op .add zA zA cOne, .op .add zB zB cOne, .op .add zC zC cOne, .op .add zE zE cOne]))))))))

/-- One entry of the parent: `T[p + i] := X[i] · W[i]`. -/
def prodBody : XIR :=
  .seq (.load zU zC) (.seq (.load zV zE) (.seq (mulK zW zU zV) (.seq (.store zA zW)
    (.blk [.op .add zA zA cOne, .op .add zC zC cOne, .op .add zE zE cOne]))))

/-- One parent of level `h` at `zP`: copy and pad both children, extend them (inverse NTT of size
`2^(h+1)`, forward NTT of size `2^(h+2)`), multiply. -/
def parentBody (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.op .or zA zP zP, .const zD (toWord (2 ^ (h + 1))), .op .add zB zP zD,
      .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ))]) (.seq (bflyNIR N (h + 1) (tbA B))
    (.seq (fwdNIR N (h + 2) (tbA B)) (.seq (.blk [.const rA0 (toWord (wA B ℓ))])
    (.seq (bflyNIR N (h + 1) (tbA B)) (.seq (fwdNIR N (h + 2) (tbA B))
    (.seq (.blk [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))), .op .add zP zP zD]))))))))))

/-- **Tree level** `h`: its `2^(ℓ−h−1)` parents. -/
def tLevelIR (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBody N ℓ B h))

/-- Tree levels `0 … h − 1`. -/
def treeIR (N ℓ B : ℕ) : ℕ → XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIR N ℓ B h) (tLevelIR N ℓ B h)

/-- `Λ⁻¹` at coset point `j`. -/
def invBody : XIR :=
  .seq (.load zU zA) (.seq (invK zW zU) (.seq (.store zB zW)
    (.blk [.op .add zA zA cOne, .op .add zB zB cOne])))

/-- `Λ⁻¹` on the coset. -/
def invsIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zA (toWord (tA B ℓ + 2 ^ ℓ)), .const zB (toWord (iA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) invBody)

/-- **`lamIR`**: the basis table, the leaves, the tree, `Λ⁻¹` on the coset. -/
def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIR N ℓ B ℓ) (invsIR ℓ B))))

/-! ## `laneIR` -/

/-- Zero one cell of the lane workspace. -/
def zeroBodyG : XIR := .seq (.store zA zV) (.blk [.op .add zA zA cOne])

/-- Zero the lane workspace. -/
def zeroGIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zA (toWord (gA B ℓ)), .const zV 0, .const zN1 (toWord (2 ^ (ℓ + 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ + 1))) zeroBodyG)

/-- Position `j = S[i]`: `G[j] := y_j Λ_j`, `s₀ += y_j Λ_j`, `s₁ += y_j Λ_j ptK j`. -/
def synBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.const zD (toWord (yA B ℓ)), .op .add zA zD zI,
    .const zD (toWord (tA B ℓ)), .op .add zB zD zI, .const zD (toWord (gA B ℓ)), .op .add zE zD zI])
    (.seq (.load zU zA) (.seq (.load zV zB) (.seq (mulK zW zU zV) (.seq (.store zE zW)
      (.seq (.blk [.op .xor zS0 zS0 zW]) (.seq (mulK zU zW zI)
        (.blk [.op .xor zS1 zS1 zU, .op .add zC zC cOne]))))))))

/-- The syndromes and `G` on `S`. -/
def synIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zS0 0, .const zS1 0, .const zN1 (toWord m)])
    (.loopK zC1 zN1 (toWord m) (synBody ℓ B))

/-- The correction: if `s₀ ≠ 0` and `idx = s₁/s₀ < n`, `G[idx] += s₀`. -/
def corrIR (ℓ B : ℕ) : XIR :=
  .ite zS0 (.seq (invK zW zS0) (.seq (mulK zU zS1 zW)
      (.seq (.blk [.const zK (toWord (2 ^ ℓ)), .op .ltu zT zU zK])
        (.ite zT (.seq (.blk [.const zD (toWord (gA B ℓ)), .op .add zA zD zU])
            (.seq (.load zV zA) (.seq (.blk [.op .xor zV zV zS0]) (.store zA zV))))
          (.blk [])))))
    (.blk [])

/-- Coset point `j`: `G[j] := 0`, `G[n + j] := G[n + j] · Λ⁻¹_j`. -/
def cosBody : XIR :=
  .seq (.store zA zV) (.seq (.load zU zB) (.seq (.load zW zC) (.seq (mulK zE zU zW) (.seq (.store zB zE)
    (.blk [.op .add zA zA cOne, .op .add zB zB cOne, .op .add zC zC cOne])))))

/-- `f` on the coset, `0` on `V`. -/
def cosIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zA (toWord (gA B ℓ)), .const zB (toWord (outA B ℓ)), .const zC (toWord (iA B ℓ)),
      .const zV 0, .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) cosBody)

/-- **`laneIR`**: one lane, the message's coefficients at `outA B ℓ`. -/
def laneIR (N ℓ m B : ℕ) : XIR :=
  .seq (zeroGIR ℓ B) (.seq (synIR ℓ m B) (.seq (corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B)) (.seq (fwdNIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (bflyNIR N (ℓ + 1) (tbA B)))))))))

/-- One decoding: `lamIR`, then `laneIR`. -/
def fd1IR (N ℓ m B : ℕ) : XIR := .seq (lamIR N ℓ m B) (laneIR N ℓ m B)

/-! ## The state after `lamIR` -/

/-- **`LamOk`**: the basis table, `S`, `Λ` on `ptK [0, 2^(ℓ+1))` and `Λ⁻¹` on the coset are in
place: the state `laneIR` decodes from. -/
def LamOk (N ℓ B : ℕ) (S : List ℕ) (M : Mem) : Prop :=
  (∀ v < N, ∀ i < N, rdK M (tbA B + N * v + i) = (wRow ptK N v).getD i 0) ∧
  (∀ i < S.length, rd M (sA B + i) = toWord (S.getD i 0)) ∧
  (∀ i < 2 ^ (ℓ + 1), rdK M (tA B ℓ + i) = lam N S ℓ i) ∧
  (∀ j < 2 ^ ℓ, rdK M (iA B ℓ + j) = (lam N S ℓ (2 ^ ℓ + j))⁻¹)

end Lvm6.FD

end ScopeLvm6FDIR

section ScopeLvm6FDSemBase
-- lvm6 X1 (BLUEPRINT §3 `FD1`): proof helpers for the semantics of the decoder programs. New.


/-!
# Semantics of `FD1`'s programs: helpers

* `fwdNIR_nw_hi`, `wtabNIR_nw_hi`: season 1's forward NTT and basis table write no register
  `≥ 187` (`bflyNIR_nw_hi` is season 1's);
* `wf_*`: the programs are well formed;
* **`loopK_gen`**: a counted loop by invariant, where the invariant ignores the loop's counter and
  the compiler's scratch (the entry and the decrement are dealt with once here);
* `store_hp`, `load_hp`, `blk_hp`: one heap store, one load, one register block, in the form the
  loop bodies use (heap frame plus the cells written).
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

attribute [local irreducible] entryK storeM

/-! ## Registers not written by season 1's programs -/

theorem fwdNIR_nw_hi (N ℓ tb : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (fwdNIR N ℓ tb) r := by
  intro hw
  simp only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, alphaNIR, alphaScanBit, farithIR,
    addK, mulK, mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false, false_or] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf] at hw
  omega

theorem bflyNIR_nw_hi (N ℓ tb : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (bflyNIR N ℓ tb) r := by
  intro hw
  simp only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, alphaNIR, alphaScanBit, arithIR, addK, mulK,
    mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false, false_or] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp] at hw
  omega

theorem nw_seq {p q : XIR} {r : ℕ} (hp : ¬ Writes p r) (hq : ¬ Writes q r) : ¬ Writes (.seq p q) r :=
  fun h => h.elim hp hq

theorem nw_loopK {c n : ℕ} {K : Word} {b : XIR} {r : ℕ} (hc : r ≠ c) (hT : r ≠ cTmp)
    (hb : ¬ Writes b r) : ¬ Writes (.loopK c n K b) r := fun h => by
  rcases h with h | h | h
  · exact hc h
  · exact hT h
  · exact hb h

theorem nw_blk {ps : List Prim} {r : ℕ} (h : ∀ p ∈ ps, p.dst ≠ r) : ¬ Writes (.blk ps) r :=
  fun ⟨p, hp, he⟩ => h p hp he

theorem nw_mulK {d a b r : ℕ} (hr : 9 ≤ r) (hd : r ≠ d) : ¬ Writes (mulK d a b) r :=
  fun ⟨p, hp, he⟩ => by rcases mulKC_dst d a b p hp with h | h <;> omega

theorem nw_invK {d a r : ℕ} (hr : 12 ≤ r) (hd : r ≠ d) : ¬ Writes (invK d a) r :=
  fun ⟨p, hp, he⟩ => by rcases invKC_dst d a p hp with h | h <;> omega

/-! ## Well formed -/

theorem wf_leavesIR (ℓ B : ℕ) : WF (leavesIR ℓ B) := by
  simp +decide [leavesIR, leafBody, WF, Writes, Prim.dst, zI, zA, zB, zT, zC1, zN1, cTmp, regs]

theorem wf_dummiesIR (ℓ m B : ℕ) : WF (dummiesIR ℓ m B) := by
  simp +decide [dummiesIR, dummyBody, WF, Writes, Prim.dst, zI, zA, zB, zC, zD, zC1, zN1, cTmp,
    regs]

theorem wf_copyBody (c : ℕ) : WF (copyBody c) := by
  simp +decide [copyBody, WF, Prim.dst, zU, zV, zD, zT, zA, zB, zC, zE, cTmp]

theorem wf_prodBody : WF prodBody := by
  simp +decide [prodBody, WF, Prim.dst, zU, zV, zA, zC, zE, cTmp, mulK_wf_iff]

theorem nw_copyBody (c : ℕ) {r : ℕ} (hr : 198 ≤ r) (hr' : r ≤ 205) : ¬ Writes (copyBody c) r := by
  simp only [copyBody]
  refine nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (fun h => ?_)
    (nw_seq (nw_blk ?_) (nw_seq (fun h => ?_) (nw_seq (nw_blk ?_) (nw_seq (fun h => ?_) (nw_blk ?_))))))))
  all_goals first
    | (simp only [Writes, zU, zV, zD, zT, zA, zB, zC, zE, cTmp] at h; omega)
    | (simp only [List.mem_cons, List.mem_nil_iff, or_false]
       rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst, zU, zV, zD, zT, zA, zB, zC, zE] <;> omega)

theorem nw_prodBody {r : ℕ} (hr : 198 ≤ r) (hr' : r ≤ 205) : ¬ Writes prodBody r := by
  simp only [prodBody]
  refine nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (nw_mulK (by omega) (by simp [zW]; omega))
    (nw_seq (fun h => ?_) (nw_blk ?_))))
  all_goals first
    | (simp only [Writes, zU, zV, zA, zC, zE, cTmp] at h; omega)
    | (simp only [List.mem_cons, List.mem_nil_iff, or_false]
       rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, zA, zC, zE] <;> omega)

theorem wf_parentBody (N ℓ B h : ℕ) : WF (parentBody N ℓ B h) := by
  refine ⟨?_, ⟨?_, ?_, nw_copyBody _ (by decide) (by decide), wf_copyBody _⟩, ?_, wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_,
    wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_, ⟨?_, ?_, nw_prodBody (by decide) (by decide), wf_prodBody⟩, ?_⟩ <;>
    simp +decide [WF, Prim.dst, zA, zD, zB, zC, zE, zN2, zC2, zP, rA0, cTmp, regs]

theorem nw_parentBody (N ℓ B h : ℕ) {r : ℕ} (hr : 201 ≤ r) (hr' : r ≤ 205) (h3 : r ≠ zC2) (h4 : r ≠ zN2)
    (h5 : r ≠ zP) : ¬ Writes (parentBody N ℓ B h) r := by
  have hT : r ≠ cTmp := by simp [cTmp]; omega
  simp only [parentBody]
  refine nw_seq (nw_blk ?_) (nw_seq (nw_loopK h3 hT (nw_copyBody _ (by omega) hr')) (nw_seq (nw_blk ?_)
    (nw_seq (bflyNIR_nw_hi N _ _ (by omega)) (nw_seq (fwdNIR_nw_hi N _ _ (by omega)) (nw_seq (nw_blk ?_)
    (nw_seq (bflyNIR_nw_hi N _ _ (by omega)) (nw_seq (fwdNIR_nw_hi N _ _ (by omega)) (nw_seq (nw_blk ?_)
    (nw_seq (nw_loopK h3 hT (nw_prodBody (by omega) hr')) (nw_blk ?_))))))))))
  all_goals simp only [List.mem_cons, List.mem_nil_iff, or_false]
  all_goals rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp_all [Prim.dst, zA, zD, zB, zC, zE, zN2, zP, rA0, zC2, cTmp] <;> omega

theorem wf_tLevelIR (N ℓ B h : ℕ) : WF (tLevelIR N ℓ B h) :=
  ⟨by simp +decide [WF, Prim.dst, zP, zN1], ⟨by decide, by decide,
    nw_parentBody N ℓ B h (by decide) (by decide) (by decide) (by decide) (by decide),
    wf_parentBody N ℓ B h⟩⟩

theorem wf_treeIR (N ℓ B : ℕ) : ∀ h, WF (treeIR N ℓ B h)
  | 0 => by simp [treeIR, WF]
  | h + 1 => ⟨wf_treeIR N ℓ B h, wf_tLevelIR N ℓ B h⟩

theorem wf_invsIR (ℓ B : ℕ) : WF (invsIR ℓ B) := by
  refine ⟨by simp +decide [WF, Prim.dst, zA, zB, zN1], ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩⟩
  · simp only [invBody]
    refine nw_seq (fun h => ?_) (nw_seq (nw_invK (by decide) (by decide)) (nw_seq (fun h => ?_) (nw_blk ?_)))
    · simp only [Writes, zU, zC1] at h; omega
    · simp only [Writes, cTmp, zC1] at h; omega
    · simp +decide [Prim.dst, zA, zB, zC1]
  · exact ⟨by simp [WF, zU], wf_invK _ _ (by decide), by simp [WF, zB, cTmp],
      by simp +decide [WF, Prim.dst, zA, zB]⟩

theorem wf_lamIR (N ℓ m B : ℕ) : WF (lamIR N ℓ m B) :=
  ⟨wf_wtabNIR N _, wf_leavesIR ℓ B, wf_dummiesIR ℓ m B, wf_treeIR N ℓ B ℓ, wf_invsIR ℓ B⟩

/-! ## A counted loop by invariant -/

/-- **`loopK_gen`**: an invariant `R` that ignores the counter `c` and the scratch `cTmp`, holds on
entry and is preserved by the body for `j < K`, holds after the loop; `Inv` and the memory size
are kept. -/
theorem loopK_gen (I : Array Word) (b : XIR) {c n K : ℕ} (s : St) (hM : Inv s.M) (hc : 4 < c)
    (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (R : ℕ → Mem → Prop)
    (hR : ∀ j (M M' : Mem), (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → R j M → R j M')
    (h0 : R 0 s.M)
    (hb : ∀ j (s' : St), j < K → Inv s'.M → s'.M.size = s.M.size → R j s'.M →
      Inv (semXIR I b s').M ∧ R (j + 1) (semXIR I b s').M) :
    R K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M ∧
      (semXIR I (.loopK c n (toWord K) b) s).M.size = s.M.size := by
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧ R j s'.M
  have h := loopK_run I b P s hM hc hcr hn hN hK ⟨inv_entryK hM hc, size_entryK .., hR 0 _ _
    (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)) h0⟩ (by
      rintro j s' hj ⟨i1, i2, i3⟩
      obtain ⟨b1, b2⟩ := hb j s' hj i1 i2 i3
      exact ⟨inv_decS b1 (by omega), by rw [size_decS, size_sem, i2],
        hR _ _ _ (fun i h1 _ => rd_decS (Ne.symm h1) _) b2⟩)
  exact ⟨h.2.2, h.1, h.2.1⟩

/-! ## One instruction -/

theorem semBlk (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl

/-- A block keeps every cell it does not name as a destination. -/
theorem rdBlk_nw (I : Array Word) (ps : List Prim) (s : St) {r : ℕ}
    (h : ∀ p ∈ ps, p.dst ≠ r) : rd (semXIR I (.blk ps) s).M r = rd s.M r :=
  rd_runPrims_of_not_writes h s.M

/-- A heap store `M[M[p]] := M[v]` at `x ≥ regs`, in frame form. -/
theorem store_hp (I : Array Word) (s : St) (hM : Inv s.M) {p v x : ℕ} (hpT : p ≠ cTmp)
    (hvT : v ≠ cTmp) (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x < 2 ^ 64)
    (hxs : x < s.M.size) :
    (∀ i, i ≠ cTmp → rd (semXIR I (.store p v) s).M i = if i = x then rd s.M v else rd s.M i) ∧
    Inv (semXIR I (.store p v) s).M := by
  obtain ⟨a1, a2, a3⟩ := store_sem I s hM hpT hvT hP hx hx2 hxs
  refine ⟨fun i hi => ?_, a3⟩
  split_ifs with h
  · subst h; exact a1
  · exact a2 i h hi

/-- A heap load `M[d] := M[M[p]]`, in frame form. -/
theorem load_hp (I : Array Word) (s : St) (hM : Inv s.M) {d p x : ℕ} (hd : 4 ≤ d)
    (hdr : d < regs) (hP : rd s.M p = toWord x) (hx2 : x < 2 ^ 64) :
    (∀ i, rd (semXIR I (.load d p) s).M i = if i = d then rd s.M x else rd s.M i) ∧
    Inv (semXIR I (.load d p) s).M := by
  obtain ⟨a1, a2, a3⟩ := load_sem I s hM hd hdr hP hx2
  refine ⟨fun i => ?_, a3⟩
  split_ifs with h
  · subst h; exact a1
  · exact a2 i h

end Lvm6.FD

end ScopeLvm6FDSemBase

section ScopeLvm6FDNw
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the registers the decoder programs write. New.


/-!
# Registers written by `lamIR` and `laneIR`

`nw_lamIR`, `nw_laneIR`: neither program names a register `r` with `208 ≤ r` or
`187 ≤ r < 190` as a destination (`Writes`), so the extractor can keep its own state (loop counters
over rounds and lanes, pointers) there across calls (`Lvm.X.frame`). The programs write the field
scratch `5 … 24`, `cTmp`, season 1's NTT registers `140 … 186` and the decoder's `190 … 207`.

`AllBelow b P`: every destination of `P` (loop counters and `cTmp` included) is below `b`
(`nw_of_allBelow`).
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

/-- Every cell `P` names as a destination is below `b`. -/
def AllBelow (b : ℕ) : XIR → Prop
  | .blk ps => ∀ p ∈ ps, p.dst < b
  | .load d _ => d < b
  | .store _ _ => cTmp < b
  | .input d _ => d < b
  | .out _ => True
  | .seq p q => AllBelow b p ∧ AllBelow b q
  | .ite _ p q => AllBelow b p ∧ AllBelow b q
  | .loopK c _ _ body => c < b ∧ cTmp < b ∧ AllBelow b body
  | .loopT c _ _ body => c < b ∧ AllBelow b body

theorem nw_of_allBelow {b r : ℕ} (hr : b ≤ r) : ∀ {P : XIR}, AllBelow b P → ¬ Writes P r
  | .blk _, h, ⟨p, hp, he⟩ => by have := h p hp; omega
  | .load .., h, he => by simp only [AllBelow] at h; simp only [Writes] at he; omega
  | .store .., h, he => by simp only [AllBelow] at h; simp only [Writes] at he; omega
  | .input .., h, he => by simp only [AllBelow] at h; simp only [Writes] at he; omega
  | .out _, _, he => he
  | .seq _ _, h, he => he.elim (nw_of_allBelow hr h.1) (nw_of_allBelow hr h.2)
  | .ite _ _ _, h, he => he.elim (nw_of_allBelow hr h.1) (nw_of_allBelow hr h.2)
  | .loopK .., h, he => by
    rcases he with he | he | he
    · have := h.1; omega
    · have := h.2.1; omega
    · exact nw_of_allBelow hr h.2.2 he
  | .loopT .., h, he => by
    rcases he with he | he
    · have := h.1; omega
    · exact nw_of_allBelow hr h.2 he

theorem allBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ {P : XIR}, AllBelow b P → AllBelow b' P
  | .blk _, h => fun p hp => by have := h p hp; omega
  | .load .., h => by simp only [AllBelow] at *; omega
  | .store .., h => by simp only [AllBelow] at *; omega
  | .input .., h => by simp only [AllBelow] at *; omega
  | .out _, _ => trivial
  | .seq _ _, h => ⟨allBelow_mono hb h.1, allBelow_mono hb h.2⟩
  | .ite _ _ _, h => ⟨allBelow_mono hb h.1, allBelow_mono hb h.2⟩
  | .loopK .., h => ⟨by have := h.1; omega, by have := h.2.1; omega, allBelow_mono hb h.2.2⟩
  | .loopT .., h => ⟨by have := h.1; omega, allBelow_mono hb h.2⟩

theorem allBelow_mulK_iff {b d a b' : ℕ} (hb : 9 ≤ b) (hd : d < b) : AllBelow b (mulK d a b') ↔ True :=
  iff_true_intro fun p hp => by rcases mulKC_dst d a b' p hp with h | h <;> omega

theorem allBelow_invK_iff {b d a : ℕ} (hb : 12 ≤ b) (hd : d < b) : AllBelow b (invK d a) ↔ True :=
  iff_true_intro fun p hp => by rcases invKC_dst d a p hp with h | h <;> omega

theorem allBelow_wtabNIR (N tb : ℕ) : AllBelow 187 (wtabNIR N tb) := by
  simp (disch := decide) only [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rTr, rLv, rN3, rC3, uI, rTa, rN2, rC2, fG, fU, fW, fH,
    fAl, fN, uT1, rAH, cTmp]
  decide

theorem allBelow_bflyNIR (N ℓ tb : ℕ) : AllBelow 187 (bflyNIR N ℓ tb) := by
  simp (disch := decide) only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, alphaNIR, alphaScanBit, arithIR, addK,
    AllBelow, allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs,
    rAL, rAH, rA0, rBit, uI, rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp]
  decide

theorem allBelow_fwdNIR (N ℓ tb : ℕ) : AllBelow 187 (fwdNIR N ℓ tb) := by
  simp (disch := decide) only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, alphaNIR, alphaScanBit, farithIR,
    addK, AllBelow, allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, Prim.dst, rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX,
    uT2, rBs, rAL, rAH, rA0, rBit, uI, rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf]
  decide

theorem allBelow_treeIR (N ℓ B : ℕ) : ∀ h, AllBelow 208 (treeIR N ℓ B h)
  | 0 => fun p hp => by simp at hp
  | h + 1 => by
    refine ⟨allBelow_treeIR N ℓ B h, ?_⟩
    simp (disch := decide) only [tLevelIR, parentBody, copyBody, prodBody, AllBelow,
      allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, zC, zD, zE, zT, zU, zV, zW, zP, zC1, zN1, zC2,
      zN2, rA0, cTmp]
    have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N (h + 1) (tbA B))
    have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR N (h + 2) (tbA B))
    simp only [b1, f1, and_true, true_and]
    decide

theorem allBelow_lamIR (N ℓ m B : ℕ) : AllBelow 208 (lamIR N ℓ m B) := by
  refine ⟨allBelow_mono (by decide) (allBelow_wtabNIR N _), ?_, ?_, allBelow_treeIR N ℓ B ℓ, ?_⟩
  all_goals simp (disch := decide) only [leavesIR, leafBody, dummiesIR, dummyBody, invsIR, invBody, AllBelow,
    allBelow_invK_iff (show 12 ≤ 208 by decide),
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, zC,
    zD, zT, zU, zW, zI, zC1, zN1, cTmp]
  all_goals decide

theorem allBelow_laneIR (N ℓ m B : ℕ) : AllBelow 208 (laneIR N ℓ m B) := by
  have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N ℓ (tbA B))
  have b2 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N (ℓ + 1) (tbA B))
  have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR N (ℓ + 1) (tbA B))
  simp (disch := decide) only [laneIR, zeroGIR, zeroBodyG, synIR, synBody, corrIR, cosIR, cosBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, b1, b2, f1, and_true, false_implies, implies_true, true_and, zA, zB, zC, zD, zE,
    zT, zU, zV, zW, zI, zK, zS0, zS1, zC1, zN1, rA0, cTmp]
  decide

/-- **`lamIR` writes no register `≥ 208`.** -/
theorem nw_lamIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (lamIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_lamIR N ℓ m B)

/-- **`laneIR` writes no register `≥ 208`.** -/
theorem nw_laneIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (laneIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_laneIR N ℓ m B)

end Lvm6.FD

end ScopeLvm6FDNw

section ScopeSubfield32Machine




set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm6.FD

/-- Apply one elementary binary change of coordinates, using registers 7–8 as workspace. -/
def shearCode (r : Nat) (g : Shear) : List Prim :=
  [.const 7 (toWord g.bit), .op .shr 8 r 7, .op .and 8 8 cOne,
   .const 7 (toWord g.targets), .op .mul 8 8 7, .op .xor r r 8]

def basisCode (r : Nat) : List Shear → XIR
  | [] => .blk []
  | g :: gs => .seq (.blk (shearCode r g)) (basisCode r gs)

theorem shear_word (g : Shear) (hk : g.bit < 64) (n : Nat) (hn : n < 2^64) :
    XOp.xor.eval (toWord n) (XOp.mul.eval
      (XOp.and.eval (XOp.shr.eval (toWord n) (toWord g.bit)) 1)
      (toWord g.targets)) = toWord (g.run n) := by
  rw [shr_toWord hn hk, and_one_toWord ((Nat.div_le_self _ _).trans_lt hn), bit_eq]
  cases h : n.testBit g.bit <;> simp [h, Shear.run, XOp.eval, toWord, BitVec.ofNat_xor]

theorem shear_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (g : Shear) (hk : g.bit < 64)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (.blk (shearCode r g)) s).M r = toWord (g.run (rd s.M r).toNat) := by
  have hz : 256 ≤ s.M.size := hM.1
  have hc : rd s.M 0 = 1 := hM.2 0 (by decide)
  have hr0 : r ≠ cOne := by simp only [cOne]; omega
  have h7 : (7 : Nat) ≠ cOne := by decide
  have h8 : (8 : Nat) ≠ cOne := by decide
  rw [semBlk]
  simp (disch := first | decide | (try simp only [size_set]); omega) only
    [shearCode, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, hc, cOne]
  simpa only [toWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] using shear_word g hk (rd s.M r).toNat (rd s.M r).isLt

theorem shear_wf (r : Nat) (hr : 8 < r) (g : Shear) : WF (.blk (shearCode r g)) := by
  simp [WF, shearCode, Prim.dst]; omega

theorem basis_wf (r : Nat) (hr : 8 < r) : ∀ gs, WF (basisCode r gs)
  | [] => by simp [basisCode, WF]
  | g::gs => ⟨shear_wf r hr g, basis_wf r hr gs⟩

theorem basis_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (gs : List Shear)
    (hgs : ∀ g ∈ gs, g.Good ∧ g.bit < 64) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M r = toWord (change gs (rd s.M r).toNat) := by
  induction gs generalizing s with
  | nil => simp [basisCode, change, semBlk, runPrims, toWord]
  | cons g gs ih =>
    rw [basisCode, semXIR_seq, ih (fun h hh => hgs h (by simp [hh]))
      _ (inv_sem I (shear_wf r hr g) hM), shear_sem r hr hr' g (hgs g (by simp)).2 I s hM,
      toNat_toWord ((g.bounded (hgs g (by simp)).1) (rd s.M r).isLt)]
    rfl

theorem basis_no_write (r q : Nat) (hr : q ≠ r) (h1 : q ≠ 7) (h2 : q ≠ 8) :
    ∀ gs, ¬ Writes (basisCode r gs) q
  | [] => by simp [basisCode, Writes]
  | g::gs => by
    simp [basisCode, Writes, shearCode, Prim.dst, hr.symm, h1.symm, h2.symm,
      hr, h1, h2, basis_no_write r q hr h1 h2 gs]

theorem basis_cost (r t : Nat) : ∀ gs, cost (basisCode r gs) t = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, cost, shearCode, blkSteps, basis_cost r t gs]; omega

theorem basis_size (r : Nat) : ∀ gs, sizeIR (basisCode r gs) = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, sizeIR, shearCode, blkSteps, basis_size r gs]; omega


theorem basis_low (r : Nat) (hr : r < regs) : ∀ gs, Lo (basisCode r gs)
  | [] => by simp [basisCode, Lo]
  | g::gs => by simp [basisCode, Lo, shearCode, Prim.dst, regs, basis_low r hr gs]; exact hr

theorem basis_get (r q : Nat) (hr : 8 < r) (hq : q < regs) (hqr : q ≠ r) (h1 : q ≠ 7)
    (h2 : q ≠ 8) (gs : List Shear) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M q = rd s.M q :=
  frame I _ s (basis_wf r hr gs) hM q hq (basis_no_write r q hqr h1 h2 gs)

theorem gates_bounded : ∀ g ∈ gates, g.Good ∧ g.bit < 64 := by
  have e : gates.all (fun g => decide (g.bit < 64)) = true := by decide
  exact fun g hg => ⟨gates_good g hg, of_decide_eq_true (List.all_eq_true.mp e g hg)⟩

end Lvm6.Subfield32.Machine

end ScopeSubfield32Machine
end BroadPackedBundle0111Part1

section BroadLvm6FDCost
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the exact cost of the decoder programs. New.


/-!
# The cost of `FD1`

`fd1_cost`: the syntactic cost (`Lvm.X.cost`, an upper bound on the machine steps by season 1's
`steps_le_cost`, here exact on every run because every loop is a constant-count `loopK`) of
`lamIR N ℓ m B` and `laneIR N ℓ m B` is the closed form `lamCost N ℓ m`, `laneCost N ℓ m`.

`fd1_fuel0`: at level 0 (`n = 2^21`, table `N = 22`, `|S| ≤ 2^21`) six rounds of `lamIR` and
130 `K`-lane decodings (62 `E`-lanes and the 6 window lanes, review RV1 §2) cost at most `2^46`
steps (`≈ 2^43.48`), half of the declared fuel's constant `2^47`.

Plumbing for the extractor's `Computes` proof: `wf_lamIR`, `wf_laneIR`, `noLoopT_*`, `outs_*`.
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

/-! ## The closed forms -/

/-- Season 1's inverse NTT cost (`cost_bflyNIR`). -/
def bflyC (N ℓ : ℕ) : ℕ := 14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 23)
/-- Season 1's forward NTT cost (`cost_fwdNIR`). -/
def fwdC (N ℓ : ℕ) : ℕ := 14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 27)
/-- Season 1's basis table cost (`cost_wtabNIR`). -/
def wtabC (N : ℕ) : ℕ := 29 + 13 * N + (N - 1) * (1077 + 45 * N)

/-- One parent of tree level `h`. -/
def parentC (N h : ℕ) : ℕ :=
  49 + 42 * 2 ^ (h + 1) + 31 * 2 ^ (h + 2) + 2 * bflyC N (h + 1) + 2 * fwdC N (h + 2)
/-- Tree level `h`. -/
def levelC (N ℓ h : ℕ) : ℕ := 12 + 2 ^ (ℓ - h - 1) * (parentC N h + 3)
/-- Tree levels `0 … h − 1`. -/
def treeC (N ℓ : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => treeC N ℓ h + levelC N ℓ h + 1
/-- **The cost of `lamIR N ℓ m B`.** -/
def lamCost (N ℓ m : ℕ) : ℕ :=
  wtabC N + (14 + 22 * 2 ^ ℓ) + (12 + 24 * m) + treeC N ℓ ℓ + (14 + 1047 * 2 ^ ℓ) + 4
/-- **The cost of `laneIR N ℓ m B`.** -/
def laneCost (N ℓ m : ℕ) : ℕ :=
  1124 + 54 * 2 ^ ℓ + 59 * m + bflyC N ℓ + fwdC N (ℓ + 1) + bflyC N (ℓ + 1)

/-! ## Proof helpers: the bodies -/

section
variable (t : ℕ)

private theorem c_leafBody : cost leafBody t = 19 := by
  simp [leafBody, cost, blkSteps]
private theorem c_dummyBody (ℓ B : ℕ) : cost (dummyBody ℓ B) t = 21 := by
  simp [dummyBody, cost, blkSteps]
private theorem c_copyBody (c : ℕ) : cost (copyBody c) t = 39 := by
  simp [copyBody, cost, blkSteps]
private theorem c_prodBody : cost prodBody t = 28 := by
  simp [prodBody, cost, blkSteps]
private theorem c_invBody : cost invBody t = 1044 := by
  simp [invBody, cost, blkSteps]
private theorem c_zeroBodyG : cost zeroBodyG t = 6 := by
  simp [zeroBodyG, cost, blkSteps]
private theorem c_synBody (ℓ B : ℕ) : cost (synBody ℓ B) t = 56 := by
  simp [synBody, cost, blkSteps]
private theorem c_corrIR (ℓ B : ℕ) : cost (corrIR ℓ B) t = 1066 := by
  simp [corrIR, cost, blkSteps]
private theorem c_cosBody : cost cosBody t = 33 := by
  simp [cosBody, cost, blkSteps]

private theorem pow_lt64 {a : ℕ} (h : a < 64) : 2 ^ a < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by norm_num) h

private theorem c_level (N ℓ B h : ℕ) (hN : N ≤ 63) (hh : h + 2 ≤ N) (hℓ : ℓ ≤ 63) :
    cost (tLevelIR N ℓ B h) t = levelC N ℓ h := by
  simp only [tLevelIR, parentBody, cost, blkSteps, List.length_cons, List.length_nil,
    c_copyBody, c_prodBody,
    cost_bflyNIR N (h + 1) _ t (by omega) (pow_lt64 (by omega)) (by omega),
    cost_fwdNIR N (h + 2) _ t (by omega) (pow_lt64 (by omega)) (by omega),
    toNat_toWord (pow_lt64 (show h + 1 < 64 by omega)), toNat_toWord (pow_lt64 (show h + 2 < 64 by omega)),
    toNat_toWord (pow_lt64 (show ℓ - h - 1 < 64 by omega)), levelC, parentC, bflyC, fwdC]
  norm_num
  ring

private theorem c_tree (N ℓ B : ℕ) (hN : N ≤ 63) (hℓ : ℓ + 1 ≤ N) :
    ∀ h ≤ ℓ, cost (treeIR N ℓ B h) t = treeC N ℓ h
  | 0, _ => rfl
  | h + 1, hh => by
    simp only [treeIR, cost, treeC, c_tree N ℓ B hN hℓ h (by omega), c_level t N ℓ B h hN (by omega) (by omega)]
end

/-! ## Exact cost -/

/-- **`fd1_cost`**: the exact cost of `lamIR` and of `laneIR`. -/
theorem fd1_cost (N ℓ m B t : ℕ) (hN : ℓ + 1 ≤ N) (hN63 : N ≤ 63) (hm : m < 2 ^ 64) :
    cost (lamIR N ℓ m B) t = lamCost N ℓ m ∧ cost (laneIR N ℓ m B) t = laneCost N ℓ m := by
  have h1 : 2 ^ ℓ < 2 ^ 64 := pow_lt64 (by omega)
  have h2 : 2 ^ (ℓ + 1) < 2 ^ 64 := pow_lt64 (by omega)
  constructor
  · simp only [lamIR, leavesIR, dummiesIR, invsIR, cost, blkSteps, List.length_cons, List.length_nil,
      c_leafBody, c_dummyBody, c_invBody, c_tree t N ℓ B hN63 hN ℓ le_rfl, cost_wtabNIR N _ t (by omega),
      toNat_toWord h1, toNat_toWord hm, lamCost, wtabC]
    norm_num
    ring
  · simp only [laneIR, zeroGIR, synIR, cosIR, cost, blkSteps, List.length_cons, List.length_nil,
      c_zeroBodyG, c_synBody, c_corrIR, c_cosBody,
      cost_bflyNIR N ℓ _ t (by omega) (pow_lt64 (by omega)) (by omega),
      cost_fwdNIR N (ℓ + 1) _ t (by omega) (pow_lt64 (by omega)) (by omega),
      cost_bflyNIR N (ℓ + 1) _ t (by omega) (pow_lt64 (by omega)) (by omega),
      toNat_toWord h1, toNat_toWord h2, toNat_toWord hm, laneCost, bflyC, fwdC]
    norm_num
    ring

/-- **`fd1_fuel0`**: level 0's six trees and 130 lane decodings fit `2^46` steps. -/
theorem fd1_fuel0 (m : ℕ) (hm : m ≤ 2 ^ 21) : 6 * lamCost 22 21 m + 130 * laneCost 22 21 m ≤ 2 ^ 46 := by
  simp only [lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num
  omega

theorem lamCost_mono {N ℓ m m' : ℕ} (h : m ≤ m') : lamCost N ℓ m ≤ lamCost N ℓ m' := by
  simp only [lamCost]; omega

theorem laneCost_mono {N ℓ m m' : ℕ} (h : m ≤ m') : laneCost N ℓ m ≤ laneCost N ℓ m' := by
  simp only [laneCost]; omega

/-! ## Plumbing: well formed, no tape loop, no output -/

theorem noLoopT_parentBody (N ℓ B h : ℕ) : NoLoopT (parentBody N ℓ B h) := by
  simp [parentBody, copyBody, prodBody, mulK, NoLoopT, noLoopT_bflyNIR, noLoopT_fwdNIR]

theorem noLoopT_treeIR (N ℓ B : ℕ) : ∀ h, NoLoopT (treeIR N ℓ B h)
  | 0 => trivial
  | h + 1 => ⟨noLoopT_treeIR N ℓ B h, trivial, noLoopT_parentBody N ℓ B h⟩

theorem noLoopT_lamIR (N ℓ m B : ℕ) : NoLoopT (lamIR N ℓ m B) :=
  ⟨noLoopT_wtabNIR N _, by simp [leavesIR, leafBody, NoLoopT],
    by simp [dummiesIR, dummyBody, NoLoopT], noLoopT_treeIR N ℓ B ℓ,
    by simp [invsIR, invBody, invK, NoLoopT]⟩

theorem noLoopT_laneIR (N ℓ m B : ℕ) : NoLoopT (laneIR N ℓ m B) := by
  simp [laneIR, zeroGIR, zeroBodyG, synIR, synBody, corrIR, cosIR, cosBody, mulK, invK, NoLoopT,
    noLoopT_bflyNIR, noLoopT_fwdNIR]

theorem outs_treeIR (N ℓ B t : ℕ) : ∀ h, outs (treeIR N ℓ B h) t = 0
  | 0 => rfl
  | h + 1 => by
    simp [treeIR, outs, outs_treeIR N ℓ B t h, tLevelIR, parentBody, copyBody, prodBody, mulK,
      outs_bflyNIR, outs_fwdNIR]

theorem outs_lamIR (N ℓ m B t : ℕ) : outs (lamIR N ℓ m B) t = 0 := by
  simp [lamIR, outs, outs_wtabNIR, outs_treeIR, leavesIR, leafBody, dummiesIR, dummyBody, invsIR,
    invBody, invK]

theorem outs_laneIR (N ℓ m B t : ℕ) : outs (laneIR N ℓ m B) t = 0 := by
  simp [laneIR, outs, zeroGIR, zeroBodyG, synIR, synBody, corrIR, cosIR, cosBody, mulK, invK,
    outs_bflyNIR, outs_fwdNIR]

end Lvm6.FD
end BroadLvm6FDCost
