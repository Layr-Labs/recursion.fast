import PackedBundle0095Part2
import LvmWhirWeights
import LvmSpecRulesLeaves
import LvmVCore
import PackedBundle0078Part1

section ScopeLvmWireKernel
-- New for lvm2 (WP T-K): the tape's wiring kernels `ι`, `MS` and the threshold sum, their verifier
-- evaluators (automata over the bits) and the multilinear-extension lemmas (BLUEPRINT2 §1.2 T3,
-- "Closed forms"). Pattern: v1's `LvmShift` (adapted from flock-recursive `FRShift.lean`).


-- (GOLF2: 16 declarations that `certified` does not use moved verbatim to `LvmE2QNodeChkGOff`, outside its import closure.)

/-!
# The wiring kernels

The tape's GKR ends at the input claim `C_in = Σ_i ι(i)·⟨ω, in(i)⟩` with

* `iota ρ μ i = eq(ρ, i ≫ 4)·μ[i & 15]` (`ρ` the last pack point, `μ` the sixteen slot weights;
  `μ` is not a tensor, so the low four bits of `i` are one digit of sixteen values).

The wiring sumcheck (T3) needs three closed forms, generic in a row offset `base` (a multiple of
`2^w`) and a width `w ≥ 4` (`|σ| = w`, `|ρ| ≥ w − 4`):

* **`sum_msK`**: `MS_w^base(σ; t) = Σ_{x<2^w} eq(σ, x)·ι(base + x + 1)·[x + 1 ≤ t]` for `t < 2^w` is
  `msEval`, a four-state automaton over the bits, low bit first, state `(c, s)` = (carry of the
  `+1`, "the low bits of `x + 1` exceed those of `t`"); the low four bits are one sixteen-valued
  digit, and the bits of `base` above `w` give the fixed factor `eq(ρ_{≥ w−4}, base / 2^w)`.
  `K̃_ch(σ) = MS_20^0(σ; m)` (`sum_msK_zero`); an interval `[a, b]` is a difference of two
  (`sum_msIntK`), so `K̃_ks` is four evaluations.
* **`sum_ikK`**: `Σ_{x<2^w} eq(σ, x)·ι(base + x) = (Σ_d eq(σ_{<4}, d)·μ[d])·eq(ρ_{<w−4}, σ_{≥4})·
  eq(ρ_{≥w−4}, base / 2^w)` (`ikEval`; `Ĩ_ks` at `w = 15`, `base = 2^20`).
* **`thrEval_eq`**: `Σ_{i ≤ t} ι(i)` is `thrEval`, the two-state threshold automaton;
  `sum_range_iota_succ`: `Σ_{i=1}^{t} ι(i) = thrEval − ι(0)` (T3's `const`).
* `sum_eqAt_lowPad`: a table supported on `x < 2^w` has the extension of its low part times
  `eq(σ_{≥w}, 0)` (T3's factor `e'`).

For the circuit (T-Q), `msEvalA` and `thrEvalA` take the bits of `t` as field elements (`bitsE`)
and use no comparison on `t` (`msEvalA_bitsE`, `thrEvalA_bitsE`).

All of it is over `E`, characteristic two; the verifier's `FE` twins are T-V's.
-/

set_option autoImplicit false

namespace Lvm.WK

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset

/-! ## The weight `ι` and the kernels -/

/-- The input claim's row weight `ι(i) = eq(ρ, i ≫ 4)·μ[i & 15]`. -/
def iota (ρ μ : List E) (i : ℕ) : E := eqAt ρ (i / 16) * μ.getD (i % 16) 0

/-- The equality weight of one bit. -/
def eqBit (a : E) (b : Bool) : E := if b then a else 1 + a

/-- `MS`'s kernel on the cube: `ι(base + x + 1)·[x + 1 ≤ t]` (`K_ch` at `base = 0`, `t = m`). -/
def msK (ρ μ : List E) (base t x : ℕ) : E := if x + 1 ≤ t then iota ρ μ (base + x + 1) else 0

/-- The interval kernel `ι(base + x + 1)·[a ≤ x + 1 ≤ b]` (one interval of `cont` in `K_ks`). -/
def msIntK (ρ μ : List E) (base a b x : ℕ) : E :=
  if a ≤ x + 1 ∧ x + 1 ≤ b then iota ρ μ (base + x + 1) else 0

/-- The unshifted kernel `ι(base + x)` (`I_ks` at `base = 2^20`). -/
def ikK (ρ μ : List E) (base x : ℕ) : E := iota ρ μ (base + x)

/-! ## The `MS` automaton -/

/-- The automaton's value vector, `v c s` for the carry `c` and the strict flag `s`. -/
structure MS4 where
  v00 : E
  v01 : E
  v10 : E
  v11 : E

/-- Entry `(c, s)`. -/
def MS4.get (q : MS4) : Bool → Bool → E
  | false, false => q.v00
  | false, true => q.v01
  | true, false => q.v10
  | true, true => q.v11

/-- The strict flag after a bit: `[y₀ + s > t₀]` for the output bit `y₀` and `t`'s bit `t₀`. -/
def nextS (y0 s tb : Bool) : Bool := if tb then y0 && s else y0 || s

/-- One bit `(σ_k, ρ_k, t_k)` of `MS`, from the value vector `q` of the higher bits: the input bit
`b` has weight `eq(σ_k, b)`, the output bit `y₀ = b ⊕ c` weight `eq(ρ_k, y₀)`, the carry becomes
`b ∧ c`. -/
def msStep (a r : E) (tb : Bool) (q : MS4) : MS4 :=
  let f : Bool → Bool → E := fun c s =>
    (1 + a) * eqBit r c * q.get false (nextS c s tb) + a * eqBit r (!c) * q.get c (nextS (!c) s tb)
  ⟨f false false, f false true, f true false, f true true⟩

/-- The automaton over the high bits, highest bit innermost; at the top no carry is left and the
strict flag needs `1 ≤ t ≫ |σ|`. -/
def msTail : List E → List E → ℕ → MS4
  | a :: σ, r :: ρ, t => msStep a r (t % 2 == 1) (msTail σ ρ (t / 2))
  | _, _, t => ⟨1, if 1 ≤ t then 1 else 0, 0, 0⟩

/-- **`MS_w^base(σ; t)`, the verifier's evaluator** (`w = |σ|`): the low digit `d = x mod 16` gives
`y = (d + 1) mod 16`, carry `[d = 15]`, flag `[y > t mod 16]`; the high bits run `msTail`; the bits
of `base` above `w` give `eq(ρ_{≥ w−4}, base / 2^w)`. About `16 + 8(w − 4)` products. -/
def msEval (ρ μ σ : List E) (base t : ℕ) : E :=
  let q := msTail (σ.drop 4) (ρ.take (σ.length - 4)) (t / 16)
  eqAt (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length) *
    sumE ((List.range 16).map fun d =>
      eqAt (σ.take 4) d * μ.getD ((d + 1) % 16) 0 * q.get (d == 15) (decide (t % 16 < (d + 1) % 16)))

/-! ## The threshold automaton and `Ĩ` -/

/-- The two-state threshold automaton (`(s = false, s = true)`) over the bits of the pack index. -/
def thrTail : List E → ℕ → E × E
  | r :: ρ, t =>
    let q := thrTail ρ (t / 2)
    let tb := t % 2 == 1
    let g : Bool → E := fun s =>
      (1 + r) * (if nextS false s tb then q.2 else q.1) + r * (if nextS true s tb then q.2 else q.1)
    (g false, g true)
  | [], t => (1, if 1 ≤ t then 1 else 0)

/-- **`Σ_{i ≤ t} ι(i)`, the verifier's evaluator**: the low digit `d` with flag `[d > t mod 16]`. -/
def thrEval (ρ μ : List E) (t : ℕ) : E :=
  let q := thrTail ρ (t / 16)
  sumE ((List.range 16).map fun d => μ.getD d 0 * (if t % 16 < d then q.2 else q.1))

/-- **`Σ_{x<2^w} eq(σ, x)·ι(base + x)`, the verifier's evaluator** (`w = |σ|`). -/
def ikEval (ρ μ σ : List E) (base : ℕ) : E :=
  sumE ((List.range 16).map fun d => eqAt (σ.take 4) d * μ.getD d 0) *
    eqEval (ρ.take (σ.length - 4)) (σ.drop 4) * eqAt (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length)

/-! ## Arithmetic twins for the circuit: `t` as field bits -/

/-- `msStep` with `t`'s bit as a field element (`0` or `1`): a selection by `tb`. -/
def msStepA (a r tb : E) (q : MS4) : MS4 :=
  let q1 := msStep a r true q
  let q0 := msStep a r false q
  ⟨tb * q1.v00 + (1 + tb) * q0.v00, tb * q1.v01 + (1 + tb) * q0.v01,
    tb * q1.v10 + (1 + tb) * q0.v10, tb * q1.v11 + (1 + tb) * q0.v11⟩

/-- `msTail` on `t`'s bits (as many as `σ`'s coordinates; nothing above them). -/
def msTailA : List E → List E → List E → MS4
  | a :: σ, r :: ρ, b :: tb => msStepA a r b (msTailA σ ρ tb)
  | _, _, _ => ⟨1, 0, 0, 0⟩

/-- `[u < e]` for the four low bits `tb4` of `u`: `Σ_{j<e} eq(tb4, j)`. -/
def ltE (tb4 : List E) (e : ℕ) : E := sumE ((List.range e).map (eqAt tb4))

/-- `msEval` on `t`'s bits `tb` (`|tb| = |σ|`) with the top factor `cTop` given:
`q(c, s) = q(c, 0) + s·(q(c, 1) + q(c, 0))`, the flag `[t mod 16 < e]` as `ltE`. -/
def msEvalA (ρ μ σ tb : List E) (cTop : E) : E :=
  let q := msTailA (σ.drop 4) (ρ.take (σ.length - 4)) (tb.drop 4)
  let A : ℕ → E := fun d => eqAt (σ.take 4) d * μ.getD ((d + 1) % 16) 0
  cTop * (sumE ((List.range 15).map A) * q.v00 + A 15 * q.v10 +
    (q.v01 + q.v00) * sumE ((List.range 15).map fun d => A d * ltE (tb.take 4) (d + 1)))

/-- `thrTail` on the bits of `t` (as many as `ρ`'s coordinates). -/
def thrTailA : List E → List E → E × E
  | r :: ρ, b :: tb =>
    let q := thrTailA ρ tb
    -- t's bit 1: s' = y₀ ∧ s; bit 0: s' = y₀ ∨ s
    let g1 : Bool → E := fun s =>
      (1 + r) * (if nextS false s true then q.2 else q.1) + r * (if nextS true s true then q.2 else q.1)
    let g0 : Bool → E := fun s =>
      (1 + r) * (if nextS false s false then q.2 else q.1) + r * (if nextS true s false then q.2 else q.1)
    (b * g1 false + (1 + b) * g0 false, b * g1 true + (1 + b) * g0 true)
  | _, _ => (1, 0)

/-- `thrEval` on `t`'s bits `tb` (`|tb| = |ρ| + 4`). -/
def thrEvalA (ρ μ tb : List E) : E :=
  let q := thrTailA ρ (tb.drop 4)
  sumE ((List.range 16).map fun d => μ.getD d 0) * q.1 +
    (q.2 + q.1) * sumE ((List.range 16).map fun d => μ.getD d 0 * ltE (tb.take 4) d)

/-! ## Semantics of the automata (proof help) -/

/-- What `msTail σ ρ t` computes in state `(c, s)`:
`Σ_x eq(σ, x)·eq(ρ, x + c)·[x + c < 2^|σ|]·[x + c + s ≤ t]`. -/
def msSem (σ ρ : List E) (c s : Bool) (t : ℕ) : E :=
  ∑ x ∈ range (2 ^ σ.length),
    if x + c.toNat < 2 ^ σ.length ∧ x + c.toNat + s.toNat ≤ t then eqAt σ x * eqAt ρ (x + c.toNat)
    else 0

/-- What `thrTail ρ t` computes in state `s`: `Σ_y eq(ρ, y)·[y + s ≤ t]`. -/
def thrSem (ρ : List E) (s : Bool) (t : ℕ) : E :=
  ∑ y ∈ range (2 ^ ρ.length), if y + s.toNat ≤ t then eqAt ρ y else 0

theorem eqAt_cons_bit (r : E) (ρ : List E) (y : ℕ) (b : Bool) :
    eqAt (r :: ρ) (2 * y + b.toNat) = eqBit r b * eqAt ρ y := by
  cases b
  · rw [Bool.toNat_false, add_zero, eqAt_cons, if_neg (by (clear * - y; omega)), show 2 * y / 2 = y by (clear * - y; omega)]; rfl
  · rw [Bool.toNat_true, eqAt_cons, if_pos (by (clear * - y; omega)), show (2 * y + 1) / 2 = y by (clear * - y; omega)]; rfl

/-- The comparison passes to the high bits through the strict flag. -/
theorem le_iff_nextS (y0 s : Bool) (y t : ℕ) :
    2 * y + y0.toNat + s.toNat ≤ t ↔ y + (nextS y0 s (t % 2 == 1)).toNat ≤ t / 2 := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> cases y0 <;> cases s <;>
    simp [nextS, h] <;> (clear * - y t h; omega)

theorem ite_mul_congr {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) (X Y k : E)
    (hXY : X = k * Y) : (if P then X else 0) = k * (if Q then Y else 0) := by
  by_cases hq : Q
  · rw [if_pos (hPQ.2 hq), if_pos hq, hXY]
  · rw [if_neg (fun hp ↦ hq (hPQ.1 hp)), if_neg hq, mul_zero]

theorem msStep_get (a r : E) (tb : Bool) (q : MS4) (c s : Bool) :
    (msStep a r tb q).get c s = eqBit a false * eqBit r c * q.get false (nextS c s tb) +
      eqBit a true * eqBit r (!c) * q.get c (nextS (!c) s tb) := by
  cases c <;> cases s <;> rfl

/-- One term of `msSem` on `a :: σ` at the input `2y + b`: the output bit is `b ⊕ c`, the carry
`b ∧ c`. -/
theorem msSem_term (a r : E) (σ ρ : List E) (n y t : ℕ) (b c s : Bool) :
    (if 2 * y + b.toNat + c.toNat < 2 ^ (n + 1) ∧ 2 * y + b.toNat + c.toNat + s.toNat ≤ t then
        eqAt (a :: σ) (2 * y + b.toNat) * eqAt (r :: ρ) (2 * y + b.toNat + c.toNat) else 0) =
      eqBit a b * eqBit r (b ^^ c) *
        (if y + (b && c).toNat < 2 ^ n ∧
            y + (b && c).toNat + (nextS (b ^^ c) s (t % 2 == 1)).toNat ≤ t / 2 then
          eqAt σ y * eqAt ρ (y + (b && c).toNat) else 0) := by
  have hsplit : 2 * y + b.toNat + c.toNat = 2 * (y + (b && c).toNat) + (b ^^ c).toNat := by
    cases b <;> cases c <;> simp <;> (clear * - y; omega)
  refine ite_mul_congr ?_ _ _ _ ?_
  · rw [hsplit, add_assoc, ← le_iff_nextS, pow_succ]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨by cases b <;> cases c <;> simp at h1 ⊢ <;> (clear * - h1; omega), by (clear * - h2; omega)⟩
    · rintro ⟨h1, h2⟩; refine ⟨by cases b <;> cases c <;> simp at h1 ⊢ <;> (clear * - h1; omega), by (clear * - h2; omega)⟩
  · rw [hsplit, eqAt_cons_bit, eqAt_cons_bit]
    ring

theorem msTail_get : ∀ (σ ρ : List E), σ.length = ρ.length → ∀ (t : ℕ) (c s : Bool),
    (msTail σ ρ t).get c s = msSem σ ρ c s t
  | [], [], _, t, c, s => by
    cases c <;> cases s <;>
      simp only [msTail, MS4.get, msSem, List.length_nil, pow_zero, Finset.sum_range_one, eqAt_nil,
        mul_one, Bool.toNat_false, Bool.toNat_true, zero_add, add_zero] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: σ, r :: ρ, h, t, c, s => by
    have h' : σ.length = ρ.length := by simpa using h
    rw [msTail, msStep_get, msTail_get σ ρ h' (t / 2), msTail_get σ ρ h' (t / 2), msSem, msSem, msSem,
      List.length_cons, sum_cube_succ, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ ?_) (Finset.sum_congr rfl fun y _ ↦ ?_)
    · have := msSem_term a r σ ρ σ.length y t false c s
      simp only [Bool.toNat_false, add_zero, Bool.false_xor, Bool.false_and] at this
      rw [this]; simp only [Bool.toNat_false, add_zero]
    · have := msSem_term a r σ ρ σ.length y t true c s
      simp only [Bool.toNat_true, Bool.true_xor, Bool.true_and] at this
      rw [this]

theorem thrTail_get : ∀ (ρ : List E) (t : ℕ) (s : Bool),
    (if s then (thrTail ρ t).2 else (thrTail ρ t).1) = thrSem ρ s t
  | [], t, s => by
    cases s <;>
      simp only [thrTail, thrSem, List.length_nil, pow_zero, Finset.sum_range_one, eqAt_nil,
        Bool.toNat_false, Bool.toNat_true, zero_add, add_zero, ite_true, ite_false] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  | r :: ρ, t, s => by
    have ih := thrTail_get ρ (t / 2)
    have hterm : ∀ (y : ℕ) (y0 : Bool), (if 2 * y + y0.toNat + s.toNat ≤ t then
        eqAt (r :: ρ) (2 * y + y0.toNat) else 0) =
        eqBit r y0 * (if y + (nextS y0 s (t % 2 == 1)).toNat ≤ t / 2 then eqAt ρ y else 0) :=
      fun y y0 ↦ ite_mul_congr (le_iff_nextS y0 s y t) _ _ _ (eqAt_cons_bit r ρ y y0)
    have e0 := ih (nextS false s (t % 2 == 1))
    have e1 := ih (nextS true s (t % 2 == 1))
    rw [thrSem, List.length_cons, sum_cube_succ, Finset.sum_add_distrib]
    have h0 : ∀ y, (if 2 * y + s.toNat ≤ t then eqAt (r :: ρ) (2 * y) else 0) =
        eqBit r false * (if y + (nextS false s (t % 2 == 1)).toNat ≤ t / 2 then eqAt ρ y else 0) := by
      intro y; have := hterm y false; simpa using this
    have h1 : ∀ y, (if 2 * y + 1 + s.toNat ≤ t then eqAt (r :: ρ) (2 * y + 1) else 0) =
        eqBit r true * (if y + (nextS true s (t % 2 == 1)).toNat ≤ t / 2 then eqAt ρ y else 0) := by
      intro y; have := hterm y true; simpa using this
    simp only [h0, h1, ← Finset.mul_sum]
    rw [← thrSem, ← thrSem, ← e0, ← e1]
    cases s <;> simp only [thrTail, eqBit] <;> simp

/-- `ι` at a row of an aligned block: the low digit, the low `w − 4` pack bits, and `base`'s bits. -/
theorem iota_block (ρ μ : List E) (w base y : ℕ) (h4 : 4 ≤ w) (hρ : w - 4 ≤ ρ.length)
    (hb : 2 ^ w ∣ base) (hy : y < 2 ^ w) :
    iota ρ μ (base + y) =
      eqAt (ρ.take (w - 4)) (y / 16) * μ.getD (y % 16) 0 * eqAt (ρ.drop (w - 4)) (base / 2 ^ w) := by
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 4 := ⟨w - 4, by (clear * - h4; omega)⟩
  rw [Nat.add_sub_cancel] at hρ ⊢
  have hP : 0 < 2 ^ v := Nat.two_pow_pos v
  have h16 : 2 ^ (v + 4) = 16 * 2 ^ v := by rw [pow_add]; ring
  have hz : y / 16 < 2 ^ v := by (clear * - hy h16; omega)
  have hlen : (ρ.take v).length = v := by simp; (clear * - hρ; omega)
  have hsplit : 2 ^ (v + 4) * k + y = 16 * (2 ^ v * k) + y := by rw [h16]; ring
  have e1 : (2 ^ (v + 4) * k + y) / 16 = 2 ^ v * k + y / 16 := by rw [hsplit]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - v k y; omega))
  have e3 : (2 ^ (v + 4) * k + y) % 16 = y % 16 := by rw [hsplit]; (clear * - e1; omega)
  have e2 : (2 ^ v * k + y / 16) % 2 ^ v = y / 16 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have e4 : (2 ^ v * k + y / 16) / 2 ^ v = k := by
    rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hz, add_zero]
  have e5 : 2 ^ (v + 4) * k / 2 ^ (v + 4) = k := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  rw [iota, e1, e3, e5]
  conv_lhs => rw [← List.take_append_drop v ρ]
  rw [eqAt_append, hlen, eqAt_mod (ρ.take v), hlen, e2, e4]
  ring

/-! ## The closed forms -/

/-- **`MS`'s extension is the automaton** (`K̃_ch`, and the ends of `K̃_ks`'s intervals). -/
theorem sum_msK (ρ μ σ : List E) (base t : ℕ) (h4 : 4 ≤ σ.length) (hρ : σ.length - 4 ≤ ρ.length)
    (hb : 2 ^ σ.length ∣ base) (ht : t < 2 ^ σ.length) :
    ∑ x ∈ range (2 ^ σ.length), eqAt σ x * msK ρ μ base t x = msEval ρ μ σ base t := by
  obtain ⟨v, hv⟩ : ∃ v, σ.length = v + 4 := ⟨σ.length - 4, by (clear * - h4; omega)⟩
  have hσh : (σ.drop 4).length = v := by simp; (clear * - h4 hv; omega)
  have hσ4 : (σ.take 4).length = 4 := by simp; (clear * - h4; omega)
  have hρh : (ρ.take (σ.length - 4)).length = v := by simp; (clear * - h4 hρ hv hσh; omega)
  have hpow : 2 ^ σ.length = 2 ^ v * 16 := by rw [hv, pow_add]; norm_num
  have key : ∀ d ∈ range 16, ∀ x' ∈ range (2 ^ v),
      eqAt σ (16 * x' + d) * msK ρ μ base t (16 * x' + d) =
        eqAt (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length) *
          (eqAt (σ.take 4) d * μ.getD ((d + 1) % 16) 0 *
            (if x' + (d == 15).toNat < 2 ^ v ∧
                x' + (d == 15).toNat + (decide (t % 16 < (d + 1) % 16)).toNat ≤ t / 16 then
              eqAt (σ.drop 4) x' * eqAt (ρ.take (σ.length - 4)) (x' + (d == 15).toNat) else 0)) := by
    intro d hd x' hx'
    have hd' := Finset.mem_range.1 hd
    have hx'' := Finset.mem_range.1 hx'
    have hes : eqAt σ (16 * x' + d) = eqAt (σ.take 4) d * eqAt (σ.drop 4) x' := by
      conv_lhs => rw [← List.take_append_drop 4 σ]
      rw [eqAt_append, hσ4, eqAt_mod (σ.take 4), hσ4,
        show (16 * x' + d) % 2 ^ 4 = d by norm_num; (clear * - hd'; omega),
        show (16 * x' + d) / 2 ^ 4 = x' by norm_num; (clear * - hd'; omega)]
    have hcv : ((16 * x' + d + 1 ≤ t) ↔ (x' + (d == 15).toNat < 2 ^ v ∧
        x' + (d == 15).toNat + (decide (t % 16 < (d + 1) % 16)).toNat ≤ t / 16)) ∧
        (16 * x' + d + 1) / 16 = x' + (d == 15).toNat ∧ (16 * x' + d + 1) % 16 = (d + 1) % 16 := by
      rcases (show d = 15 ∨ d < 15 by (clear * - hd'; omega)) with h | h
      · subst h; simp; (clear * - ht hpow hx''; omega)
      · have h15 : (d == 15) = false := by simp; (clear * - hd' h; omega)
        rw [h15, Nat.mod_eq_of_lt (show d + 1 < 16 by (clear * - hd' h; omega))]
        by_cases hs : t % 16 < d + 1 <;> simp [hs] <;> (clear * - hd' hx'' h hs; omega)
    rw [msK]
    by_cases hc' : 16 * x' + d + 1 ≤ t
    · rw [if_pos hc', if_pos (hcv.1.1 hc'), show base + (16 * x' + d) + 1 = base + (16 * x' + d + 1) by ring,
        iota_block ρ μ σ.length base _ h4 hρ hb (by (clear * - ht hpow hcv hc'; omega)), hcv.2.1, hcv.2.2, hes]
      ring
    · rw [if_neg hc', if_neg (fun h ↦ hc' (hcv.1.2 h))]
      ring
  have hq : ∀ c s, (msTail (σ.drop 4) (ρ.take (σ.length - 4)) (t / 16)).get c s =
      msSem (σ.drop 4) (ρ.take (σ.length - 4)) c s (t / 16) :=
    msTail_get _ _ (by rw [hσh, hρh]) _
  simp only [msEval]
  rw [LeanVM.Protocol.Whir.Complete.sumE_eq, Lvm.KG.list_sum_map_range]
  conv_lhs => rw [hpow, sum_range_mul]
  simp only [hq, msSem, hσh, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun x' hx' ↦ key d hd x' hx'

/-- `sum_msK` at `base = 0` (`K̃_ch(σ) = MS_20^0(σ; m)`). -/
theorem sum_msK_zero (ρ μ σ : List E) (t : ℕ) (h4 : 4 ≤ σ.length) (hρ : σ.length - 4 ≤ ρ.length)
    (ht : t < 2 ^ σ.length) :
    ∑ x ∈ range (2 ^ σ.length), eqAt σ x * msK ρ μ 0 t x = msEval ρ μ σ 0 t :=
  sum_msK ρ μ σ 0 t h4 hρ (dvd_zero _) ht

/-- **An interval `[a, b]` is a difference of two `MS`** (`1 ≤ a ≤ b < 2^w`). -/
theorem sum_msIntK (ρ μ σ : List E) (base a b : ℕ) (h4 : 4 ≤ σ.length)
    (hρ : σ.length - 4 ≤ ρ.length) (hb : 2 ^ σ.length ∣ base) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbw : b < 2 ^ σ.length) :
    ∑ x ∈ range (2 ^ σ.length), eqAt σ x * msIntK ρ μ base a b x =
      msEval ρ μ σ base b - msEval ρ μ σ base (a - 1) := by
  have hk : ∀ x, msIntK ρ μ base a b x = msK ρ μ base b x - msK ρ μ base (a - 1) x := by
    intro x
    simp only [msIntK, msK]
    split_ifs <;> first | (exfalso; omega) | ring
  simp only [hk, mul_sub, Finset.sum_sub_distrib]
  rw [sum_msK ρ μ σ base b h4 hρ hb hbw, sum_msK ρ μ σ base (a - 1) h4 hρ hb (by (clear * - ha hab hbw; omega))]

/-- **`Ĩ`'s closed form** (`Ĩ_ks(σ')` at `w = 15`, `base = 2^20`). -/
theorem sum_ikK (ρ μ σ : List E) (base : ℕ) (h4 : 4 ≤ σ.length) (hρ : σ.length - 4 ≤ ρ.length)
    (hb : 2 ^ σ.length ∣ base) :
    ∑ x ∈ range (2 ^ σ.length), eqAt σ x * ikK ρ μ base x = ikEval ρ μ σ base := by
  obtain ⟨v, hv⟩ : ∃ v, σ.length = v + 4 := ⟨σ.length - 4, by (clear * - h4; omega)⟩
  have hσh : (σ.drop 4).length = v := by simp; (clear * - h4 hv; omega)
  have hσ4 : (σ.take 4).length = 4 := by simp; (clear * - h4; omega)
  have hρh : (ρ.take (σ.length - 4)).length = v := by simp; (clear * - h4 hρ hv hσh; omega)
  have hpow : 2 ^ σ.length = 2 ^ v * 16 := by rw [hv, pow_add]; norm_num
  have key : ∀ d ∈ range 16, ∀ x' ∈ range (2 ^ v),
      eqAt σ (16 * x' + d) * ikK ρ μ base (16 * x' + d) =
        eqAt (σ.take 4) d * μ.getD d 0 * (eqAt (ρ.take (σ.length - 4)) x' * eqAt (σ.drop 4) x') *
          eqAt (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length) := by
    intro d hd x' hx'
    have hd' := Finset.mem_range.1 hd
    have hx'' := Finset.mem_range.1 hx'
    have hes : eqAt σ (16 * x' + d) = eqAt (σ.take 4) d * eqAt (σ.drop 4) x' := by
      conv_lhs => rw [← List.take_append_drop 4 σ]
      rw [eqAt_append, hσ4, eqAt_mod (σ.take 4), hσ4,
        show (16 * x' + d) % 2 ^ 4 = d by norm_num; (clear * - hd'; omega),
        show (16 * x' + d) / 2 ^ 4 = x' by norm_num; (clear * - hd'; omega)]
    rw [ikK, iota_block ρ μ σ.length base _ h4 hρ hb (by (clear * - hpow hd' hx''; omega)), hes,
      show (16 * x' + d) / 16 = x' by (clear * - hd'; omega), show (16 * x' + d) % 16 = d by (clear * - hd'; omega)]
    ring
  rw [ikEval, LeanVM.Protocol.Whir.Complete.sumE_eq, Lvm.KG.list_sum_map_range,
    ← Lvm.KG.sum_eqAt_mul_eqAt _ _ (by rw [hρh, hσh]), hρh, Finset.sum_mul_sum, Finset.sum_mul]
  conv_lhs => rw [hpow, sum_range_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x' hx' ↦ key d hd x' hx'

/-- **The threshold sum** `Σ_{i ≤ t} ι(i)` is the two-state automaton. -/
theorem thrEval_eq (ρ μ : List E) (t : ℕ) (ht : t < 2 ^ (ρ.length + 4)) :
    ∑ i ∈ range (t + 1), iota ρ μ i = thrEval ρ μ t := by
  have hpow : 2 ^ (ρ.length + 4) = 2 ^ ρ.length * 16 := by rw [pow_add]; norm_num
  have hsub : range (t + 1) ⊆ range (2 ^ (ρ.length + 4)) := Finset.range_subset_range.2 (by (clear * - t ρ ht hpow; omega))
  have h1 : ∑ i ∈ range (t + 1), iota ρ μ i =
      ∑ i ∈ range (2 ^ (ρ.length + 4)), if i ≤ t then iota ρ μ i else 0 := by
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by rw [if_neg (by simp at hx; (clear * - hx; omega))])]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [if_pos (by simp at hi; (clear * - hi; omega))]
  rw [h1, hpow, sum_range_mul, Finset.sum_comm]
  simp only [thrEval]
  rw [LeanVM.Protocol.Whir.Complete.sumE_eq, Lvm.KG.list_sum_map_range]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' := Finset.mem_range.1 hd
  have hq : (if t % 16 < d then (thrTail ρ (t / 16)).2 else (thrTail ρ (t / 16)).1) =
      thrSem ρ (decide (t % 16 < d)) (t / 16) := by
    rw [← thrTail_get ρ (t / 16) (decide (t % 16 < d))]
    simp
  rw [hq, thrSem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iota, show (16 * y + d) / 16 = y by (clear * - hd'; omega), show (16 * y + d) % 16 = d by (clear * - hd'; omega), mul_ite, mul_zero]
  by_cases hs : t % 16 < d
  · simp only [hs, decide_true, Bool.toNat_true]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [hs, decide_false, Bool.toNat_false, add_zero]
    split_ifs <;> first | (exfalso; omega) | ring

/-- `Σ_{i=1}^{t} ι(i) = thrEval − ι(0)` (T3's `const` at `t = m`). -/
theorem sum_range_iota_succ (ρ μ : List E) (t : ℕ) (ht : t < 2 ^ (ρ.length + 4)) :
    ∑ i ∈ range t, iota ρ μ (i + 1) = thrEval ρ μ t - iota ρ μ 0 := by
  rw [← thrEval_eq ρ μ t ht, Finset.sum_range_succ']
  ring

/-! ## The circuit's twins agree on bits -/

end Lvm.WK

end ScopeLvmWireKernel

section ScopeLvmWhirLanes
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Lanes.lean` (formal rev 40f877dc) as `LvmWhirLanes` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Lanes

  The verifier's lane arithmetic as folds of integer-indexed oracles: `dot(row, eq_kernel(s))`
  and `multilinear_eval(table, s)` are the row folded by the challenges, low bit first; and the
  regrouping of a message split into lanes and message bits.
-/




/-!
# Lanes and folds

The deployed verifier (`LeanVM.Protocol.Verifier`, leanVM `40f877dc`,
`crates/verifier/src/whir.rs:197-211`, `multilinear.rs:6-19, 45-59`)
reduces an opened row of `2^ℓ` lanes with the equality kernel of the level's fold challenges,
`dot(row, eq_kernel(folds))`, and evaluates the final residual table with `multilinear_eval`.
Both are the integer-indexed fold `foldsN` of `LeanVM.Protocol.Whir.Sound.Code`, the first
challenge binding the low bit:

* `foldsN_eq_sum`: `foldsN s O i = Σ_{j < 2^|s|} eq(s, j)·O(i·2^|s| + j)`, with `eqB s j` the
  equality weight of the bits of `j`;
* `getD_eqKernel`: the entries of `eq_kernel(s)` are `eqB s j` (characteristic two:
  `1 + r = 1 − r`), so `dot_eqKernel`: `dot(row, eq_kernel(s)) = foldsN s row 0`;
* `multilinearEval_eq_foldsN`: `multilinear_eval(t, s) = foldsN s t 0` for a table of `2^|s|`
  entries.

`joinMsg` regroups a message on `m` lane bits and `κ'` message bits into one message on
`n = m + κ'` bits (`sum_joinMsg`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset

section

/-! ## Equality weights of integer indices -/

/-- `eq(s, j) = Π_i (j_i ? s_i : 1 − s_i)`, bit `0` of `j` paired with `s₀`. -/
def eqB : List E → ℕ → E
  | [], _ => 1
  | c :: s, j => (if j % 2 = 1 then c else 1 - c) * eqB s (j / 2)

/-- A sum over `2N` indices pairs even and odd ones. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- **The fold is an eq-weighted sum**: `foldsN s O i = Σ_{j < 2^|s|} eq(s, j)·O(i·2^|s| + j)`. -/
theorem foldsN_eq_sum {ι : Type*} (s : List E) (O : ℕ → ι → E) (i : ℕ) (x : ι) :
    foldsN s O i x = ∑ j ∈ range (2 ^ s.length), eqB s j * O (i * 2 ^ s.length + j) x := by
  induction s generalizing O i with
  | nil => simp [foldsN, eqB]
  | cons c s ih =>
    simp only [foldsN, List.foldl_cons] at ih ⊢
    rw [ih, List.length_cons, pow_succ, mul_comm (2 ^ s.length) 2, sum_range_two_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [foldN, eqB, Nat.mul_add_mod, Nat.mul_mod_right,
      Nat.mul_add_div (by norm_num : 0 < 2),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    norm_num
    rw [show i * (2 * 2 ^ s.length) + 2 * j = 2 * (i * 2 ^ s.length + j) by ring,
      show i * (2 * 2 ^ s.length) + (2 * j + 1) = 2 * (i * 2 ^ s.length + j) + 1 by ring]
    ring

/-- `eqB s j` reads only the low `|s|` bits of `j`. -/
theorem eqB_congr (s : List E) {j j' : ℕ} (h : ∀ i < s.length, j.testBit i = j'.testBit i) :
    eqB s j = eqB s j' := by
  induction s generalizing j j' with
  | nil => rfl
  | cons c s ih =>
    simp only [eqB]
    have h0 := h 0 (by simp)
    simp only [Nat.testBit_zero, decide_eq_decide] at h0
    rw [ih (j := j / 2) (j' := j' / 2) fun i hi ↦ by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]; exact h (i + 1) (by simp; (clear * - hi; omega))]
    have : (j % 2 = 1) = (j' % 2 = 1) := propext h0
    simp only [this]

/-- Appending a challenge multiplies by the factor of the next bit. -/
theorem eqB_append (s : List E) (r : E) (j : ℕ) :
    eqB (s ++ [r]) j = eqB s j * (if j.testBit s.length then r else 1 - r) := by
  induction s generalizing j with
  | nil => simp [eqB, Nat.testBit_zero]
  | cons c s ih =>
    simp only [List.cons_append, eqB, ih, List.length_cons, ← Nat.testBit_div_two]
    ring

/-- `eq_kernel(s)` has `2^|s|` entries. -/
theorem length_eqKernel (s : List E) : (eqKernel s).length = 2 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [eqKernel]
  | append_singleton s r ih =>
    rw [eqKernel, List.foldl_append] at *
    simp [ih, pow_succ, mul_two]

theorem getD_map_mul (K : List E) (c : E) (j : ℕ) :
    (K.map (· * c)).getD j 0 = K.getD j 0 * c := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases K[j]? <;> simp

theorem getD_append' (A B : List E) (j : ℕ) :
    (A ++ B).getD j 0 = if j < A.length then A.getD j 0 else B.getD (j - A.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by (clear * - A j h; omega))]

/-- **The entries of `eq_kernel(s)`** are the equality weights `eqB s j`. -/
theorem getD_eqKernel (s : List E) {j : ℕ} (hj : j < 2 ^ s.length) :
    (eqKernel s).getD j 0 = eqB s j := by
  induction s using List.reverseRecOn generalizing j with
  | nil => simp [eqKernel, eqB] at hj ⊢; subst hj; rfl
  | append_singleton s r ih =>
    have hlen := length_eqKernel s
    have hk : eqKernel (s ++ [r]) = (eqKernel s).map (· * (1 + r)) ++ (eqKernel s).map (· * r) := by
      simp [eqKernel, List.foldl_append]
    rw [hk, eqB_append]
    rw [List.length_append, List.length_singleton, pow_succ, mul_two] at hj
    rw [getD_append']
    simp only [List.length_map, hlen]
    by_cases hlt : j < 2 ^ s.length
    · simp only [hlt, ↓reduceIte, getD_map_mul, ih hlt, Nat.testBit_lt_two_pow hlt,
        CharTwo.sub_eq_add]
      simp
    · push Not at hlt
      simp only [show ¬ j < 2 ^ s.length by (clear * - hlen hlt; omega), ↓reduceIte, getD_map_mul]
      rw [ih (by (clear * - hj hlen hlt; omega))]
      have hdiv : j / 2 ^ s.length = 1 :=
        Nat.div_eq_of_lt_le (k := 1) (by (clear * - hlen hlt; omega)) (by (clear * - hj hlen; omega))
      have hbit : j.testBit s.length = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, hdiv]
      simp only [hbit, ↓reduceIte]
      congr 1
      refine eqB_congr s fun i hi ↦ ?_
      rw [show j - 2 ^ s.length = j % 2 ^ s.length by
        rw [Nat.mod_eq_sub_mod hlt, Nat.mod_eq_of_lt (by (clear * - hj hlen hlt; omega))], Nat.testBit_mod_two_pow]
      simp [hi]

/-- `dot` of two lists of equal length is the indexed sum. -/
theorem dot_eq_sum (a b : List E) (h : a.length = b.length) :
    dot a b = ∑ j ∈ range a.length, a.getD j 0 * b.getD j 0 := by
  rw [dot, foldl_add_eq, zero_add]
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      rw [ih b (by simpa using h), add_comm]

/-- **The lane fold of an opened row**: `dot(row, eq_kernel(s))` is the row folded by `s`. -/
theorem dot_eqKernel (row s : List E) (h : row.length = 2 ^ s.length) :
    dot row (eqKernel s) = foldsN s (fun j (_ : Unit) ↦ row.getD j 0) 0 () := by
  rw [dot_eq_sum _ _ (by rw [h, length_eqKernel]), foldsN_eq_sum, h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_eqKernel s (Finset.mem_range.mp hj), zero_mul, zero_add, mul_comm]

/-- The fold is computed column by column. -/
theorem foldsN_apply {ι : Type*} (s : List E) (O : ℕ → ι → E) (j : ℕ) (x : ι) :
    foldsN s O j x = foldsN s (fun j' (_ : Unit) ↦ O j' x) j () := by
  rw [foldsN_eq_sum, foldsN_eq_sum]

/-! ## `multilinear_eval` -/

/-- One `foldPairs` step is one `foldN` on an even-length table. -/
theorem getD_foldPairs (r : E) : ∀ (l : List E), Even l.length → ∀ j,
    (foldPairs r l).getD j 0 = foldN r (fun j' (_ : Unit) ↦ l.getD j' 0) j ()
  | [], _, j => by simp [foldPairs, foldN]
  | [a], hl, j => by simp at hl
  | a :: b :: rest, hl, j => by
    have he : Even rest.length := by
      simpa [Nat.even_add_one, parity_simps] using hl
    cases j with
    | zero => simp [foldPairs, foldN, CharTwo.sub_eq_add]; ring
    | succ j =>
      rw [foldPairs, List.getD_cons_succ, getD_foldPairs r rest he j]
      simp [foldN, show 2 * (j + 1) = 2 * j + 2 by ring]

theorem length_foldPairs (r : E) : ∀ (l : List E), (foldPairs r l).length = l.length / 2
  | [] => by simp [foldPairs]
  | [a] => by simp [foldPairs]
  | a :: b :: rest => by
    rw [foldPairs, List.length_cons, length_foldPairs r rest]
    simp only [List.length_cons]
    (clear * - rest; omega)

/-- **`multilinear_eval` is the fold**: for a table of `2^|s|` entries,
`multilinear_eval(t, s) = foldsN s t 0`. -/
theorem multilinearEval_eq_foldsN (t s : List E) (h : t.length = 2 ^ s.length) :
    multilinearEval t s = foldsN s (fun j (_ : Unit) ↦ t.getD j 0) 0 () := by
  rw [multilinearEval]
  suffices H : ∀ (s : List E) (t : List E), t.length = 2 ^ s.length →
      ∀ j, (s.foldl (fun cur r ↦ foldPairs r cur) t).getD j 0 =
        foldsN s (fun j (_ : Unit) ↦ t.getD j 0) j () by
    rw [← H s t h 0, List.headD_eq_getD]
  intro s
  induction s with
  | nil => intro t _ j; simp [foldsN]
  | cons c s ih =>
    intro t ht j
    rw [List.foldl_cons, ih _ (by rw [length_foldPairs, ht, List.length_cons, pow_succ]; simp)]
    have hf : (fun j (_ : Unit) ↦ (foldPairs c t).getD j 0) = foldN c (fun j _ ↦ t.getD j 0) := by
      funext j' u
      exact getD_foldPairs c t (by rw [ht, List.length_cons, pow_succ]; simp) j'
    simp only [foldsN, List.foldl_cons, hf]

/-! ## Regrouping lanes and message bits -/

/-- A message on `m` lane bits and `κ'` message bits as one message on `n = m + κ'` bits, the
lane bits first. -/
def joinMsg {n m κ' : ℕ} (hn : n = m + κ') (g : (Fin m → Bool) → (Fin κ' → Bool) → E) :
    (Fin n → Bool) → E :=
  fun p ↦ g (fun i ↦ p (Fin.cast hn.symm (Fin.castAdd κ' i)))
    (fun i ↦ p (Fin.cast hn.symm (Fin.natAdd m i)))

/-- The split of a cube point into lane and message bits. -/
def splitEquiv (m κ' : ℕ) : (Fin m → Bool) × (Fin κ' → Bool) ≃ (Fin (m + κ') → Bool) where
  toFun uv := Fin.append uv.1 uv.2
  invFun p := (fun i ↦ p (Fin.castAdd κ' i), fun i ↦ p (Fin.natAdd m i))
  left_inv uv := by simp
  right_inv p := by simp [Fin.append_castAdd_natAdd]

theorem bitsL_append {m κ' : ℕ} (u : Fin m → Bool) (v : Fin κ' → Bool) :
    bitsL (Fin.append u v) = bitsL u ++ bitsL v := by
  simp [bitsL, List.ofFn_add, Fin.append_right]

/-- **Regrouping**: the inner product with the joined message on the full cube is the claim on
the split message. -/
theorem sum_joinMsg {n m κ' : ℕ} (hn : n = m + κ') (Φ : List E → E)
    (g : (Fin m → Bool) → (Fin κ' → Bool) → E) :
    ∑ p, Φ (bitsL p) * joinMsg hn g p = claimSum Φ g := by
  subst hn
  rw [claimSum, ← Fintype.sum_prod_type', ← (splitEquiv m κ').sum_comp]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  simp [splitEquiv, joinMsg, bitsL_append]

/-- A claim on zero lane bits is the inner product on the message cube. -/
theorem claimSum_zero {κ : ℕ} (Φ : List E → E) (g : (Fin 0 → Bool) → (Fin κ → Bool) → E) :
    claimSum Φ g = ∑ x, Φ (bitsL x) * g Fin.elim0 x := by
  rw [claimSum, Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
    fun u hu ↦ absurd (funext fun i ↦ i.elim0) hu]
  simp only [bitsL_zero, List.nil_append]

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirLanes

section ScopeLvmWhirProb
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Prob.lean` (formal rev 40f877dc) as `LvmWhirProb` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Prob

  Expectations over the challenges of a group (`VerifierProgram.retExp`): their algebra (sequencing,
  monotonicity, sums, constants, independence of the commitments), the uniform tuple drawn by
  `sampleN`, and the query positions drawn by `sampleQueries`: disjoint bit chunks of uniform
  192-bit samples, i.i.d. uniform on the domain.
-/





/-!
# Expectations over a group of challenges

`LeanVM.Protocol.Compile.VerifierProgram.retExp g h₀ l p` is the expectation, over the challenges
`p` draws
before its first prover move, of `g` at the return. The joint bounds of `Spec.ofNoMove` are
expectations of indicators. This module computes them for the move-free fragments of the WHIR
verifier (`LeanVM.Protocol.Verifier.verifyWhir`, transcribing `verify_whir` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`):

* algebra: `retExp_bind` (sequencing is iterated expectation), `retExp_mono`, `retExp_add_le`,
  `retExp_const_mul`, `retExp_le_const`, and `retExp_commits` (a function of the commitments of the
  history is constant along a group: samples and openings commit nothing);
* `retExp_sampleN`: `sampleN n` draws a uniform vector of `E^n`;
* `retExp_sampleQueries_le`: the positions of `sampleQueries depth t` all land in a set `S` with
  probability at most `(|S ∩ [0, 2^depth)| / 2^depth)^t`. Each sample is a uniform `E`, read as a
  uniform 192-bit integer (`eToNat`, a bijection `E ≃ [0, 2^192)`), whose `⌊192/depth⌋` chunks of
  `depth` bits are independent and uniform (`card_chunks`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset

section

variable {α β : Type}

/-! ## Algebra of expectations -/

/-- The expectation after a longer local history is the one after the longer base history. -/
theorem retExp_shift (g : α → List Ev → ENNReal) :
    ∀ (r : VerifierProgram α) (h₀ l m : List Ev), retExp g h₀ (l ++ m) r = retExp g (h₀ ++ l) m r
  | .ret a, h₀, l, m => by simp [retExp]
  | .fail, h₀, l, m => by simp [retExp]
  | .read k, h₀, l, m => by simp [retExp]
  | .grind b k, h₀, l, m => by simp [retExp]
  | .commit ht w k, h₀, l, m => by simp [retExp]
  | .sample k, h₀, l, m => by
    simp only [retExp, List.append_assoc]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ retExp_shift g (k c) h₀ l _
  | .query i ps k, h₀, l, m => by
    simp only [retExp, List.append_assoc]
    split <;> rename_i h
    · exact retExp_shift g _ h₀ l _
    · rfl

/-- **Sequencing** is iterated expectation. -/
theorem retExp_bind (g : β → List Ev → ENNReal) (f : α → VerifierProgram β) :
    ∀ (q : VerifierProgram α) (h₀ l : List Ev),
      retExp g h₀ l (q.bind f) = retExp (fun a h ↦ retExp g h [] (f a)) h₀ l q
  | .ret a, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    rw [← retExp_shift, List.append_nil]
  | .fail, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .read k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .grind b k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .commit ht w k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .sample k, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ retExp_bind g f (k c) h₀ _
  | .query i ps k, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    split
    · exact retExp_bind g f _ h₀ _
    · rfl

/-- Expectations are monotone. -/
theorem retExp_mono {g g' : α → List Ev → ENNReal} (hg : ∀ a h, g a h ≤ g' a h) :
    ∀ (q : VerifierProgram α) (h₀ l : List Ev), retExp g h₀ l q ≤ retExp g' h₀ l q
  | .ret a, h₀, l => by simpa [retExp] using hg a _
  | .fail, h₀, l => by simp [retExp]
  | .read k, h₀, l => by simp [retExp]
  | .grind b k, h₀, l => by simp [retExp]
  | .commit ht w k, h₀, l => by simp [retExp]
  | .sample k, h₀, l => by
    simp only [retExp]
    gcongr with c
    exact retExp_mono hg (k c) h₀ _
  | .query i ps k, h₀, l => by
    simp only [retExp]
    split
    · exact retExp_mono hg _ h₀ _
    · exact le_rfl

/-- Constants factor out of expectations. -/
theorem retExp_const_mul (c : ENNReal) (g : α → List Ev → ENNReal) :
    ∀ (q : VerifierProgram α) (h₀ l : List Ev),
      retExp (fun a h ↦ c * g a h) h₀ l q = c * retExp g h₀ l q
  | .ret a, h₀, l => by simp [retExp]
  | .fail, h₀, l => by simp [retExp]
  | .read k, h₀, l => by simp [retExp]
  | .grind b k, h₀, l => by simp [retExp]
  | .commit ht w k, h₀, l => by simp [retExp]
  | .sample k, h₀, l => by
    simp only [retExp]
    simp_rw [retExp_const_mul c g (k _) h₀, ← Finset.mul_sum]
    ring
  | .query i ps k, h₀, l => by
    simp only [retExp]
    split
    · exact retExp_const_mul c g _ h₀ _
    · simp

/-- The commitments of a history extended by samples and openings. -/
theorem commits_append_sample (h : List Ev) (c : E) : commits (h ++ [Ev.sample c]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

theorem commits_append_query (h : List Ev) (rows : List (List K)) :
    commits (h ++ [Ev.query rows]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

theorem answer_append_sample (h : List Ev) (c : E) (i : ℕ) (ps : List ℕ) :
    answer (h ++ [Ev.sample c]) i ps = answer h i ps := by
  simp [answer, commits_append_sample]

/-- **A function of the commitments is constant along a group.** -/
theorem retExp_commits (G : α → List (ℕ × ℕ × Word) → ENNReal) :
    ∀ (q : VerifierProgram α) (h₀ l : List Ev),
      retExp (fun a h ↦ G a (commits h)) h₀ l q =
        retExp (fun a _ ↦ G a (commits (h₀ ++ l))) h₀ l q
  | .ret a, h₀, l => by simp [retExp]
  | .fail, h₀, l => by simp [retExp]
  | .read k, h₀, l => by simp [retExp]
  | .grind b k, h₀, l => by simp [retExp]
  | .commit ht w k, h₀, l => by simp [retExp]
  | .sample k, h₀, l => by
    simp only [retExp]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [retExp_commits G (k c) h₀, ← List.append_assoc, commits_append_sample]
  | .query i ps k, h₀, l => by
    simp only [retExp]
    split
    · rw [retExp_commits G _ h₀, ← List.append_assoc, commits_append_query]
    · rfl

/-- A function of the answers to an opening is evaluated at the answer of the base history. -/
theorem retExp_queryP (g : List (List K) → List Ev → ENNReal) (h₀ l : List Ev) (i : ℕ)
    (ps : List ℕ) :
    retExp g h₀ l (queryOpenings i ps) = match answer (h₀ ++ l) i ps with
      | some rows => g rows (h₀ ++ l ++ [Ev.query rows])
      | none => 0 := by
  simp only [queryOpenings, retExp]
  split <;> rename_i h <;> simp [h, List.append_assoc]

/-- One challenge: the average over `E`. -/
theorem retExp_sampleE (g : E → List Ev → ENNReal) (h₀ l : List Ev) :
    retExp g h₀ l sampleChallenge =
      (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c (h₀ ++ l ++ [Ev.sample c]) := by
  simp [sampleChallenge, retExp, List.append_assoc]

/-! ## Uniform tuples -/

/-- **`sampleN n` draws a uniform tuple**, for a function that ignores the history. -/
theorem retExp_sampleN (G : List E → ENNReal) :
    ∀ (n : ℕ) (h₀ l : List Ev), retExp (fun v _ ↦ G v) h₀ l (sampleChallenges n) =
      (Fintype.card E : ENNReal)⁻¹ ^ n * ∑ f : Fin n → E, G (List.ofFn f)
  | 0, h₀, l => by
    simp only [sampleChallenges, retExp, pow_zero, one_mul]
    rw [Fintype.sum_unique]
    simp
  | n + 1, h₀, l => by
    rw [sampleChallenges, show (do let x ← sampleChallenge; let xs ← sampleChallenges n; return x :: xs : VerifierProgram (List E)) =
      sampleChallenge.bind fun x ↦ (sampleChallenges n).bind fun xs ↦ ret (x :: xs) from rfl, retExp_bind,
      retExp_sampleE]
    have hin : ∀ c h, retExp (fun v _ ↦ G v) h [] ((sampleChallenges n).bind fun xs ↦ ret (c :: xs)) =
        (Fintype.card E : ENNReal)⁻¹ ^ n * ∑ f : Fin n → E, G (c :: List.ofFn f) := by
      intro c h
      rw [retExp_bind]
      have : (fun a (h' : List Ev) ↦ retExp (fun v _ ↦ G v) h' [] (ret (c :: a))) =
          fun a _ ↦ G (c :: a) := by
        funext a h'; simp [retExp]
      rw [this]
      exact retExp_sampleN (fun v ↦ G (c :: v)) n h []
    simp only [hin]
    rw [pow_succ, ← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card E : ENNReal)⁻¹ ^ n)]
    congr 1
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ E).sum_comp]
    exact Fintype.sum_congr _ _ fun cf ↦ by simp [Fin.consEquiv, List.ofFn_succ]

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirProb

section ScopeLvmFrontCommitDoom
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/CommitDoom.lean` (formal rev 40f877dc) as `LvmFrontCommitDoom` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.CommitDoom

  The doom the stack's commitment creates: no stack the committed word binds satisfies the
  leanISA instance's relation. Its definition on histories, and the specification of the
  program's first two phases (the announced sizes and the stack's root) that creates it.
-/





/-!
# The commitment's doom

Steps 1 and 2 of the verifier program (`readAnnouncedSizes`, `commitStack`; `verify_execution`,
`crates/verifier/src/lib.rs:219-237` at leanVM `40f877dc`) read
the announced sizes and the stack's root. Before the root, nothing is at stake: the doom is
false, so no group of challenges is charged. The root creates the doom `CommitDoom`: for the sizes
`s` the layout was built from, no candidate of the committed word `W₀` (`Candidates`, at the
Johnson threshold `A μ R`, a parameter) satisfies `M3Holds` of the leanISA instance at `s` for the
public input `input`.

* `firstWord h`: the word of the first commitment of a history, the stack's (commitment `0`).
* `CommitDoom prog input A (layout, ρ) h`: the doom after the root, for the value
  `(layout, ρ)` `readAnnouncedSizes` returned.
* `readSizesSpec`, `commitStackSpec`: the specifications of the two steps, from no doom; the
  second ends in `CommitDoom`. They compose with `Spec.bind` as the program does:
  `readSizesSpec.bind fun a ↦ (commitStackSpec a).bind fun _ ↦ …`.

The doom quantifies over the candidates; it says nothing about which candidate the prover had
in mind. Its negation, at the end of a run, is the knowledge statement: some candidate satisfies
the relation, and it is the extractor's output.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

section

/-- The word of the first commitment of a history. -/
def firstWord (h : List Ev) : Option Word := (commits h).head?.map (·.2.2)

/-- The commitments of a concatenation. -/
theorem commits_append_hist (h l : List Ev) : commits (h ++ l) = commits h ++ commits l := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

/-- The first commitment of a history extended past it is unchanged. -/
theorem firstWord_append {h : List Ev} {W : Word} (hW : firstWord h = some W) (l : List Ev) :
    firstWord (h ++ l) = some W := by
  unfold firstWord at hW ⊢
  rw [commits_append_hist]
  rcases hc : commits h with _ | ⟨c, cs⟩
  · simp [hc] at hW
  · simpa [hc] using hW

-- lvm (WP-2) cut: `CommitDoom` and `CommitDoom.append` (the doom over the leanISA instance
-- `leanIsaInstance prog s` and `verifierLayout`, a leanISA seam) and `readSizesSpec` (over the
-- leanISA verifier's `readAnnouncedSizes`). The generic form of the doom is `HDoom cands
-- (Seam.commit I) input` (`LvmFrontBusSpec`); `commitStackSpec` is stated for any postcondition.

variable {εmax T : ENNReal}

/-- **The stack's root**: from no doom to the commitment's doom. The boundary after the root
carries the follower's lead `T`, so `T ≤ εmax`. -/
noncomputable def commitStackSpec (Post : Unit → List Ev → Prop) (logN logInvRate : ℕ)
    (hT : T ≤ εmax) :
    Spec (commitStack logN logInvRate) (fun _ ↦ False) Post εmax 0 T :=
  Spec.bind (Spec.dead : Spec _ _ (fun _ _ ↦ False) εmax 0 0) fun config ↦ by
    cases config with
    | nil => exact Spec.fail
    | cons level _ =>
      exact Spec.commitP _ _ (fun _ _ h _ ↦ h.elim) hT

end
end LeanVM.Protocol.EndToEnd.Front

end ScopeLvmFrontCommitDoom

section ScopeLvm6VQueries
-- New for lvm6 (WP-V1, part 2): `VS_queries`: the executable `V_S` front asks at most `2 + qOf` queries on
-- every proof and every oracle, `qOf` the schedule's query count by a static walk; `P18`'s fixed part with
-- §6.3's core is 4,166 (+ `q₀` and the seed), kernel-checked.


/-!
# The query bound of `V_S`

**`PQ L`**: the schedule read as a static count. The state is the shapes of the caps read so far and the
number of positions; a draw costs 1 (its position update is applied to a dummy list: only the count
matters), an opening of commitment `i` costs `positions · (1 + ht − lv)` with the shape of the `i`-th cap.
`qOf L s` is the count of the schedule `s` from no caps and no positions.

**`VS6_queries`**: `((VS6 sh F vk c π).queries H).length ≤ 2 + qOf sh.levs sh.sched`, for every decision,
proof and oracle (the run may stop early; it never asks more). By a simulation over the shared expansion
(`QSim`), as in `Lvm6VEq`; the draws' position updates are length-uniform (`LenU`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast

/-- The static state: cap shapes and the number of positions. -/
abbrev QA : Type := List (Nat × Nat) × Nat

/-- **The schedule as a static query count.** -/
def PQ (L : List Lev) : Prims (QA → Nat × QA) where
  skip := fun a => (0, a)
  seq := fun f g a => ((f a).1 + (g (f a).2).1, (g (f a).2).2)
  rd := fun _ a => (0, a)
  draw := fun _ upd a => (1, (a.1, (upd (List.replicate a.2 0) 0).length))
  cap := fun ht w a => (0, (a.1 ++ [(ht, w)], a.2))
  reset := fun a => (0, (a.1, 0))
  opn := fun i a => (match a.1[i]? with
    | some (ht, w) => a.2 * (1 + (ht - capOfL L ht w))
    | none => 0, a)

/-- The query count of a schedule. -/
def qOf (L : List Lev) (s : List Item) : Nat := ((PQ L).walk L s ([], 0)).1

/-- The static state of a driver state. -/
def absOf (ns : NS) : QA := (ns.caps.map fun c => (c.2.1, c.2.2), ns.ps.length)

/-- A position update whose result's length depends on the input's length only. -/
def LenU (upd : List Nat → Nat → List Nat) : Prop :=
  ∀ ps ps' N N', ps.length = ps'.length → (upd ps N).length = (upd ps' N').length

theorem lenU_keep : LenU keepPs := fun _ _ _ _ h => h

theorem lenU_add (ht cnt : Nat) : LenU (addPs ht cnt) := fun _ _ _ _ h => by
  simp [addPs, posList, h]

section Q

variable (π : ByteArray) (L : List Lev) (H : ByteArray → Digest)

/-- **Query simulation**: from every state of static state `a`, the driver step asks at most the static
cost plus what its continuation asks from the static state after it. -/
def QSim (nf : NStep) (f : QA → Nat × QA) : Prop :=
  ∀ a kN B, (∀ ns, absOf ns = (f a).2 → ((kN ns).queries H).length ≤ B) →
    ∀ ns, absOf ns = a → ((nf ns kN).queries H).length ≤ (f a).1 + B

theorem qsim_skip : QSim H (PN π L).skip (PQ L).skip := fun _ _ _ hk ns ha => by
  simpa [PN, PQ] using hk ns ha

theorem qsim_seq {nf ng : NStep} {f g : QA → Nat × QA} (hf : QSim H nf f) (hg : QSim H ng g) :
    QSim H ((PN π L).seq nf ng) ((PQ L).seq f g) := fun a kN B hk ns ha => by
  have := hf a (fun ns' => ng ns' kN) ((g (f a).2).1 + B) (fun ns' ha' => hg _ kN B hk ns' ha') ns ha
  simp only [PN, PQ]
  omega

theorem qsim_rd (w : Nat) : QSim H ((PN π L).rd w) ((PQ L).rd w) := fun a kN B hk ns ha => by
  simp only [PN, PQ]
  split
  · simp [OProg.queries]
  · simpa using hk _ (by subst ha; rfl)

theorem qsim_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) (hu : LenU upd) :
    QSim H ((PN π L).draw chk upd) ((PQ L).draw chk upd) := fun a kN B hk ns ha => by
  simp only [PN, PQ]
  split
  · simp only [OProg.queries, List.length_cons]
    split
    · rw [Nat.add_comm]
      refine Nat.add_le_add_left (hk _ ?_) 1
      subst ha
      exact Prod.ext rfl (hu _ _ _ _ (by simp [absOf]))
    · simp [OProg.queries]
  · simp [OProg.queries]

theorem qsim_cap (ht w : Nat) : QSim H ((PN π L).cap ht w) ((PQ L).cap ht w) := fun a kN B hk ns ha => by
  simp only [PN, PQ]
  split
  · simp [OProg.queries]
  · simpa using hk _ (by subst ha; simp [absOf, PQ])

theorem qsim_reset : QSim H (PN π L).reset (PQ L).reset := fun a kN B hk ns ha => by
  simpa [PN, PQ] using hk _ (by subst ha; simp [absOf, PQ])

theorem climbN_q : ∀ (m : Nat) (d : Digest) (q off : Nat) (k : Digest → Nat → OProg Bool) (B : Nat),
    (∀ top off', ((k top off').queries H).length ≤ B) → ((climbN π m d q off k).queries H).length ≤ m + B := by
  intro m
  induction m with
  | zero => intro d q off k B hk; simpa [climbN] using hk d off
  | succ m ih =>
    intro d q off k B hk
    simp only [climbN]
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      exact le_trans (Nat.succ_le_succ (ih _ _ _ k B hk)) (by omega)

theorem openN_q (co ht lv lb : Nat) : ∀ (ps : List Nat) (off : Nat) (k : Nat → List Nat → OProg Bool) (B : Nat),
    (∀ off' os, ((k off' os).queries H).length ≤ B) →
    ((openN π co ht lv lb ps off k).queries H).length ≤ ps.length * (1 + (ht - lv)) + B := by
  intro ps
  induction ps with
  | nil => intro off k B hk; simpa [openN] using hk off []
  | cons p ps ih =>
    intro off k B hk
    simp only [openN]
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons, List.length_cons]
      have := climbN_q π H (ht - lv) (H (π.extract off (off + lb))) (p % 2 ^ ht) (off + lb)
        (fun top off' => if capHit π co ht lv p top then
          openN π co ht lv lb ps off' (fun off'' os => k off'' (off :: os)) else .ret false)
        (ps.length * (1 + (ht - lv)) + B) (fun top off' => by
          split
          · exact ih _ _ B (fun _ _ => hk _ _)
          · simp [OProg.queries])
      rw [Nat.succ_mul]
      omega

theorem qsim_open (i : Nat) : QSim H ((PN π L).opn i) ((PQ L).opn i) := fun a kN B hk ns ha => by
  subst ha
  simp only [PN, PQ, absOf, List.getElem?_map]
  rcases hc : ns.caps[i]? with _ | ⟨co, ht, w⟩
  · simp [OProg.queries]
  · simp only [Option.map_some]
    exact openN_q π H co ht _ _ ns.ps ns.off _ B fun off' os => hk _ rfl

theorem qsim_rep {nf : NStep} {f : QA → Nat × QA} (hf : QSim H nf f) :
    ∀ m, QSim H ((PN π L).rep nf m) ((PQ L).rep f m)
  | 0 => qsim_skip π L H
  | m + 1 => qsim_seq π L H hf (qsim_rep hf m)

theorem qsim_posRest (ht : Nat) : ∀ cs, QSim H ((PN π L).posRest ht cs) ((PQ L).posRest ht cs)
  | [] => qsim_skip π L H
  | _ :: cs => qsim_seq π L H (qsim_draw π L H _ _ (lenU_add _ _)) (qsim_posRest ht cs)

theorem qsim_item (it : Item) : QSim H ((PN π L).item L it) ((PQ L).item L it) := by
  cases it with
  | E k => exact qsim_rep π L H (qsim_rd π L H 16) _
  | K k => exact qsim_rep π L H (qsim_rd π L H 8) _
  | cap i => exact qsim_cap π L H _ _
  | G g => exact qsim_seq π L H (qsim_rd π L H 8) (qsim_draw π L H _ _ lenU_keep)
  | D k => exact qsim_rep π L H (qsim_draw π L H _ _ lenU_keep) k
  | B => exact qsim_draw π L H _ _ lenU_keep
  | pos i g =>
    exact qsim_seq π L H (qsim_reset π L H) (qsim_seq π L H (qsim_rd π L H 8)
      (qsim_seq π L H (qsim_draw π L H _ _ (lenU_add _ _)) (qsim_posRest π L H _ _)))
  | «open» i => exact qsim_open π L H i

theorem qsim_walk : ∀ s, QSim H (driveN π L s) ((PQ L).walk L s)
  | [] => qsim_skip π L H
  | it :: s => qsim_seq π L H (qsim_item π L H it) (qsim_walk s)

end Q

/-- **`VS_queries`**: the executable `V_S` front asks at most `2 + qOf` queries, for every decision,
proof and oracle. -/
theorem VS6_queries (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof)
    (H : ByteArray → Digest) : ((VS6 sh F vk c π).queries H).length ≤ 2 + qOf sh.levs sh.sched := by
  unfold VS6
  split
  · split
    · simp only [OProg.queries, List.length_cons]
      have := qsim_walk π sh.levs H sh.sched ([], 0) (fun ns => OProg.ret (F π ns.acc && decide (π.size ≤ ns.off))) 0
        (fun _ _ => by simp [OProg.queries])
        ⟨hdrLen sh, ByteArray.empty, H (Lvm.digestBytes (H q0Q) ++ π.extract 0 (hdrLen sh)),
          [], [], [], 0⟩ rfl
      unfold qOf
      omega
    · simp [OProg.queries]
  · simp [OProg.queries]

end Lvm6.V

end ScopeLvm6VQueries

section ScopeLvm6VS1Drv
-- New for lvm6 (VS1): the driver's draws without the 192-bit answer number where the schedule ignores it, the proof
-- of work on the answer's lane 2, and the cap index by shifts (`VS6H = VS6`).


/-!
# VS1: the driver's draws and cap comparisons

`PN`'s `draw chk upd` builds `N = answerBits a` (two GMP products and sums) for every draw and tests `chk N`. For the
schedule's `D` and `B` draws `chk = tt` and `upd = keepPs` ignore `N` (`drawTT`); for its ground groups `G g` the
check `pw g N` (`N < 2 ^ (192 - g)`, a GMP power) is the answer's lane 2 shifted right by `64 - g` (`pwA`, for
`g ≤ 64`). `capHit` computes `2 ^ ht`, `2 ^ (ht - lv)` and `2 ^ lv` per opened position; `capHitH` and `openNH` shift.

* `drawTT` (`drawTT_eq`), `pwA` (`pwA_eq`), `drawG` (`drawG_eq`);
* `capHitH` (`capHitH_eq`), `openNH` (`openNH_eq`), `PNH` (`PNH_eq : PNH π L = PN π L`);
* `itemH`, `walkH` (`walkH_eq`: the schedule's walk at `PN`); **`VS6H`**, **`VS6H_eq : VS6H = VS6`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast

/-! ## Draws -/

/-- `PN`'s draw at `tt` and `keepPs`: the answer is the new state, nothing else is read off it. -/
def drawTT : NStep := fun ns k =>
  if 32 + ns.buf.size ≤ queryCap then
    .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
      k { ns with st := a, buf := ByteArray.empty, acc := .draw a :: ns.acc }
  else .ret false

theorem drawTT_eq (π : ByteArray) (L : List Lev) : (PN π L).draw tt keepPs = drawTT := by
  funext ns k
  simp only [PN, tt, keepPs, drawTT, ite_true]

/-- **The proof of work on lane 2**: for `g ≤ 64`, `answerBits a < 2 ^ (192 - g)` iff lane 2 is below `2 ^ (64 - g)`. -/
def pwA (g : Nat) (a : Digest) : Bool :=
  if g ≤ 64 then Lvm.u64At (Lvm.digestBytes a) 16 >>> (64 - g) == 0 else pw g (Lvm.answerBits a)

theorem u64At_lt' (b : ByteArray) (o : Nat) : Lvm.u64At b o < 2 ^ 64 := by
  unfold Lvm.u64At; exact UInt64.toNat_lt _

theorem pwA_eq (g : Nat) (a : Digest) : pwA g a = pw g (Lvm.answerBits a) := by
  unfold pwA
  split
  · rename_i hg
    have h0 := u64At_lt' (Lvm.digestBytes a) 0
    have h8 := u64At_lt' (Lvm.digestBytes a) 8
    have hp : (2 : Nat) ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by rw [← Nat.pow_add]; congr 1; omega
    have hK : 0 < (2 : Nat) ^ (64 - g) := Nat.two_pow_pos _
    simp only [pw, Lvm.answerBits, hp, Nat.shiftRight_eq_div_pow]
    generalize (2 : Nat) ^ (64 - g) = K at hK ⊢
    generalize Lvm.u64At (Lvm.digestBytes a) 0 = x0 at h0 ⊢
    generalize Lvm.u64At (Lvm.digestBytes a) 8 = x8 at h8 ⊢
    generalize Lvm.u64At (Lvm.digestBytes a) 16 = x16
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Nat.div_eq_zero_iff]
    omega
  · rfl

/-- `PN`'s draw at `pw g` and `keepPs` by `pwA`. -/
def drawG (g : Nat) : NStep := fun ns k =>
  if 32 + ns.buf.size ≤ queryCap then
    .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
      if pwA g a then k { ns with st := a, buf := ByteArray.empty, acc := .draw a :: ns.acc }
      else .ret false
  else .ret false

theorem drawG_eq (π : ByteArray) (L : List Lev) (g : Nat) : (PN π L).draw (pw g) keepPs = drawG g := by
  funext ns k
  simp only [PN, keepPs, drawG, pwA_eq]

/-! ## Cap comparisons -/

/-- `capHit` by shifts. -/
def capHitH (π : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := (p % (1 <<< ht)) >>> (ht - lv)
  decide (idx < 1 <<< lv) && decide (Lvm.digestAt π (co + 32 * idx) = top)

theorem capHitH_eq : capHitH = capHit := by
  funext π co ht lv p top
  simp only [capHitH, capHit, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]

/-- `openN` over `capHitH`. -/
def openNH (π : ByteArray) (co ht lv lb : Nat) : List Nat → Nat → (Nat → List Nat → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN π (ht - lv) d₀ (p % (1 <<< ht)) (off + lb) fun top off' =>
        if capHitH π co ht lv p top then openNH π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

theorem openNH_eq : openNH = openN := by
  funext π co ht lv lb ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext off k
    simp only [openNH, openN, ih, capHitH_eq, Nat.one_shiftLeft]

/-- `PN` with `openNH`. -/
def PNH (π : ByteArray) (L : List Lev) : Prims NStep :=
  { PN π L with
    opn := fun i ns k =>
      match ns.caps[i]? with
      | none => .ret false
      | some (co, ht, w) =>
        openNH π co ht (capOfL L ht w) (8 * min (occL L ht w) w) ns.ps ns.off fun off' os =>
          k { ns with off := off', acc := .rows i ns.ps w (occL L ht w) (8 * min (occL L ht w) w) os :: ns.acc } }

theorem PNH_eq (π : ByteArray) (L : List Lev) : PNH π L = PN π L := by
  simp only [PNH, PN, openNH_eq]
  rfl

/-! ## The walk -/

/-- One item at `PNH`, with `drawTT` and `drawG`. -/
def itemH (π : ByteArray) (L : List Lev) : Item → NStep
  | .G g => (PNH π L).seq ((PNH π L).rd 8) (drawG g)
  | .D k => (PNH π L).rep drawTT k
  | .B => drawTT
  | it => (PNH π L).item L it

theorem itemH_eq (π : ByteArray) (L : List Lev) (it : Item) : itemH π L it = (PN π L).item L it := by
  cases it <;> simp only [itemH, Prims.item, PNH_eq, drawTT_eq, drawG_eq]

/-- The walk of a schedule at `itemH`. -/
def walkH (π : ByteArray) (L : List Lev) : List Item → NStep
  | [] => (PNH π L).skip
  | it :: r => (PNH π L).seq (itemH π L it) (walkH π L r)

theorem walkH_eq (π : ByteArray) (L : List Lev) : ∀ s, walkH π L s = (PN π L).walk L s
  | [] => by simp only [walkH, Prims.walk, PNH_eq]
  | it :: r => by simp only [walkH, Prims.walk, PNH_eq, itemH_eq, walkH_eq π L r]

/-- **`VS6` over `walkH`.** -/
def VS6H (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof) : OProg Bool :=
  if hdrLen sh ≤ π.size then
    if hdrOkWith leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh))
          fun st => walkH π sh.levs sh.sched ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

theorem VS6H_eq : VS6H = VS6 := by
  funext sh F vk c π
  simp only [VS6H, VS6, driveN, walkH_eq]

/-- **The header check at the magic `m`**. -/
def hdrOkWithM (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (nStar : Nat)
    (vk c : Digest) (x : ByteArray) : Bool :=
  (List.range 8).all (fun i => x.get! i == m.getD i 0) && decide (Lvm.digestAt x 88 = vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) &&
    decide (c = stmtWith leafS nodeS x)

theorem hdrOkWithM_magic6 : hdrOkWithM magic6 = hdrOkWith := rfl

/-- **The fast driver at the magic `m`**. -/
def VS6M (m : List UInt8) (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof) :
    OProg Bool :=
  if hdrLen sh ≤ π.size then
    if hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh))
          fun st => walkH π sh.levs sh.sched ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

theorem VS6M_magic6 : VS6M magic6 = VS6H := rfl

theorem get7_extract (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size) :
    (π.extract 0 n).get! 7 = π.data.getD 7 0 := by
  have h7 : 7 < π.data.size := by rw [ByteArray.size] at hs; omega
  have e : (π.extract 0 n).get! 7 = (π.extract 0 n).data[7]! := rfl
  rw [e, ByteArray.data_extract]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h7]
  rfl

theorem hdrOkWithM_ver (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest)
    (nStar : Nat) (vk c : Digest) (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size)
    (hv : π.data.getD 7 0 ≠ m.getD 7 0) :
    hdrOkWithM m leafS nodeS nStar vk c (π.extract 0 n) = false := by
  have h : ((List.range 8).all fun i => (π.extract 0 n).get! i == m.getD i 0) = false := by
    rw [List.all_eq_false]
    exact ⟨7, by simp, by rw [get7_extract π n hn hs]; simpa using hv⟩
  simp only [hdrOkWithM, h, Bool.false_and]

end Lvm6.V

end ScopeLvm6VS1Drv

section ScopeLvm6WhirGround
-- New for lvm6 (WP W1). The challenge field and its group rule as a parameter (`ChalIface`): a
-- group `G(g), D(k)` is a program `grp g k` returning `k + 1` values, specified by its count
-- `grpE` (`2^-g · |bad values| / |F|^(k+1)`); a bind `B` is `sep`. The deployed instance is F1's
-- `grp6`/`doomGrp6`/`doomSep6` (`Lvm6WhirE2`). `PwIface` and `card_pw_tuple`/`pwCount_le` are the
-- answer counts behind it (season 1's grind fact). `NoMv` is season 1's `NoMoves`
-- (`LvmWhirGroupEscape`, which v6 drops) under a new name.



/-!
# Groups of challenges (BLUEPRINT §1 "Field", §4; FORMAT6 §4; W1)

* `PwIface F`: answers `c : E` with values `dec c ∈ F`, the proof of work `pw g c`, `m` answers per
  value (`|E| = m |F|`) and the grind fact `card_pw`. `card_pw_tuple`, `pwCount_le`: the answer tuples
  with values in `S` that pass the work have measure at most `2^-g · |S| / |F|^(k+1)`.
* `grpE F g k P`: **a group's escape** for bad values `P ⊆ F^(k+1)`: `2^-g · |P| / |F|^(k+1)`.
* `ChalIface F`: **the challenge field and its group rule**: reads `rd`, the group `grp g k`, the bind
  `sep`, with `grpSpec` (from an invariant of the commitments to good values, escape `e` whenever the
  bad values count at most `e`, lead `0`) and `sepSpec` (the bind keeps an invariant).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
open scoped ENNReal

section

variable {α β : Type}

/-! ## Move-free programs (season 1's `NoMoves`) -/

/-- Every node of the program is a sample, an opening, a return or a rejection. -/
inductive NoMv : VerifierProgram α → Prop where
  | ret (a : α) : NoMv (VerifierProgram.ret a)
  | fail : NoMv VerifierProgram.fail
  | sample {k : E → VerifierProgram α} : (∀ c, NoMv (k c)) → NoMv (VerifierProgram.sample k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ rows, NoMv (k rows)) → NoMv (VerifierProgram.query i ps k)

theorem NoMv.after {p q : VerifierProgram α} (hp : NoMv p) :
    ∀ {l : List Ev}, p.after l = some q → NoMv q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp [VerifierProgram.after] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
    | query hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h

theorem NoMv.not_isMove {q : VerifierProgram α} (hq : NoMv q) : ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]

/-- The hypothesis of `Spec.ofNoMove`. -/
theorem NoMv.noMove {p : VerifierProgram α} (hp : NoMv p) :
    ∀ {h₀ l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove :=
  fun _ ha ↦ (hp.after ha).not_isMove

theorem NoMv.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoMv p)
    (hf : ∀ a, NoMv (f a)) : NoMv (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact NoMv.fail
  | sample _ ih => exact NoMv.sample ih
  | query _ ih => exact NoMv.query ih

theorem noMv_sampleE : NoMv sampleChallenge := NoMv.sample fun c ↦ NoMv.ret c

theorem noMv_queryP (i : ℕ) (ps : List ℕ) : NoMv (queryOpenings i ps) :=
  NoMv.query fun rows ↦ NoMv.ret rows

theorem noMv_sampleN : ∀ n, NoMv (sampleChallenges n)
  | 0 => NoMv.ret []
  | n + 1 => noMv_sampleE.bind fun _ ↦ (noMv_sampleN n).bind fun _ ↦ NoMv.ret _

theorem noMv_require (c : Prop) [Decidable c] : NoMv (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact NoMv.ret ()
  · exact NoMv.fail

/-- A read leaves the commitments. -/
theorem commits_append_read (h : List Ev) (x : E) : commits (h ++ [Ev.read x]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

end

/-! ## Proof of work on answers -/

/-- **Answers with a proof of work** (the facts behind a group's count): values of answers, the
proof of work, and the grind fact. -/
structure PwIface (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  /-- The challenge value of an answer (deployed: lanes 0–1, `e2OfE`). -/
  dec : E → F
  /-- The proof of work of `g` bits on an answer (deployed: `powOK g`, lane 2). -/
  pw : ℕ → E → Prop
  pwDec : ∀ g c, Decidable (pw g c)
  /-- The answers per value. -/
  m : ℕ
  card_E : Fintype.card E = m * Fintype.card F
  fiber : ∀ y : F, (univ.filter fun c : E ↦ dec c = y).card = m
  /-- The largest grind the fact covers. -/
  gmax : ℕ
  /-- **The grind fact**: at most `2^-g · m · |P|` answers pass `g` bits with a value in `P`. -/
  card_pw : ∀ g ≤ gmax, ∀ P : Finset F,
    (@Finset.card E (@Finset.filter E (fun c ↦ pw g c ∧ dec c ∈ P)
      (fun c ↦ @instDecidableAnd _ _ (pwDec g c) inferInstance) univ) : ℝ≥0∞) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (m * P.card)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (P : PwIface F)

instance PwIface.decPw (g : ℕ) : DecidablePred (P.pw g) := P.pwDec g

/-- The values of a list of answers. -/
def PwIface.decV {k : ℕ} (v : List E) : Fin k → F := fun i ↦ P.dec (v.getD i 0)

theorem PwIface.decV_ofFn {k : ℕ} (f : Fin k → E) :
    P.decV (List.ofFn f) = fun i ↦ P.dec (f i) := by
  funext i
  simp [PwIface.decV, List.getD_eq_getElem?_getD]

/-- **Answer tuples with values in `S`** that pass the proof of work: at most `2^-g m^(k+1) |S|`. -/
theorem card_pw_tuple {g : ℕ} (hg : g ≤ P.gmax) (k : ℕ) (S : Finset (Fin (k + 1) → F)) :
    ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card :
      ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) * S.card := by
  classical
  let s : (Fin (k + 1) → F) → Fin (k + 1) → Finset E := fun u i ↦
    if i = 0 then univ.filter fun c ↦ P.pw g c ∧ P.dec c ∈ ({u 0} : Finset F)
    else univ.filter fun c ↦ P.dec c = u i
  have hsub : (univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S) ⊆
      S.biUnion fun u ↦ Fintype.piFinset (s u) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_biUnion]
    refine ⟨_, hf.2.2, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      simp [s, hf.2.1]
    · simp [s, hi]
  have hcard : ∀ u, ((Fintype.piFinset (s u)).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := by
    intro u
    rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_succ]
    have h0 : ((s u 0).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m * 1) := by
      have := P.card_pw g hg {u 0}
      simpa [s] using this
    have hs : ∀ i : Fin k, ((s u i.succ).card : ℝ≥0∞) = P.m := by
      intro i
      simp only [s, Fin.succ_ne_zero, ↓reduceIte]
      exact_mod_cast P.fiber (u i.succ)
    simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one] at h0 ⊢
    calc ((s u 0).card : ℝ≥0∞) * (P.m : ℝ≥0∞) ^ k ≤ (2 : ℝ≥0∞)⁻¹ ^ g * P.m * (P.m : ℝ≥0∞) ^ k := by
          gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := by ring
  calc ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card : ℝ≥0∞)
      ≤ ((S.biUnion fun u ↦ Fintype.piFinset (s u)).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, ((Fintype.piFinset (s u)).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := Finset.sum_le_sum fun u _ ↦ hcard u
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring


open Classical in
/-- **The measure of the passing answer tuples** with values in `S`: `2^-g · |S| / |F|^(k+1)`. -/
theorem pwCount_le {g : ℕ} (hg : g ≤ P.gmax) (k : ℕ) (S : Finset (Fin (k + 1) → F)) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) *
        ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card :
          ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * S.card / (Fintype.card F : ℝ≥0∞) ^ (k + 1) := by
  have hF : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp
  have hm : (P.m : ℝ≥0∞) ≠ 0 := by
    intro h
    have := P.card_E
    have hE : 0 < Fintype.card E := Fintype.card_pos
    rw [Nat.cast_eq_zero.mp h, zero_mul] at this
    omega
  calc _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) *
          S.card) := by
        gcongr; exact card_pw_tuple P hg k S
    _ = (2 : ℝ≥0∞)⁻¹ ^ g * S.card / (Fintype.card F : ℝ≥0∞) ^ (k + 1) := by
        rw [P.card_E, Nat.cast_mul, ENNReal.mul_inv (Or.inl hm) (Or.inr hF), mul_pow,
          div_eq_mul_inv, ENNReal.inv_pow]
        have hmk : ((P.m : ℝ≥0∞)⁻¹) ^ (k + 1) * (P.m : ℝ≥0∞) ^ (k + 1) = 1 := by
          rw [← mul_pow, ENNReal.inv_mul_cancel hm (by simp), one_pow]
        calc (P.m : ℝ≥0∞)⁻¹ ^ (k + 1) * (Fintype.card F : ℝ≥0∞)⁻¹ ^ (k + 1) *
              ((2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) * S.card)
            = ((P.m : ℝ≥0∞)⁻¹ ^ (k + 1) * (P.m : ℝ≥0∞) ^ (k + 1)) *
                ((2 : ℝ≥0∞)⁻¹ ^ g * S.card * (Fintype.card F : ℝ≥0∞)⁻¹ ^ (k + 1)) := by ring
          _ = _ := by rw [hmk, one_mul]

/-! ## The challenge field and its group rule -/

open Classical in
/-- **A group's escape** for the bad values `P ⊆ F^(k+1)`: `2^-g · |P| / |F|^(k+1)`. -/
noncomputable def grpE (F : Type) [Fintype F] (g k : ℕ) (P : (Fin (k + 1) → F) → Prop) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1)

/-- The values of a group's list, as a tuple. -/
def gv {F : Type} [Zero F] {k : ℕ} (v : List F) : Fin k → F := fun i ↦ v.getD i 0

/-- **The challenge field and its group rule** (the first half of `OpeningIface`). -/
structure ChalIface (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  /-- The value of a read scalar. -/
  rd : E → F
  /-- The group `G(g), D(k)`: its `k + 1` values. -/
  grp : ℕ → ℕ → VerifierProgram (List F)
  /-- The bind `B`. -/
  sep : VerifierProgram Unit
  /-- The largest grind the rule covers. -/
  gmax : ℕ
  /-- **The group rule**: from an invariant of the commitments, the values are good, escape `e`. -/
  grpSpec : ∀ (g k : ℕ), g ≤ gmax → ∀ (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → F) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞), e < 1 →
    (∀ cs, Inv cs → grpE F g k (fun u ↦ ¬ Good u cs) ≤ e) →
    Spec (grp g k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) e 0 0
  /-- **The bind rule**: an invariant of the commitments survives. -/
  sepSpec : ∀ (Inv : List (ℕ × ℕ × Word) → Prop) (εmax T : ℝ≥0∞),
    Spec sep (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax T T

end Lvm6.Whir

end ScopeLvm6WhirGround

section ScopeLvm6VSched17
-- New for lvm6 (PORT17 L1): V1's FORMAT6 tables (`Lvm6VSched`) at the shape `P17` (FORMAT6 v2.6, P17-freeze §1.3,
-- §2.2): the levels, the fixed sub-schedules §6.1, §6.2, §6.6 at `M = 24`, and their counts, kernel-checked.


/-!
# The lvm6 schedule at `P17` (FORMAT6 v2.6 §5, §6) as data

`P17` has `N★ = 2^17` blocks, the tree batch `κ = 18` and the stack `M = 24`. The building blocks are `P18`'s
(`layer`, `R`, `foldR`, `lvl`, `s63core`, `s65`, `Lvm6VSched`); what `n` moves is written out here, transcribed
from FORMAT6 v2.6 (P17-freeze §2.2), not derived from `P18`'s:

* `levs17`: §5's levels `ht = 20, 19, 18, 17, 16`, caps `2^7, 2^6, 2^5, 2^5, 2^5`, the same openings;
* `s61P17`: §6.1 with `z₀ ∈ E^24` (`D(23)`);
* `s62P17`: §6.2 with `ρ ∈ E^17` (`D(16)`) and 15 eq-mode rounds a layer;
* `s66P17`: §6.6 with `ν = 18, 14, 10, 6`, level 4's final polynomial of 8 scalars, its position group at grind 18
  (no bind, freeze §2.3) and two tail rounds;
* `sched17 mid`: `s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17`.

The counts are FORMAT6 v2.6's table (P17-freeze §1.3), checked by `decide +kernel` (`counts_*_17`), with the
draws (`draws_17`), the level lookup (`levsOK_17`), the length rule (`fsLenOK_17`) and the static query count of
the fixed part with §6.3's core (`qOf_17`: 3,924).
-/

namespace Lvm6.V

/-- The levels of `P17` (3-level WHIR with `lv = [2, 2, 2]`, 32 lanes, `ws = [56, 38, 26]`). -/
def levs17 : List Lev :=
  [⟨21, 2, 32, 32, 56⟩, ⟨19, 2, 32, 32, 38⟩, ⟨17, 2, 64, 64, 26⟩]

/-- §6.1 at `P17`: the cap of level 0, a bind, the OOD point `z₀ ∈ E^22`, its value `y₀`. -/
def s61P17 : List Item := [.cap 0, .B, .G 17, .D 21, .E 1]

/-- One zero-RMFE Keccak layer: `eq` eq-mode rounds, eleven plain rounds, `t₀ t₁ t₂`, `β`. -/
def spLayerNoRmfe (eq : Nat) : List Item := rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- One zero-midstate `16:1` packed RMFE Keccak layer (`Shape.tape`): `E(47)`, `G(6)`, `eq` eq-mode
rounds, eleven plain rounds, `t₀ t₁ t₂`, `β`. -/
def treeLayerTape (eq : Nat) : List Item :=
  [.E 47, .G 6] ++ rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- §6.2 at `P17`: zero-midstate `16:1` packed RMFE tree batch (`D = 24, S = 1`, `Shape.tape`),
`ρ ∈ E^17`, 14 eq-mode rounds a layer (`κ = 18`, `packBits = 4`), 8 input-opening rounds (`4` low
row bits + `top` bit + `3` slot bits). -/
def s62P17 : List Item :=
  [.K 4, .G 5, .D 16, .E 8, .G 1, .E 21, .G 3, .D 4] ++ rep 24 (treeLayerTape 14) ++
    rep 8 (R 2 2) ++ [.E 64]

/-- The first opening uses five fold challenges at grind 9, pre-cap bind, and query grind 18. -/
def firstLevel17 : List Item :=
  rep 5 [.E 4, .G 9, .D 1] ++
    [.E 5, .B, .cap 1, .B, .G 16, .D 16, .E 1, .pos 0 18, .D 1, .open 0]

/-- The stack batching group at grind 13. -/
def s65P17 : List Item := [.B, .G 13, .D 32]

/-- §6.6 at `P17`: levels 0–2 with pre-cap and final binds and eight tail rounds. -/
def s66P17 : List Item :=
  firstLevel17 ++ rep 4 [.E 4, .G 9, .D 1] ++
    [.E 4, .B, .cap 2, .B, .G 16, .D 12, .E 1, .pos 1 17, .D 1, .open 1] ++
    rep 5 [.E 4, .G 9, .D 1] ++ [.E 261, .B, .pos 2 17, .open 2] ++ rep 8 (R 2 2)

/-- **The `P17` schedule**, with the sub-schedules of FORMAT6 §T (`mid`) between §6.2 and §6.5. -/
def sched17 (mid : List Item) : List Item := s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17

/-- §6.3 zero-RMFE multi-segment core at `P17` (`D = 3, S = 8`, `κ_s = 12`: 15 eq-mode rounds a layer,
8 output rounds, 8 input rounds). -/
def s63coreMulti : List Item :=
  [.G 4, .D 7, .E 1] ++ rep 3 (spLayerNoRmfe 15) ++ rep 8 (R 2 2) ++ [.E 1] ++ rep 8 (R 2 2) ++ [.E 64]

theorem levsOK_17 : levsOK levs17 = true := by decide +kernel

/-! ## Schedule counts, checked -/

theorem counts_61_17 :
    bytesOf levs17 s61P17 = 152 ∧ queriesOf levs17 s61P17 = 23 ∧ noncesOf s61P17 = 1 := by decide +kernel
theorem counts_62_17 :
    bytesOf levs17 s62P17 = 49672 ∧ queriesOf levs17 s62P17 = 679 ∧ noncesOf s62P17 = 659 := by decide +kernel
theorem counts_63core_17 :
    bytesOf levs17 s63coreMulti = 5520 ∧ queriesOf levs17 s63coreMulti = 105 ∧ noncesOf s63coreMulti = 98 := by decide +kernel
theorem counts_65_17 : bytesOf levs17 s65P17 = 8 ∧ queriesOf levs17 s65P17 = 34 ∧ noncesOf s65P17 = 1 := by decide +kernel
theorem counts_66_level0_17 :
    bytesOf levs17 firstLevel17 = 48984 ∧ queriesOf levs17 firstLevel17 = 1160 := by decide +kernel
theorem counts_66_17 :
    bytesOf levs17 s66P17 = 110552 ∧ queriesOf levs17 s66P17 = 2314 ∧ noncesOf s66P17 = 27 := by decide +kernel

/-- **The fixed part at `P17`**: 160,384 bytes, 3,050 queries, 688 nonces. -/
theorem counts_fixed_17 : bytesOf levs17 (sched17 []) = 160384 ∧ queriesOf levs17 (sched17 []) = 3050 ∧
    noncesOf (sched17 []) = 688 := by decide +kernel

/-- The draws of the three levels' positions: 10, 7, 4. -/
theorem draws_17 : levs17.map Lev.draws = [10, 7, 4] := by decide +kernel

/-- The length rule holds for `P17`'s fixed part with §6.3's multi-segment core in place of `mid`. -/
theorem fsLenOK_17 : fsLenOK levs17 (sched17 s63coreMulti) = true := by decide +kernel

/-- **`P17`'s count**: the fixed part with §6.3's multi-segment core asks 3,155 chain and opening
queries (`3,050 + 105`). -/
theorem qOf_17 : qOf levs17 (sched17 s63coreMulti) = 3155 := by decide +kernel

end Lvm6.V

end ScopeLvm6VSched17
