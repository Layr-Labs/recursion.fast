import LvmKeccakSymAdj
import PackedBundle0090Part2
import PackedBundle0121Part1
import LvmSelfEval
import PackedBundle0128Part1
import LvmDecideBase
import LvmE2QFieldCorrect

section BroadPackedBundle0128

section ScopeLvmE2QGad
-- New for lvm2 E2F (slice S1, E2F-Q; E2AC-DES §6 statement 14): the `E2` gadget rows of the builder and the
-- proof-of-work range row. Frozen on day 0; proofs E2F-Q's.

/-!
# `E2` gadgets and the proof-of-work range row

* **`C2`**: an `E2` value in the circuit, two `K` cells `(re, im)` (`C2.val`). **`gE2`**: the twin pair
  `e2 f false`, `e2 f true` on the operands' cells (`e2Args`), its value the cells at the pointer `(k, k + 1)`.
  **`gE2mul a b d = a·b + d`**, **`gE2lin k k' a b = a + k·b + k'`**; **`gE2mul_sem`**, **`gE2lin_sem`**: on a
  memory where the segments hold, the output is the `E2` value (statement 14).
* **`powRangeRows g bit v`**: the `BITS`-class auxiliary rows of one ground answer (E2AC-DES §1.4, ARCH-7 §2):
  `64 − g` Boolean rows `b_i·b_i + b_i = 0` and one recomposition row `Σ_i ⟨2^i⟩·b_i + v = 0` (`⟨2^i⟩ = x^i`,
  the word with bit `i`: the bits of `v`'s word in `K`'s polynomial basis). **`powRange_sem`**: if the rows hold
  at an iteration and the bits are free words, `v`'s word is below `2^(64 − g)`, so an answer whose lane 2 is `v` passes `powOK g` (`powOK_of_range`).
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-- **An `E2` value in the circuit**: two `K` cells, the coordinates on `1` and on `X`. -/
structure C2 where
  /-- The coordinate on `1`. -/
  re : Cell
  /-- The coordinate on `X`. -/
  im : Cell
  deriving DecidableEq, Repr, Inhabited

/-- The `E2` value of a pair of cells in a memory (each cell's constant coefficient). -/
def C2.val (M : Mem) (a : C2) : FE2 := ⟨(a.re.val M).c₀, (a.im.val M).c₀⟩

/-- The `K` operands of `E2` values, `re` then `im` each. -/
def e2Args (xs : List C2) : List Addr := xs.flatMap fun a => [a.re.addr, a.im.addr]

/-- **An `E2` twin pair**: rows `e2 f false`, `e2 f true` on `xs`; the result is the `K` cells `(k, k + 1)` at the
pointer. -/
def gE2 (f : E2Fn) (xs : List C2) : BM C2 := fun p =>
  (⟨kc p.k, kc (p.k + 1)⟩, [.row ⟨.e2 f false, .K, e2Args xs⟩, .row ⟨.e2 f true, .K, e2Args xs⟩])

/-- **`a·b + d` in `E2`.** -/
def gE2mul (a b d : C2) : BM C2 := gE2 .mul [a, b, d]

/-- **`a + k·b + k'` in `E2`** (`k ∈ K`, `k' ∈ E2` constants). -/
def gE2lin (k : FK) (k' : FE2) (a b : C2) : BM C2 := gE2 (.lin k k'.re k'.im) [a, b]

/-- **A twin pair's output** is the `E2` value of its function at its operands. -/
theorem gE2_sem (c : Ctx) (M : Mem) (p : Ptr) (f : E2Fn) (xs : List C2) (h : SegsHold c M p (gE2 f xs p).2) :
    (gE2 f xs p).1.val M = f.val fun o => (M.arg (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) o).c₀ := by
  obtain ⟨h0, h1, -⟩ := h
  have e0 : M.k p.k = (f.val fun o => (M.arg (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) o).c₀).coord false :=
    congrArg FE.c₀ (show M.res (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) = _ from h0)
  have e1 : M.k (p.k + 1) = (f.val fun o => (M.arg (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) o).c₀).coord true :=
    congrArg FE.c₀ (show M.res (rowInst (p.adv [.row ⟨.e2 f false, .K, e2Args xs⟩]) ⟨.e2 f true, .K, e2Args xs⟩) = _
      from h1)
  exact FE2.ext_coord e0 e1

/-- **Statement 14a: the `E2` product row.** On a memory where the gadget's segments hold, its output is `a·b + d`
in `E2`. Owner **E2F-Q**. -/
theorem gE2mul_sem (c : Ctx) (M : Mem) (p : Ptr) (a b d : C2) (h : SegsHold c M p (gE2mul a b d p).2) :
    (gE2mul a b d p).1.val M = a.val M * b.val M + d.val M :=
  gE2_sem c M p .mul [a, b, d] h

/-- **Statement 14b: the `E2` linear row.** On a memory where the gadget's segments hold, its output is
`a + k·b + k'` in `E2`. Owner **E2F-Q**. -/
theorem gE2lin_sem (c : Ctx) (M : Mem) (p : Ptr) (k : FK) (k' : FE2) (a b : C2)
    (h : SegsHold c M p (gE2lin k k' a b p).2) :
    (gE2lin k k' a b p).1.val M = a.val M + FE2.ofK k * b.val M + k' :=
  gE2_sem c M p (.lin k k'.re k'.im) [a, b] h

end Lvm.Loop.Build

namespace Lvm.Typed

open Lvm.Loop

/-- **The proof-of-work range rows** of one ground answer: for each `i < 64 − g` the Boolean row
`bit_i·bit_i + bit_i = 0`, then the recomposition row `Σ_i ⟨2^i⟩·bit_i + v = 0` (`⟨2^i⟩ = x^i`; characteristic 2). -/
def powRangeRows (g : ℕ) (bit : ℕ → AOp) (v : AOp) : List ARow :=
  (List.range (64 - g)).map (fun i ↦ ⟨[(0, bit i, 1), (1, bit i, 1), (2, bit i, 1)]⟩) ++
    [⟨((List.range (64 - g)).map fun i ↦ (2, bit i, FE.ofK ⟨UInt64.ofNat (2 ^ i)⟩)) ++ [(3, v, 1)]⟩]

/-- A Boolean word: `b·b + b = 0` in `K` makes `b` a bit. -/
theorem pr_bit {b : FK} (h : b * b + b = 0) : b = 0 ∨ b = 1 := by
  have h' : b * (b + 1) = 0 := by rw [mul_add, mul_one]; exact h
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right; have := eq_neg_of_add_eq_zero_left h1; rw [this]; rfl

/-- The word with only bit `i` (`i < 64`). -/
theorem pr_pow_val {i : ℕ} (hi : i < 64) : kToNat (⟨UInt64.ofNat (2 ^ i)⟩ : FK) = 2 ^ i := by
  simp only [kToNat, UInt64.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hi)

/-- **A sum of distinct powers of `x` times bits is a word below `2^n`.** -/
theorem pr_sum_lt (b : ℕ → FK) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∀ n ≤ 64, kToNat (((List.range n).map fun i ↦ (⟨UInt64.ofNat (2 ^ i)⟩ : FK) * b i).sum) < 2 ^ n
  | 0, _ => by simp [kToNat]; rfl
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have ih := pr_sum_lt b hb n (by (clear * - n hn; omega))
    have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by (clear * - n b; omega))
    rcases hb n with h | h
    · rw [h, mul_zero, add_zero]; exact ih.trans hpow
    · rw [h, mul_one]
      change ((_ : UInt64) ^^^ _).toNat < _
      rw [UInt64.toNat_xor]
      refine Nat.xor_lt_two_pow (ih.trans hpow) ?_
      have := pr_pow_val (i := n) (by (clear * - n b hn; omega))
      simp only [kToNat] at this
      rw [this]; exact hpow

/-- **Statement 14c: the range row.** If the range rows hold at iteration `j`, the bits are free words and `v` is
a `K` value, then `v`'s word is below `2^(64 − g)`. Owner **E2F-Q**. -/
theorem powRange_sem (lay : Lay) (z : ℕ → FK) (j g : ℕ) (hg : g ≤ 64) (bit : ℕ → AOp) (v : AOp)
    (hbit : ∀ i, ∃ b s, bit i = .word b s) (hv : FE.ofK (aopVal lay z j v).c₀ = aopVal lay z j v)
    (h : ∀ r ∈ powRangeRows g bit v, ARowHolds lay z j r) :
    kToNat (aopVal lay z j v).c₀ < 2 ^ (64 - g) := by
  set n := 64 - g with hn
  -- the bits
  have hb : ∀ i < n, ∃ w : FK, aopVal lay z j (bit i) = FE.ofK w ∧ (w = 0 ∨ w = 1) := by
    intro i hi
    obtain ⟨bb, ss, hbi⟩ := hbit i
    have hr := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    simp only [ARowHolds, aRowMat, List.filter_cons, List.filter_nil] at hr
    simp only [beq_self_eq_true, if_true, Nat.reduceBEq, Bool.false_eq_true, if_false, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] at hr
    rw [hbi] at hr ⊢
    refine ⟨z (bb + ss * j), rfl, pr_bit ?_⟩
    have h2 : FE.ofKRingHom (z (bb + ss * j) * z (bb + ss * j) + z (bb + ss * j)) = FE.ofKRingHom 0 := by
      rw [map_add, map_mul, map_zero]; exact hr
    exact congrArg FE.c₀ h2
  choose! w hw hw01 using hb
  -- the recomposition
  have hr := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp only [ARowHolds, aRowMat, List.filter_append, List.filter_cons, List.filter_nil] at hr
  simp [List.filter_map, Function.comp_def, List.map_map] at hr
  have hV : aopVal lay z j v = ((List.range n).map fun x ↦
      FE.ofK ⟨UInt64.ofNat (2 ^ x)⟩ * aopVal lay z j (bit x)).sum := (lh_c2 hr).trans rfl
  set b : ℕ → FK := fun i ↦ if i < n then w i else 0 with hbdef
  have hsum : ((List.range n).map fun x ↦ FE.ofK ⟨UInt64.ofNat (2 ^ x)⟩ * aopVal lay z j (bit x)).sum =
      FE.ofKRingHom (((List.range n).map fun x ↦ (⟨UInt64.ofNat (2 ^ x)⟩ : FK) * b x).sum) := by
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx' := List.mem_range.mp hx
    simp only [Function.comp_apply, map_mul, hbdef, if_pos hx', hw x hx']
    rfl
  rw [hV, hsum]
  exact pr_sum_lt b (fun i ↦ by
    simp only [hbdef]; split
    · exact hw01 i (by assumption)
    · exact Or.inl rfl) n (by (clear * - n g hg; omega))

end Lvm.Typed

end ScopeLvmE2QGad

section ScopeLvmE2QBuild
-- New for lvm2 E2F (slice S1, E2F-Q): the `E2` builder primitives the front gadgets use, with their semantics.

-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmE2QBuildOff`, outside its import closure.)

/-!
# `E2` builder primitives

On `C2` values (two `K` cells, `LvmE2QGad`), from the twin rows `gE2mul`/`gE2lin` and `K` rows:

* `add2 a b = a + b`, `scale2 k a = k·a` (`k ∈ K` constant), `const2 k x = k` (`k ∈ E2` constant, from any
  `C2` value `x`), `copy2 a = a`: one twin pair each (`gE2lin`'s characteristic-2 tricks, as `LvmQBuild`'s `add`,
  `scale`, `const`, `copy`).

Each has its `_sem` lemma on a memory where the segments hold.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

theorem fk_add_self (a : FK) : a + a = 0 := by
  cases a with
  | mk v => show FK.mk (v ^^^ v) = FK.mk 0; rw [UInt64.xor_self]

/-- `a + b`. -/
def add2 (a b : C2) : BM C2 := gE2lin 1 0 a b

/-- The constant `k ∈ E2`, from any value `x` (`x + x + k`). -/
def const2 (k : FE2) (x : C2) : BM C2 := gE2lin 1 k x x

theorem add2_sem (c : Ctx) (M : Mem) (p : Ptr) (a b : C2) (h : SegsHold c M p (add2 a b p).2) :
    (add2 a b p).1.val M = a.val M + b.val M := by
  rw [add2, gE2lin_sem c M p 1 0 a b h]
  rw [show FE2.ofK 1 = 1 from rfl, one_mul, add_zero]

theorem const2_sem (c : Ctx) (M : Mem) (p : Ptr) (k : FE2) (x : C2) (h : SegsHold c M p (const2 k x p).2) :
    (const2 k x p).1.val M = k := by
  rw [const2, gE2lin_sem c M p 1 k x x h, show FE2.ofK 1 = 1 from rfl, one_mul]
  have h2 : (x.val M) + x.val M = 0 := by
    apply FE2.ext_coord <;> simp only [FE2.add_def, FE2.coord_false, FE2.coord_true] <;>
      exact fk_add_self _
  rw [h2, zero_add]

end Lvm.Loop.Build

end ScopeLvmE2QBuild
end BroadPackedBundle0128

section BroadPackedBundle0138Part1
section ScopeLvmE2QPow
-- New for lvm2 E2F (slice S1, E2F-QH2): the proof-of-work rows of the front's ground answers: one auxiliary block
-- (`powRangeRows`, `LvmE2QGad`) per answer, its operand lane 2 of the answer (a stream `K` cell); the lemma from the
-- rows to V's `powOKR g c` on the answer `V` reads there (E2F-LEAD's review action 2).

-- (GOLF2: 1 declarations that `certified` does not use moved verbatim to `LvmE2QInstOff`, outside its import closure.)

/-!
# The PoW blocks (`powBlk`, `powBlks`)

An `E2` ground challenge (V's `sampleG g`) is lanes 0–1 of the `E` answer `c = feAt Σ (8 q)` at answer lane `q`;
V requires `powOKR g c`. The circuit adds, per answer, the auxiliary block `powBlk g bw q`: `powRangeRows g` on the
free bit words `bw … bw + 63 − g` and the operand `v = ` the stream cell `q + 2` (lane 2).

* **`powBlks bw as`**: the blocks of the answers `as = [(q, g)]`, bit words consecutive from `bw`
  (`powWords as` of them).
* **`powBlk_ok`**: if the block's rows hold and the stream cell `q + 2` is lane 2 of `c`, then `powOKR g c`.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Typed

/-- **The PoW block of one answer** at lane `q` (`g` bits), its bits the free words `bw + i`. -/
def powBlk (g bw q : Nat) : ABlk :=
  ⟨0, powRangeRows g (fun i => .word (bw + i) 0) (.cell ⟨.K, q + 2, []⟩)⟩

end Lvm.Q2

end ScopeLvmE2QPow

section ScopeLvmE2QWKit
-- New for lvm2 E2F (slice S1, E2F-QH2): the `E2` gadget kit of the front's arithmetic (wire, slots, `KS` link):
-- `C2` values from stream lanes, field gadgets on twin rows, sums, dots, `eq` tables, the `E2` sumcheck round with
-- its nonce lane. Generic in the stream offsets (reused by the S2GT circuit).

/-!
# The `E2` gadget kit

Every gadget is a `BM` program on `C2` values (two `K` cells, `LvmE2QGad`), built from the twin rows
`gE2mul`/`gE2lin` (`LvmE2QGad`, `LvmE2QBuild`):

* **stream scalars**: an `E2` scalar of the transcript is two `K` lanes `(re, im)`; at lane `q` it is the value
  `ld2 q = (kc q, kc (q + 1))` (no row); an `E2` challenge at answer lane `q` is `ld2 q` too (lanes 0–1 of the
  answer), its proof-of-work lane is `q + 2`;
* **field gadgets** (the `E3` template kit's names with a `2`): `g2Mul a b d = a·b + d`, `g2Add`, `g2One a = a + 1`,
  `g2Zero a = 0`, `g2Lin`, `mapB`, `g2Sum`, `g2Dot`, `g2EqTab` (`eqKernel`'s table), `g2Prod`;
* **`scRound2 q claim`**: one round of `V`'s `sumcheckD _ claim 3` (`roundPolyD 3 claim none`, then `sampleG`): the
  message `c₀, c₂` at lanes `q … q + 3`, the nonce at `q + 4`, the challenge at `q + 5` (PoW lane `q + 7`); the
  next claim `c₀ + r·(claim + c₂) + r²·c₂`. Rounds are `14` lanes apart (`5` header + `5` message + `4` answer).
* **`sc2 R q claim`**: `R` rounds from lane `q`; `sc2Pow R q`: their PoW lanes.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Values from the stream -/

/-- The `E2` scalar at lanes `q, q + 1`. -/
def ld2 (q : Nat) : C2 := ⟨kc q, kc (q + 1)⟩

/-- A `K` cell as an `E2` value (`im` a `K` zero cell `z`). -/
def kC2 (b z : Cell) : C2 := ⟨b, z⟩

/-! ## Field gadgets -/

/-- `a·b + d`. -/
def g2Mul (a b d : C2) : BM C2 := gE2mul a b d

/-- `a + k·b + k'`. -/
def g2Lin (k : FK) (k' : FE2) (a b : C2) : BM C2 := gE2lin k k' a b

/-- `a + b`. -/
def g2Add (a b : C2) : BM C2 := gE2lin 1 0 a b

/-- `a + 1`. -/
def g2One (a : C2) : BM C2 := gE2lin 0 1 a a

/-- `0` (`a + a`). -/
def g2Zero (a : C2) : BM C2 := gE2lin 1 0 a a

/-- The constant `k` (`a + a + k`). -/
def g2Const (k : FE2) (a : C2) : BM C2 := gE2lin 1 k a a

/-- `f` on every element, in order. -/
def mapB {α β : Type} (f : α → BM β) : List α → BM (List β)
  | [] => pure []
  | a :: as => f a >>= fun b => mapB f as >>= fun bs => pure (b :: bs)

/-- `s + c₀ + c₁ + …`. -/
def g2Sum : C2 → List C2 → BM C2
  | s, [] => pure s
  | s, c :: cs => g2Add s c >>= fun s' => g2Sum s' cs

/-- `acc + Σ a·b`. -/
def g2Dot : C2 → List (C2 × C2) → BM C2
  | acc, [] => pure acc
  | acc, (a, b) :: r => g2Mul a b acc >>= fun acc' => g2Dot acc' r

/-- `acc·x₀·x₁ ⋯` (`z` a zero). -/
def g2Prod (z : C2) : C2 → List C2 → BM C2
  | acc, [] => pure acc
  | acc, x :: xs => g2Mul acc x z >>= fun acc' => g2Prod z acc' xs

/-- One level of an `eq` table (`eqKernelF`'s step): `e·(1 + r)` for every `e`, then `e·r`. -/
def g2EqStep (z : C2) (tab : List C2) (r : C2) : BM (List C2) :=
  g2One r >>= fun r1 => mapB (fun e => g2Mul e r1 z) tab >>= fun lo =>
    mapB (fun e => g2Mul e r z) tab >>= fun hi => pure (lo ++ hi)

/-- **The `eq` table of a point** from `tab` (`[one]` for `eqKernelF`; `z` a zero). -/
def g2EqTab (z : C2) : List C2 → List C2 → BM (List C2)
  | tab, [] => pure tab
  | tab, r :: rs => g2EqStep z tab r >>= fun t => g2EqTab z t rs

/-- `gate·a = 0`, both coordinates (`gate` a `K` cell). -/
def g2Assert (a : C2) (gate : Cell) : BM Unit := assert0 a.re gate >>= fun _ => assert0 a.im gate

/-! ## The `E2` sumcheck -/

/-- The lanes of a sumcheck round (count 3): message `q`, nonce `q + 4`, answer `q + 5`, next round `q + 14`. -/
def roundLanes2 : Nat := 14

/-- **One round** at lane `q` of `V`'s `sumcheckD _ claim 3 [none]`: the challenge and the next claim
`polyEvalF [c₀, claim + c₂, c₂] r`. -/
def scRound2 (q : Nat) (claim : C2) : BM (C2 × C2) :=
  let c0 := ld2 q
  let c2 := ld2 (q + 2)
  let r := ld2 (q + 5)
  g2Add claim c2 >>= fun c1 => g2Mul c2 r c1 >>= fun t => g2Mul t r c0 >>= fun nc => pure (r, nc)

/-- **`R` rounds** from lane `q` (round `k` at `q + 14 k`): the challenges and the final claim. -/
def sc2 : Nat → Nat → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => scRound2 q claim >>= fun rc => sc2 R (q + roundLanes2) rc.2 >>= fun res =>
    pure (rc.1 :: res.1, res.2)

/-- The answer lanes (challenges) of `R` rounds from lane `q`. -/
def sc2Ans (R q : Nat) : List Nat := (List.range R).map fun k => q + roundLanes2 * k + 5

end Lvm.Q2

end ScopeLvmE2QWKit

section ScopeLvmE2QL
-- New for lvm2 E2F (slice S1, E2F-QH2): the `KS` link `KSlink` at `E2` (V's `LvmDecideE2.ksLinkD`, the `E2` twin of
-- `LvmQLinkArithKS.ksLinkGadget`/`ksGlueE14`): the challenges, the shift sumcheck from `0`, the four values, the
-- interval shift sums `pre(H)` (`LvmQLinkArithRows.preLevel`'s twelve rows per coordinate, on the `E2` kit), the
-- gated check; and the cells the link's claims need (`eq(λ, ·)`, the selector).

/-!
# The `KS` link at `E2` (`ksLinkG2`)

V's `ksLinkD hk xl rows` (`rows = contRowsF = [1, B) ∪ [K + 1, K + 32)`):

* `hk + 5` ground challenges (`ρ = kchal[0, hk)`, `λ = kchal[hk, hk + 5)`), answers `qa + 10 i` (nonce at
  `qa − 1 + 10 i`, PoW lane `qa + 2 + 10 i`);
* the shift sumcheck from `0` (`sc2 hk`, first message `qa + 10 hk + 49`); the four values `Y, in, M, X` after it;
* **the check** `gate·(f + Sc·Y + eqEval(ρ, ρ')·(in + M + sel·X)) = 0`, `Sc = pre(B − 1) + pre(K + 31) + pre(K)`
  (`contShiftF rows ρ ρ'`, `LvmQLinkArith.preCF`), `sel = Π_{j ≥ xl} ρ'_j` (`selXF`).

`KsLinkOut2` also carries `eq(λ, ·)` (32 values) for the link's claims.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build

/-- One coordinate of `preCF` (`LvmQLinkArith.preStep`; `LvmQLinkArithRows.preLevel`'s rows): from the tail's
`(pre, E, Pt)` to this level's, `h` the bound's bit. -/
def g2PreLevel (z : C2) (h : Bool) (x0 y0 : C2) (r : C2 × C2 × C2) : BM (C2 × C2 × C2) :=
  g2One y0 >>= fun l0 => g2One x0 >>= fun l1 =>
  g2Mul l0 x0 z >>= fun l2 => g2Mul y0 l1 z >>= fun l3 => g2Mul l0 l1 z >>= fun l4 => g2Mul y0 x0 z >>= fun l5 =>
  g2Add r.2.1 (if h then r.2.2 else z) >>= fun l6 =>
  g2Mul l3 r.1 z >>= fun l7 => g2Mul l2 l6 l7 >>= fun npre =>
  g2Mul l5 r.2.1 z >>= fun l9 => g2Mul l4 l6 l9 >>= fun nE =>
  g2Mul (if h then l5 else l4) r.2.2 z >>= fun nPt => pure (npre, nE, nPt)

/-- **`preCF xs ys H`**, the last coordinate first (`base = (0, 0, 1)`). -/
def g2PreRec (z : C2) : List C2 → List C2 → Nat → C2 × C2 × C2 → BM (C2 × C2 × C2)
  | x0 :: x, y0 :: y, H, base => g2PreRec z x y (H / 2) base >>= fun r => g2PreLevel z (H % 2 = 1) x0 y0 r
  | _, _, _, base => pure base

/-- `acc · eqEvalF xs ys = acc · Π (1 + x + y)`, one `lin` and one product per coordinate. -/
def g2EqEval (z : C2) : C2 → List C2 → List C2 → BM C2
  | acc, x :: xs, y :: ys => g2Lin 1 1 x y >>= fun f => g2Mul acc f z >>= fun acc' => g2EqEval z acc' xs ys
  | acc, _, _ => pure acc

/-- The lanes of the link from its first answer lane `qa`: the shift sumcheck's first message, the four values. -/
def ksLinkQ1 (hk qa : Nat) : Nat := qa + 10 * hk + 49

/-- The values' lane. -/
def ksLinkQV (hk qa : Nat) : Nat := ksLinkQ1 hk qa + roundLanes2 * hk

end Lvm.Q2

end ScopeLvmE2QL
end BroadPackedBundle0138Part1
