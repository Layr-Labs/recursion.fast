import PackedBundle0135
import PackedBundle0138Part1

section ScopeLvmQAsmArith2WhirBasis
-- New for lvm (HAR-WH): the claim batching of a stacked opening, part 3: the claims as trie terms
-- and the batched basis `Σ_i s^i · onStack_i(x)` (`basisG`, `basisG_spec`); with `targetG`
-- (`LvmQAsmArith2WhirBasis0`) the two values `verifyStackedOpening` batches.

-- ===== merged from `LvmQAsmArith2WhirBasis0` (GOLF module merge: `LvmQAsmArith2WhirBasis0.lean` is now a stub importing `LvmQAsmArith2WhirBasis`) =====
section
-- New for lvm (HAR-WH): the claim batching of a stacked opening, part 1: pointer-free gadget specs
-- (`Hs`), the binary trie over static selector keys (`trieG`), memoised `eq` chains (`chainG`), the
-- batched target (`targetG`), `F`'s `dot (powers s n)` as a running sum (`bsum`).

/-!
# Claim batching, part 1: trie, chains, target

* **`Hs c M m P`**: wherever the gadget `m` is placed, if its rows hold its output satisfies `P`
  (`hs_bind`, `hs_pure`, `hs_mono`, `hs_mulAdd`, `hs_lin`): the specs below need no pointer.
* **Terms** `TC = (scale cell, key, leaf cell)`, value `scale · Π_j f(key_j, x_{n−1−j}) · leaf`
  (`tval`, `kprod`), `f(0, y) = 1 + y`, `f(1, y) = y` (`fb`): a key fixes the top coordinates of the
  point bit by bit. **`trieG xb z n ts`**: `Σ_t tval t` by a binary trie over the keys from the top
  coordinate `n − 1` (coordinate `i` in the `E` cell `xb + i`): a node is
  `Σ_here scale·leaf + (1 + x) V₀ + x V₁` (two rows; one row with one child; none when empty).
  Rows: one per term, one per one-child node, two per two-child node. `trieG_spec`.
* **`chainG`**: `Π_{i<n} (1 + z_i + x_i)` for a cell list `z`, memoised by prefix (a hit costs
  nothing, a new prefix two rows; invariant `MemoOk`). `chainG_spec`.
* **`targetG`**: `Σ_i s^i v_i`, one `mulAdd` per claim. `targetG_spec`; `dot_powers_bsum`:
  `F`'s `dot (powers s |w|) w` is `bsum s 0 w`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Pointer-free specs -/

/-- Wherever `m` is placed, if its rows hold, its output satisfies `P`. -/
def Hs (c : Ctx) (M : Mem) {α : Type} (m : BM α) (P : α → Prop) : Prop :=
  ∀ p : Ptr, SegsHold c M p (m p).2 → P (m p).1

variable {c : Ctx} {M : Mem}

theorem hs_bind {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop} {Q : β → Prop}
    (hm : Hs c M m P) (hf : ∀ a, P a → Hs c M (f a) Q) : Hs c M (m >>= f) Q := by
  intro p h
  rw [hold_bind] at h
  exact hf _ (hm p h.1) _ h.2

theorem hs_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Hs c M (pure a) P := fun _ _ => h

theorem hs_mono {α : Type} {m : BM α} {P Q : α → Prop} (h : Hs c M m P) (hPQ : ∀ a, P a → Q a) :
    Hs c M m Q := fun p hp => hPQ _ (h p hp)

theorem hs_mulAdd (τ : Ty) (a b d : Cell) :
    Hs c M (mulAdd τ a b d) (fun r => r.val M = a.val M * b.val M + d.val M) := fun _ h => mulAdd_spec h

theorem hs_lin (τ : Ty) (k k' : FK) (a b : Cell) :
    Hs c M (lin τ k k' a b) (fun r => r.val M = a.val M + FE.ofK k * b.val M + FE.ofK k') :=
  fun _ h => lin_spec h

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2WhirBasis0` =====

-- ===== merged from `LvmQAsmArith2WhirBasis1` (GOLF module merge: `LvmQAsmArith2WhirBasis1.lean` is now a stub importing `LvmQAsmArith2WhirBasis`) =====
section
-- New for lvm (HAR-WH): the claim batching of a stacked opening, part 2: the ring-switching leaf
-- `ringWeight pt x cs` with the coefficients given as cells (QA2's `ringWeightG` with the 64
-- coefficients copied instead of computed from the challenges; its proof adapted from
-- `LvmQRingWeight.ringWeight_eq`).

/-!
# Claim batching, part 2: the ring leaf

`ringLeaf vc pt cs xb z`: copies of the point cells `pt` (contiguous), QA2's factor tables
`fChunks` (`66·vc` rows) over the point and the coordinates `x_n` in the `E` cells `xb + n`
(`n < vc`, chunks `binDec 64 vc 0`: the binary digits of `vc`), copies of the 64 coefficient cells,
QA2's products `pChunks` (`64·vc` rows), the sum of the 64 products (65 rows).
`ringLeaf_spec`: the cell is `F`'s `ringWeight (vs M pt) ys (vs M cs)` for `ys = x.take vc`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build

variable {c : Ctx} {M : Mem}

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2WhirBasis1` =====

/-!
# Claim batching, part 3: the basis

Every claim becomes trie terms (`TC`, `LvmQAsmArith2WhirBasis0`) of value
`scale · Π_{i ∈ [k, ν)} f(bit_i, x_i) · leaf`:

* a point claim `(blk, z)`: one term, scale `s^i`; the bits are `eqAbove`'s selector bits on
  `[vc, ν)` and, below `vc`, the maximal suffix of `z` made of the constant cells `z` (bit 0) and
  `o` (bit 1) (`ncPre`, `bitP`); the leaf is the memoised chain `Π_{i<k} (1 + z_i + x_i)`
  (`chainG`: table claims share their point, so their chains are memo hits);
* a ring claim `(blk, pt, cs)`: one term, the selector bits on `[vc, ν)`, the leaf
  `ringWeight pt (x.take vc) cs` (`ringLeaf`);
* a sum claim `(nu, parts)`: one term per part, scale `s^i · c_j` (one row), bits 0 on `[nu, ν)`
  then the part's as for a point claim.

`partW_eq` is the algebra (`eqAbove`, `eqEval` as products of the factors `f(bit, x_i)`); the
terms' sum is `F`'s `dot (powers s n) (claims.map (·.onStack.1 x))` (`claimTerms_spec`,
`basisG_spec`). **Rows** (`E·E` `mulAdd` unless noted): `targetG` 1 per claim; `basisG`: per term
1 (leaf) + 1 per sum part (scale); per new chain prefix 2 (`E lin` + `mulAdd`); per one-child trie
node 1, per two-child node 2 (`E lin` + `mulAdd`); per ring claim `vc` + 64 copies (`E lin`),
`130·vc + 1` loop rows + 65 (QA2's `fChunks`/`pChunks`, 64-sum).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build

variable {c : Ctx} {M : Mem}

section
variable {ν xb : Nat} {z o : Cell}

end

end Lvm.Har

end ScopeLvmQAsmArith2WhirBasis

section ScopeLvmE2QWKitSem
-- New for lvm2 E2F (slice S1, E2F-QH2): the semantics of the `E2` gadget kit (`LvmE2QWKit`) in `Hs` form
-- (`LvmQAsmArith2WhirBasis0`): on a memory where a gadget's segments hold, its outputs are the field expressions.

/-!
# The kit's semantics

* `hs_g2Mul`, `hs_g2Lin`, `hs_g2Add`, `hs_g2One`, `hs_g2Zero`, `hs_g2Const`: one twin pair each;
* `hs_mapB`, `hs_g2Sum`, `hs_g2Dot`, `hs_g2Prod`, `hs_g2EqTab` (`eqKernelF`'s fold from a table);
* **`hs_scRound2`**, **`hs_sc2`**: the round's challenge is the stream value at the answer lane, the next claim
  `polyEval [c₀, claim + c₂, c₂] r` (`scStep2`); `R` rounds fold it (`scFold2`).
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har

variable {c : Ctx} {M : Mem}

theorem fe2_add_self (a : FE2) : a + a = 0 := by
  apply FE2.ext_coord <;> simp only [FE2.add_def, FE2.coord_false, FE2.coord_true] <;> exact fk_add_self _

theorem hs_g2Mul (a b d : C2) : Hs c M (g2Mul a b d) (fun r => r.val M = a.val M * b.val M + d.val M) :=
  fun p h => gE2mul_sem c M p a b d h

theorem hs_g2Lin (k : FK) (k' : FE2) (a b : C2) :
    Hs c M (g2Lin k k' a b) (fun r => r.val M = a.val M + FE2.ofK k * b.val M + k') :=
  fun p h => gE2lin_sem c M p k k' a b h

theorem hs_g2Add (a b : C2) : Hs c M (g2Add a b) (fun r => r.val M = a.val M + b.val M) :=
  fun p h => add2_sem c M p a b h

theorem hs_g2Const (k : FE2) (a : C2) : Hs c M (g2Const k a) (fun r => r.val M = k) :=
  fun p h => const2_sem c M p k a h

theorem hs_g2Zero (a : C2) : Hs c M (g2Zero a) (fun r => r.val M = 0) :=
  fun p h => const2_sem c M p 0 a h

theorem hs_g2One (a : C2) : Hs c M (g2One a) (fun r => r.val M = 1 + a.val M) :=
  hs_mono (hs_g2Lin 0 1 a a) fun r hr => by
    rw [hr, show FE2.ofK 0 = 0 from rfl, zero_mul, add_zero, add_comm]

theorem hs_mapB {α : Type} (f : α → BM C2) (g : α → FE2) (hf : ∀ a, Hs c M (f a) (fun r => r.val M = g a)) :
    ∀ l : List α, Hs c M (mapB f l) (fun rs => rs.map (C2.val M) = l.map g)
  | [] => hs_pure rfl
  | a :: l => hs_bind (hf a) fun r hr => hs_bind (hs_mapB f g hf l) fun rs hrs =>
    hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

theorem hs_g2Sum : ∀ (s : C2) (cs : List C2),
    Hs c M (g2Sum s cs) (fun r => r.val M = s.val M + (cs.map (C2.val M)).sum)
  | s, [] => hs_pure (by simp)
  | s, x :: cs => hs_bind (hs_g2Add s x) fun s' hs' => hs_mono (hs_g2Sum s' cs) fun r hr => by
    rw [hr, hs', List.map_cons, List.sum_cons, add_assoc]

theorem hs_g2Dot : ∀ (acc : C2) (l : List (C2 × C2)),
    Hs c M (g2Dot acc l) (fun r => r.val M = acc.val M + (l.map fun e => e.1.val M * e.2.val M).sum)
  | acc, [] => hs_pure (by simp)
  | acc, (a, b) :: l => hs_bind (hs_g2Mul a b acc) fun s hs => hs_mono (hs_g2Dot s l) fun r hr => by
    rw [hr, hs, List.map_cons, List.sum_cons]; ring

/-- One level of `eqKernelF`. -/
def eqStep2 (out : List FE2) (r : FE2) : List FE2 := out.map (· * (1 + r)) ++ out.map (· * r)

theorem hs_g2EqStep {z : C2} (hz : z.val M = 0) (tab : List C2) (r : C2) :
    Hs c M (g2EqStep z tab r) (fun t => t.map (C2.val M) = eqStep2 (tab.map (C2.val M)) (r.val M)) :=
  hs_bind (hs_g2One r) fun r1 hr1 =>
    hs_bind (hs_mapB (fun e => g2Mul e r1 z) (fun e => e.val M * (1 + r.val M))
      (fun e => hs_mono (hs_g2Mul e r1 z) fun x hx => by rw [hx, hr1, hz, add_zero]) tab) fun lo hlo =>
    hs_bind (hs_mapB (fun e => g2Mul e r z) (fun e => e.val M * r.val M)
      (fun e => hs_mono (hs_g2Mul e r z) fun x hx => by rw [hx, hz, add_zero]) tab) fun hi hhi =>
    hs_pure (by rw [List.map_append, hlo, hhi, eqStep2, List.map_map, List.map_map]; rfl)

/-- **The `eq` table** is `eqKernelF`'s fold from the table's values. -/
theorem hs_g2EqTab {z : C2} (hz : z.val M = 0) : ∀ (tab pt : List C2),
    Hs c M (g2EqTab z tab pt) (fun t => t.map (C2.val M) = (pt.map (C2.val M)).foldl eqStep2 (tab.map (C2.val M)))
  | tab, [] => hs_pure rfl
  | tab, r :: rs => hs_bind (hs_g2EqStep hz tab r) fun t ht => hs_mono (hs_g2EqTab hz t rs) fun u hu => by
    rw [hu, ht]; rfl

/-! ## The sumcheck rounds -/

/-- The next claim of a round: `polyEval [c₀, claim + c₂, c₂] r`. -/
def scStep2 (c0 c2 r claim : FE2) : FE2 := ((claim + c2) + c2 * r) * r + c0

theorem hs_scRound2 (q : Nat) (claim : C2) :
    Hs c M (scRound2 q claim) (fun rc => rc.1 = ld2 (q + 5) ∧
      rc.2.val M = scStep2 ((ld2 q).val M) ((ld2 (q + 2)).val M) ((ld2 (q + 5)).val M) (claim.val M)) :=
  hs_bind (hs_g2Add claim (ld2 (q + 2))) fun c1 hc1 => hs_bind (hs_g2Mul _ _ c1) fun t ht =>
    hs_bind (hs_g2Mul t _ _) fun nc hnc => hs_pure ⟨rfl, by rw [hnc, ht, hc1, scStep2]; ring⟩

/-- `R` rounds' final claim from lane `q`, on the stream values `v`. -/
def scFold2 (v : Nat → FE2) : Nat → Nat → FE2 → FE2
  | 0, _, claim => claim
  | R + 1, q, claim => scFold2 v R (q + roundLanes2) (scStep2 (v q) (v (q + 2)) (v (q + 5)) claim)

/-- **`R` rounds**: the challenges are the stream values at the answer lanes, the final claim `scFold2`. -/
theorem hs_sc2 : ∀ (R q : Nat) (claim : C2),
    Hs c M (sc2 R q claim) (fun res => res.1 = (sc2Ans R q).map ld2 ∧
      res.2.val M = scFold2 (fun k => (ld2 k).val M) R q (claim.val M))
  | 0, q, claim => hs_pure ⟨rfl, rfl⟩
  | R + 1, q, claim => hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ =>
    hs_bind (hs_sc2 R (q + roundLanes2) rc.2) fun res ⟨e1, e2⟩ => hs_pure ⟨by
      rw [e1, h1]
      simp only [sc2Ans, List.range_succ_eq_map, List.map_cons, List.map_map, roundLanes2, Nat.mul_zero,
        Nat.add_zero, List.cons.injEq, true_and]
      exact List.map_congr_left fun k _ => by simp only [Function.comp_apply]; congr 1; omega,
      by rw [e2, h2]; rfl⟩

end Lvm.Q2

end ScopeLvmE2QWKitSem
