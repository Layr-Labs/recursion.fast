-- New for lvm2 (roll 8 = B1, B1-K; B-DES §1.3–§1.4, B1-P1P2 §3): the kernels of `Φ_Q`'s executable evaluation and
-- the compiled evaluator's form. Ideas from B1-W's probe evaluator (v2/v3:
-- grouped one-bit factors, the carry automaton, level tables), re-cut so that every part has a closed semantic
-- statement (L-A proves them in wave L).
import LvmSelfEval
import LvmFieldCorrect
import Batteries.Tactic.OpenPrivate

-- (GOLF2: 56 declarations that `certified` does not use moved verbatim to `LvmE2VWidthsFOff`, outside its import closure.)

/-!
# The kernels and the compiled evaluator

`Φ_Q(o, x, y)` at a point `pt = κ ++ r_x ++ r_y` (2 + 20 + 21 coordinates) is a sum over terms; a term is
`w · eq(κ, o) · Σ_{jf < 2^l} eq(r_x, x0 + jf) · eq(r_y, f(jf))`. The evaluator never visits an instance. It
computes, once per point:

* **tables** (`TRec`): `eq` tables over bit ranges of `r_x` and `r_y` (`eqTab`), `eq(κ, ·)` (4 entries), and the
  **kernel values** (`KF`): products of one-bit factors (K1: a paired bit `1 + r_x,i + r_y,j` in characteristic
  2, a fixed bit `eq(r_x,i, b)`), the successor polynomial of a shifted field (K2, `succVal`), the limb factor
  `Σ_{m<3} eq(r_y,{e,e+1}, m)·y^m` of a merged `E` cell (`limbVal`);
* **the atom sum** (`evalRuns`): an atom is a weight and one `(table, index)` key per level; the sum
  `Σ_a w_a · Π_λ T[key_λ(a)]` is evaluated on the atoms in array order, factoring each maximal run of equal keys
  (`evalRuns`), so a sorted array costs one product per distinct prefix;
* **carry-automaton passes** (K3, B-DES §1.4, `Pass`): `Σ_s v_s Σ_{j < 2^n} eq(r_x,A, j) · eq(r_y, s + R·j)`
  for initial states `s` whose values `v_s` are atom sums; the automaton reads `y`'s bits low to high with the
  carry as its state, in characteristic 2 at about 1.5 products per live state and step (`autoStep`).

Statements (wave X: stated; L-A proves them): `eqTab_get`, `kfVal_pair`, `succVal_eq`, `limbVal_eq`,
`evalRuns_eq`, `runAuto_eq`, `evalC_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm.Typed.K

open Lvm.Loop

/-! ## The value ring (S2GT-W)

The executable evaluator below runs over `FE`. Its correctness proofs run over any **value ring** `𝔽`: a commutative
ring of characteristic two, with `E3`'s weights mapped in (`KRing.ofE`) where the weights enter. Each executable
function has a proof-side twin `…G` over `𝔽`; the executable ones are their `FE` instances (`evalC_eqG`). S2GT
evaluates `Φ_Q` at an `E2` point through the twins over `E3 ⊗ E2`. -/

/-- **The weights' map** of a value ring: `E3 → 𝔽`, a ring map. -/
class KRing (𝔽 : Type) [CommRing 𝔽] where
  /-- The weights' map. -/
  ofE : FE →+* 𝔽

variable {𝔽 : Type} [CommRing 𝔽] [CharP 𝔽 2]

/-- `eq(r, x) = Π_i (x_i ? r_i : 1 - r_i)` over a value ring (the twin of `eqW`). -/
def eqWG : List 𝔽 → ℕ → 𝔽
  | [], _ => 1
  | r :: rs, x => (if x % 2 = 1 then r else 1 - r) * eqWG rs (x / 2)

/-! ## The point -/

/-- The proof-side twin of `Pt` over a value ring (S2GT-W). -/
structure PtG (𝔽 : Type) where
  /-- The selector coordinates. -/
  kap : Array 𝔽
  /-- The slot coordinates. -/
  rx : Array 𝔽
  /-- The word coordinates. -/
  ry : Array 𝔽
  deriving Inhabited

/-- `FK`'s product, inlined (B1-K2: `FK.mul`'s body, so that the hot loops pay no calls). -/
@[inline] def fkMulI (a b : FK) : FK :=
  let p := FK.clmul64 a.val b.val
  ⟨FK.reduce p.lo p.hi⟩

/-- The coordinates `r[lo, lo + n)` as a list. -/
def sub (r : Array 𝔽) (lo n : ℕ) : List 𝔽 := (List.range n).map fun k ↦ r.getD (lo + k) 0

section L1
variable [KRing 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

end L1

section L1
variable [KRing 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

/-! ## The atom sum -/

/-- **An atom**: a weight and one key `(table, index)` per level (table `0` is the trivial one). -/
structure Atom where
  /-- The keys, one per level. -/
  keys : Array (ℕ × ℕ)
  /-- The weight. -/
  w : FE
  deriving Inhabited

/-! ## Greedy code (B1-K2)

`atomCode` follows the fixed level order of the keys. `atomCodeG` chooses the level per node of the key trie: the
one with the fewest distinct nontrivial keys among the node's atoms, so that a node's products are few and its
children share. At P20 this is 122 k products against 165 k. The code's semantics (`runCode`) is unchanged. -/

open private Array.qpartition.loop from Init.Data.Array.QSort.Basic
open private Array.qsort.sort from Init.Data.Array.QSort.Basic

/-! ## Flat tables and fused code (B1-K2)

`runCode` reads `T[ta][ix]` through two arrays and spends one instruction on every open, leaf and close. The
fused form reads one flat array of every table's entries and fuses the frequent shapes: an open and its first
leaf; an open, one leaf and a keyed close (one product, about three in four closes at P20). `fuse` translates a
`Code` to it, checking every index against the recipes' static sizes (else `none`, and `evalC` runs the code
itself); the result computes what the code computes (`runF_fuse`, proved below). -/

-- **The fused code computes the code**: `runF_fuse` (LA2, below): `fuse rs c = some fc → runF (flatTabs rs T) fc =
-- runCode T c`, for any tables `T`.

section

variable (F : Array 𝔽) (W : Array FE) (T : Array (Array 𝔽)) (s : 𝔽 × Array 𝔽 × Array (ℕ × 𝔽))

end

end L1

/-! ## The carry automaton (K3) -/

/-- The proof-side twin of `autoStepP` over a value ring (S2GT-W). -/
def autoStepPG (R : ℕ) (rxk ryk : 𝔽) (cs : Array ℕ) (vs : Array 𝔽) : Array ℕ × Array 𝔽 := Id.run do
  let p := rxk * ryk
  let e00 := 1 - rxk - ryk + p
  let e01 := ryk - p
  let e10 := rxk - p
  let e11 := p
  let n := cs.size
  -- one half: targets, values, kinds (0/1 a lone source at that bit, raw; 2 a pair, `eq(r_y)`-weighted)
  let half (sh : ℕ) : Array ℕ × Array 𝔽 × Array ℕ := Id.run do
    let mut ts : Array ℕ := Array.mkEmpty n
    let mut xs : Array 𝔽 := Array.mkEmpty n
    let mut ks : Array ℕ := Array.mkEmpty n
    let mut i := 0
    while i < n do
      let c := cs.getD i 0
      let v := vs.getD i 0
      let d := c + sh
      if d % 2 == 0 then
        if i + 1 < n && cs.getD (i + 1) 0 == c + 1 then
          let v' := vs.getD (i + 1) 0
          ts := ts.push (d / 2); xs := xs.push (v + ryk * (v + v')); ks := ks.push 2
          i := i + 2
        else
          ts := ts.push (d / 2); xs := xs.push v; ks := ks.push 0
          i := i + 1
      else
        ts := ts.push (d / 2); xs := xs.push v; ks := ks.push 1
        i := i + 1
    return (ts, xs, ks)
  let (ta, va, ka) := half 0
  let (tb, vb, kb) := half R
  let wy (val : 𝔽) (k : ℕ) : 𝔽 := if k == 2 then val else if k == 0 then val - ryk * val else ryk * val
  let mut oc : Array ℕ := Array.mkEmpty (ta.size + tb.size)
  let mut ov : Array 𝔽 := Array.mkEmpty (ta.size + tb.size)
  let mut i := 0
  let mut j := 0
  while i < ta.size || j < tb.size do
    let a := ta.getD i 0
    let b := tb.getD j 0
    if j ≥ tb.size || (i < ta.size && a < b) then
      let x := va.getD i 0
      let k := ka.getD i 0
      oc := oc.push a; ov := ov.push (if k == 2 then x - rxk * x else x * (if k == 0 then e00 else e01))
      i := i + 1
    else if i ≥ ta.size || b < a then
      let x := vb.getD j 0
      let k := kb.getD j 0
      oc := oc.push b; ov := ov.push (if k == 2 then rxk * x else x * (if k == 0 then e10 else e11))
      j := j + 1
    else
      let x := va.getD i 0
      let y := vb.getD j 0
      let k := ka.getD i 0
      let k' := kb.getD j 0
      oc := oc.push a
      if k != 2 && k' != 2 then
        ov := ov.push (x * (if k == 0 then e00 else e01) + y * (if k' == 0 then e10 else e11))
      else
        let A := wy x k
        let B := wy y k'
        ov := ov.push (A + rxk * (A + B))
      i := i + 1
      j := j + 1
  return (oc, ov)

/-- The proof-side twin of `runAuto` over a value ring (S2GT-W). -/
def runAutoG (P : PtG 𝔽) (xs : Array ℕ) (R : ℕ) (st : Array (ℕ × 𝔽)) : Array (ℕ × 𝔽) := Id.run do
  let mut cs := st.map (·.1)
  let mut vs := st.map (·.2)
  for k in [0:xs.size] do
    let r := autoStepPG R (P.rx.getD (xs.getD k 0) 0) (P.ry.getD k 0) cs vs
    cs := r.1
    vs := r.2
  return (Array.range cs.size).map fun i ↦ (cs.getD i 0, vs.getD i 0)

theorem auto_loop {β : Type} (f : Unit → β → Id (ForInStep β)) (μ : β → ℕ) (P Q : β → Prop)
    (h : ∀ b, P b → match (f () b).run with
      | .done b' => Q b'
      | .yield b' => P b' ∧ μ b' < μ b)
    (b : β) (hb : P b) : Q (forIn Lean.Loop.mk b f).run := by
  induction hm : μ b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    have := h b hb
    rw [show forIn Lean.Loop.mk b f = Lean.Loop.forIn Lean.Loop.mk b f from rfl,
      Lean.Loop.forIn_eq_of_monadTail]
    revert this
    rcases hf : (f () b).run with b' | b' <;> intro this
    · simp only [Id.run] at hf ⊢; rw [hf]; exact this
    · simp only [Id.run] at hf ⊢; rw [hf]; exact ih _ (hm ▸ this.2) b' this.1 rfl

theorem auto_getD_push {α : Type} (a : Array α) (x d : α) (i : ℕ) :
    (a.push x).getD i d = if i < a.size then a.getD i d else if i = a.size then x else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs with h1 h2 <;> try (clear * - α x d a i h1 h2; omega)
  · rfl
  · rfl
  · rw [Array.getElem?_eq_none (by omega)]; rfl

/-! Helpers for `runAuto_eq` (L-A agent, prefix `auto_`). The per-step sum identity holds for any input
states, so the sortedness hypothesis of `runAuto_eq` is not needed. -/

/-- One `eq` factor at bit 0 of `x`. -/
def auto_e (r : 𝔽) (x : ℕ) : 𝔽 := if x % 2 = 1 then r else 1 - r

/-- The weight of a half entry of kind `k`. -/
def auto_W (b x : 𝔽) (k : ℕ) : 𝔽 := if k = 2 then x else if k = 0 then (1 - b) * x else b * x

theorem auto_W_two (b x : 𝔽) : auto_W b x 2 = x := by simp only [auto_W, ↓reduceIte]

theorem auto_W_zero (b x : 𝔽) : auto_W b x 0 = (1 - b) * x := by simp only [auto_W, OfNat.zero_ne_ofNat, ↓reduceIte]

theorem auto_W_one (b x : 𝔽) : auto_W b x 1 = b * x := by simp only [auto_W, OfNat.one_ne_ofNat, ↓reduceIte, one_ne_zero]

/-- The state sum. -/
def auto_S (cs : Array ℕ) (vs : Array 𝔽) (g : ℕ → 𝔽) : 𝔽 :=
  ∑ i ∈ Finset.range cs.size, vs.getD i 0 * g (cs.getD i 0)

/-- The half sum of the first `m` entries. -/
def auto_HS (b : 𝔽) (ts : Array ℕ) (xs : Array 𝔽) (ks : Array ℕ) (g : ℕ → 𝔽) (m : ℕ) : 𝔽 :=
  ∑ i ∈ Finset.range m, auto_W b (xs.getD i 0) (ks.getD i 0) * g (ts.getD i 0)

theorem auto_S_push (cs : Array ℕ) (vs : Array 𝔽) (g : ℕ → 𝔽) (c : ℕ) (v : 𝔽)
    (h : cs.size = vs.size) : auto_S (cs.push c) (vs.push v) g = auto_S cs vs g + v * g c := by
  unfold auto_S
  rw [Array.size_push, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [auto_getD_push, auto_getD_push, if_pos hi, if_pos (h ▸ hi)]
  · simp only [auto_getD_push, ← h, lt_irrefl, ↓reduceIte]

theorem auto_HS_push (b : 𝔽) (ts : Array ℕ) (xs : Array 𝔽) (ks : Array ℕ) (g : ℕ → 𝔽)
    (t : ℕ) (x : 𝔽) (k : ℕ) (h1 : ts.size = xs.size) (h2 : ts.size = ks.size) :
    auto_HS b (ts.push t) (xs.push x) (ks.push k) g (ts.push t).size =
      auto_HS b ts xs ks g ts.size + auto_W b x k * g t := by
  unfold auto_HS
  rw [Array.size_push, Finset.sum_range_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [auto_getD_push, auto_getD_push, auto_getD_push, if_pos hi, if_pos (h1 ▸ hi), if_pos (h2 ▸ hi)]
  · simp only [auto_getD_push, ← h1, ← h2, lt_irrefl, ↓reduceIte]

theorem auto_HS_succ (b : 𝔽) (ts : Array ℕ) (xs : Array 𝔽) (ks : Array ℕ) (g : ℕ → 𝔽) (m : ℕ) :
    auto_HS b ts xs ks g (m + 1) =
      auto_HS b ts xs ks g m + auto_W b (xs.getD m 0) (ks.getD m 0) * g (ts.getD m 0) := by
  unfold auto_HS; rw [Finset.sum_range_succ]

/-- `autoStepP`'s `half`. -/
def auto_half (cs : Array ℕ) (vs : Array 𝔽) (ryk : 𝔽) (sh : ℕ) : Array ℕ × Array 𝔽 × Array ℕ := Id.run do
    let n := cs.size
    let mut ts : Array ℕ := Array.mkEmpty n
    let mut xs : Array 𝔽 := Array.mkEmpty n
    let mut ks : Array ℕ := Array.mkEmpty n
    let mut i := 0
    while i < n do
      let c := cs.getD i 0
      let v := vs.getD i 0
      let d := c + sh
      if d % 2 == 0 then
        if i + 1 < n && cs.getD (i + 1) 0 == c + 1 then
          let v' := vs.getD (i + 1) 0
          ts := ts.push (d / 2); xs := xs.push (v + ryk * (v + v')); ks := ks.push 2
          i := i + 2
        else
          ts := ts.push (d / 2); xs := xs.push v; ks := ks.push 0
          i := i + 1
      else
        ts := ts.push (d / 2); xs := xs.push v; ks := ks.push 1
        i := i + 1
    return (ts, xs, ks)

theorem auto_half_gen (cs : Array ℕ) (vs : Array 𝔽) (b : 𝔽) (sh : ℕ) (g : ℕ → 𝔽)
    (Φ : Array ℕ × Array 𝔽 × Array ℕ → Prop)
    (hΦ : ∀ s : Array ℕ × Array 𝔽 × Array ℕ × ℕ, s.1.size = s.2.1.size → s.1.size = s.2.2.1.size →
      auto_HS b s.1 s.2.1 s.2.2.1 g s.1.size = ∑ l ∈ Finset.range cs.size,
        vs.getD l 0 * auto_e b (cs.getD l 0 + sh) * g ((cs.getD l 0 + sh) / 2) → Φ (s.1, s.2.1, s.2.2.1)) :
    Φ (auto_half cs vs b sh) := by
  unfold auto_half
  simp only [Id.run_bind, Id.run_pure]
  refine auto_loop (β := Array ℕ × Array 𝔽 × Array ℕ × ℕ) _ (fun s => cs.size - s.2.2.2)
    (fun s => s.1.size = s.2.1.size ∧ s.1.size = s.2.2.1.size ∧ s.2.2.2 ≤ cs.size ∧
      auto_HS b s.1 s.2.1 s.2.2.1 g s.1.size = ∑ l ∈ Finset.range s.2.2.2,
        vs.getD l 0 * auto_e b (cs.getD l 0 + sh) * g ((cs.getD l 0 + sh) / 2))
    (fun s => Φ (s.1, s.2.1, s.2.2.1)) ?_ _ ?_
  · rintro ⟨ts, xs, ks, i⟩ ⟨h1, h2, hi, hS⟩
    dsimp only at h1 h2 hi hS ⊢
    by_cases hlt : i < cs.size
    · rw [if_pos hlt]
      by_cases hev : (cs.getD i 0 + sh) % 2 = 0
      · rw [if_pos (by simpa only [Array.getD_eq_getD_getElem?, beq_iff_eq] using hev)]
        by_cases hp : i + 1 < cs.size ∧ cs.getD (i + 1) 0 = cs.getD i 0 + 1
        · rw [if_pos (by simpa only [Array.getD_eq_getD_getElem?, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hp)]
          obtain ⟨hp1, hp2⟩ := hp
          refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, Nat.add_left_cancel_iff], by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h2, Nat.add_left_cancel_iff], by dsimp only; (clear * - hp1; omega), ?_⟩, by dsimp only; (clear * - hp1; omega)⟩
          dsimp only
          rw [auto_HS_push _ _ _ _ _ _ _ _ h1 h2, hS, show i + 2 = i + 1 + 1 from rfl, Finset.sum_range_succ,
            Finset.sum_range_succ, hp2]
          have e1 : auto_e b (cs.getD i 0 + sh) = 1 - b := by unfold auto_e; rw [if_neg (by (clear * - hev; omega))]
          have e2 : auto_e b (cs.getD i 0 + 1 + sh) = b := by unfold auto_e; rw [if_pos (by (clear * - hev; omega))]
          have e3 : (cs.getD i 0 + 1 + sh) / 2 = (cs.getD i 0 + sh) / 2 := by (clear * - hev; omega)
          rw [e1, e2, e3]
          rw [auto_W_two]
          linear_combination (b * vs.getD i 0 * g ((cs.getD i 0 + sh) / 2)) * (CharTwo.two_eq_zero (R := 𝔽))
        · rw [if_neg (by simpa only [Array.getD_eq_getD_getElem?, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] using hp)]
          refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, Nat.add_left_cancel_iff], by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h2, Nat.add_left_cancel_iff], by dsimp only; (clear * - hlt; omega), ?_⟩, by dsimp only; (clear * - hlt; omega)⟩
          dsimp only
          rw [auto_HS_push _ _ _ _ _ _ _ _ h1 h2, hS, Finset.sum_range_succ]
          rw [show auto_e b (cs.getD i 0 + sh) = 1 - b by unfold auto_e; rw [if_neg (by (clear * - hev; omega))]]
          rw [auto_W_zero]
          ring
      · rw [if_neg (by simpa only [Array.getD_eq_getD_getElem?, beq_iff_eq, Nat.mod_two_not_eq_zero] using hev)]
        have hev' : (cs.getD i 0 + sh) % 2 = 1 := by (clear * - hev; omega)
        refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, Nat.add_left_cancel_iff], by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h2, Nat.add_left_cancel_iff], by dsimp only; (clear * - hlt; omega), ?_⟩, by dsimp only; (clear * - hlt; omega)⟩
        dsimp only
        rw [auto_HS_push _ _ _ _ _ _ _ _ h1 h2, hS, Finset.sum_range_succ]
        rw [show auto_e b (cs.getD i 0 + sh) = b by unfold auto_e; rw [if_pos hev']]
        rw [auto_W_one]
        ring
    · rw [if_neg hlt]
      exact hΦ (ts, xs, ks, i) h1 h2 (by rw [hS, show i = cs.size by (clear * - hi hlt; omega)])
  · simp only [Array.mkEmpty_eq, List.size_toArray, List.length_nil, zero_le, auto_HS, Finset.range_zero, Array.getD_eq_getD_getElem?, not_lt_zero, not_false_eq_true, getElem?_neg, Option.getD_none, Finset.sum_const, Finset.card_empty, zero_nsmul, Finset.sum_empty, and_self]

/-- `autoStepP`'s merge of the two halves. -/
def auto_merge (rxk ryk : 𝔽) (A B : Array ℕ × Array 𝔽 × Array ℕ) : Array ℕ × Array 𝔽 := Id.run do
  let p := rxk * ryk
  let e00 := 1 - rxk - ryk + p
  let e01 := ryk - p
  let e10 := rxk - p
  let e11 := p
  let (ta, va, ka) := A
  let (tb, vb, kb) := B
  let wy (val : 𝔽) (k : ℕ) : 𝔽 := if k == 2 then val else if k == 0 then val - ryk * val else ryk * val
  let mut oc : Array ℕ := Array.mkEmpty (ta.size + tb.size)
  let mut ov : Array 𝔽 := Array.mkEmpty (ta.size + tb.size)
  let mut i := 0
  let mut j := 0
  while i < ta.size || j < tb.size do
    let a := ta.getD i 0
    let b := tb.getD j 0
    if j ≥ tb.size || (i < ta.size && a < b) then
      let x := va.getD i 0
      let k := ka.getD i 0
      oc := oc.push a; ov := ov.push (if k == 2 then x - rxk * x else x * (if k == 0 then e00 else e01))
      i := i + 1
    else if i ≥ ta.size || b < a then
      let x := vb.getD j 0
      let k := kb.getD j 0
      oc := oc.push b; ov := ov.push (if k == 2 then rxk * x else x * (if k == 0 then e10 else e11))
      j := j + 1
    else
      let x := va.getD i 0
      let y := vb.getD j 0
      let k := ka.getD i 0
      let k' := kb.getD j 0
      oc := oc.push a
      if k != 2 && k' != 2 then
        ov := ov.push (x * (if k == 0 then e00 else e01) + y * (if k' == 0 then e10 else e11))
      else
        let A := wy x k
        let B := wy y k'
        ov := ov.push (A + rxk * (A + B))
      i := i + 1
      j := j + 1
  return (oc, ov)

theorem auto_autoStepP_eq (R : ℕ) (rxk ryk : 𝔽) (cs : Array ℕ) (vs : Array 𝔽) :
    autoStepPG R rxk ryk cs vs = auto_merge rxk ryk (auto_half cs vs ryk 0) (auto_half cs vs ryk R) := rfl

theorem auto_half_sum (cs : Array ℕ) (vs : Array 𝔽) (b : 𝔽) (sh : ℕ) (g : ℕ → 𝔽) :
    auto_HS b (auto_half cs vs b sh).1 (auto_half cs vs b sh).2.1 (auto_half cs vs b sh).2.2 g
      (auto_half cs vs b sh).1.size =
      ∑ l ∈ Finset.range cs.size, vs.getD l 0 * auto_e b (cs.getD l 0 + sh) * g ((cs.getD l 0 + sh) / 2) :=
  auto_half_gen cs vs b sh g (fun r => auto_HS b r.1 r.2.1 r.2.2 g r.1.size = _) fun _ _ _ h => h

theorem auto_V1 (a b x : 𝔽) (k : ℕ) :
    (if (k == 2) = true then x - a * x else x * if (k == 0) = true then 1 - a - b + a * b else b - a * b) =
      (1 - a) * auto_W b x k := by
  by_cases h2 : k = 2
  · subst h2; simp only [BEq.rfl, ↓reduceIte, auto_W]; ring
  · by_cases h0 : k = 0
    · subst h0; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl, auto_W, OfNat.zero_ne_ofNat]; ring
    · simp only [beq_iff_eq, h2, ↓reduceIte, h0, auto_W]; ring

theorem auto_V2 (a b x : 𝔽) (k : ℕ) :
    (if (k == 2) = true then a * x else x * if (k == 0) = true then a - a * b else a * b) =
      a * auto_W b x k := by
  by_cases h2 : k = 2
  · subst h2; simp only [BEq.rfl, ↓reduceIte, auto_W]
  · by_cases h0 : k = 0
    · subst h0; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl, auto_W, OfNat.zero_ne_ofNat]; ring
    · simp only [beq_iff_eq, h2, ↓reduceIte, h0, auto_W]; ring

theorem auto_wy (b x : 𝔽) (k : ℕ) :
    (if (k == 2) = true then x else if (k == 0) = true then x - b * x else b * x) = auto_W b x k := by
  by_cases h2 : k = 2
  · subst h2; simp only [BEq.rfl, ↓reduceIte, auto_W]
  · by_cases h0 : k = 0
    · subst h0; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl, auto_W, OfNat.zero_ne_ofNat]; ring
    · simp only [beq_iff_eq, h2, ↓reduceIte, h0, auto_W]

theorem auto_V3 (a b x y : 𝔽) (k k' : ℕ) :
    (if (k != 2 && k' != 2) = true then
        x * (if (k == 0) = true then 1 - a - b + a * b else b - a * b) +
          y * (if (k' == 0) = true then a - a * b else a * b)
      else
        (if (k == 2) = true then x else if (k == 0) = true then x - b * x else b * x) +
          a * ((if (k == 2) = true then x else if (k == 0) = true then x - b * x else b * x) +
            (if (k' == 2) = true then y else if (k' == 0) = true then y - b * y else b * y))) =
      (1 - a) * auto_W b x k + a * auto_W b y k' := by
  rw [auto_wy, auto_wy]
  by_cases hc : k ≠ 2 ∧ k' ≠ 2
  · obtain ⟨h2, h2'⟩ := hc
    rw [if_pos (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, h2, not_false_eq_true, h2', and_self])]
    by_cases h0 : k = 0 <;> by_cases h0' : k' = 0 <;> simp only [h0, BEq.rfl, ↓reduceIte, h0', auto_W, OfNat.zero_ne_ofNat, beq_iff_eq, h2', h2] <;> ring
  · rw [if_neg (by simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] using hc)]
    linear_combination (a * auto_W b x k) * (CharTwo.two_eq_zero (R := 𝔽))

theorem auto_merge_gen (a b : 𝔽) (ta : Array ℕ) (va : Array 𝔽) (ka : Array ℕ) (tb : Array ℕ)
    (vb : Array 𝔽) (kb : Array ℕ) (g : ℕ → 𝔽) (Φ : Array ℕ × Array 𝔽 → Prop)
    (hΦ : ∀ s : Array ℕ × Array 𝔽 × ℕ × ℕ, s.1.size = s.2.1.size →
      auto_S s.1 s.2.1 g = (1 - a) * auto_HS b ta va ka g ta.size + a * auto_HS b tb vb kb g tb.size →
        Φ (s.1, s.2.1)) :
    Φ (auto_merge a b (ta, va, ka) (tb, vb, kb)) := by
  unfold auto_merge
  simp only [Id.run_bind, Id.run_pure]
  refine auto_loop (β := Array ℕ × Array 𝔽 × ℕ × ℕ) _ (fun s => (ta.size - s.2.2.1) + (tb.size - s.2.2.2))
    (fun s => s.1.size = s.2.1.size ∧ s.2.2.1 ≤ ta.size ∧ s.2.2.2 ≤ tb.size ∧
      auto_S s.1 s.2.1 g = (1 - a) * auto_HS b ta va ka g s.2.2.1 + a * auto_HS b tb vb kb g s.2.2.2)
    (fun s => Φ (s.1, s.2.1)) ?_ _ ?_
  · rintro ⟨oc, ov, i, j⟩ ⟨h1, hi, hj, hS⟩
    dsimp only at h1 hi hj hS ⊢
    by_cases hl : i < ta.size ∨ j < tb.size
    · rw [if_pos (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using hl)]
      by_cases c1 : j ≥ tb.size ∨ (i < ta.size ∧ ta.getD i 0 < tb.getD j 0)
      · rw [if_pos (by simpa only [ge_iff_le, Array.getD_eq_getD_getElem?, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] using c1)]
        have hi' : i < ta.size := by (clear * - hi hj hl c1; omega)
        refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, beq_iff_eq, mul_ite, Nat.add_left_cancel_iff], by dsimp only; (clear * - hi'; omega), by dsimp only; omega, ?_⟩, by dsimp only; (clear * - hj hi'; omega)⟩
        dsimp only
        rw [auto_S_push _ _ _ _ _ h1, hS, auto_HS_succ, auto_V1]
        ring
      · rw [if_neg (by simpa only [ge_iff_le, Array.getD_eq_getD_getElem?, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_le, not_and, not_lt] using c1)]
        by_cases c2 : i ≥ ta.size ∨ tb.getD j 0 < ta.getD i 0
        · rw [if_pos (by simpa only [ge_iff_le, Array.getD_eq_getD_getElem?, Bool.or_eq_true, decide_eq_true_eq] using c2)]
          have hj' : j < tb.size := by (clear * - c1; omega)
          refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, beq_iff_eq, mul_ite, Nat.add_left_cancel_iff], by dsimp only; (clear * - hi; omega), by dsimp only; (clear * - c1; omega), ?_⟩, by dsimp only; (clear * - c1; omega)⟩
          dsimp only
          rw [auto_S_push _ _ _ _ _ h1, hS, auto_HS_succ, auto_V2]
          ring
        · rw [if_neg (by simpa only [ge_iff_le, Array.getD_eq_getD_getElem?, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] using c2)]
          have hi' : i < ta.size := by (clear * - c2; omega)
          have hj' : j < tb.size := by (clear * - c1; omega)
          have hab : tb.getD j 0 = ta.getD i 0 := by (clear * - c1 c2; omega)
          have hV := auto_V3 a b (va.getD i 0) (vb.getD j 0) (ka.getD i 0) (kb.getD j 0)
          by_cases hc : (ka.getD i 0 != 2 && kb.getD j 0 != 2) = true
          · rw [if_pos hc] at hV ⊢
            refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, beq_iff_eq, mul_ite, Nat.add_left_cancel_iff], by dsimp only; (clear * - c2; omega), by dsimp only; (clear * - c1; omega), ?_⟩, by dsimp only; (clear * - c1 c2; omega)⟩
            dsimp only
            rw [auto_S_push _ _ _ _ _ h1, hS, auto_HS_succ, auto_HS_succ, hV, hab]
            ring
          · rw [if_neg hc] at hV ⊢
            refine ⟨⟨by simp only [Array.getD_eq_getD_getElem?, Array.size_push, h1, beq_iff_eq, Nat.add_left_cancel_iff], by dsimp only; (clear * - c2; omega), by dsimp only; (clear * - c1; omega), ?_⟩, by dsimp only; (clear * - c1 c2; omega)⟩
            dsimp only
            rw [auto_S_push _ _ _ _ _ h1, hS, auto_HS_succ, auto_HS_succ, hV, hab]
            ring
    · rw [if_neg (by simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] using hl)]
      exact hΦ (oc, ov, i, j) h1 (by rw [hS, show i = ta.size by (clear * - hi hl; omega), show j = tb.size by (clear * - hj hl; omega)])
  · simp only [Array.mkEmpty_eq, List.size_toArray, List.length_nil, zero_le, auto_S, Finset.range_zero, Array.getD_eq_getD_getElem?, not_lt_zero, not_false_eq_true, getElem?_neg, Option.getD_none, zero_mul, Finset.sum_const_zero, auto_HS, Finset.sum_empty, mul_zero, add_zero, and_self]

/-- One automaton step on a test function. -/
def auto_T (R : ℕ) (a b : 𝔽) (g : ℕ → 𝔽) (c : ℕ) : 𝔽 :=
  (1 - a) * auto_e b c * g (c / 2) + a * auto_e b (c + R) * g ((c + R) / 2)

theorem auto_step_sum (R : ℕ) (a b : 𝔽) (cs : Array ℕ) (vs : Array 𝔽) (g : ℕ → 𝔽) :
    auto_S (autoStepPG R a b cs vs).1 (autoStepPG R a b cs vs).2 g = auto_S cs vs (auto_T R a b g) := by
  rw [auto_autoStepP_eq]
  have hA := auto_half_sum cs vs b 0 g
  have hB := auto_half_sum cs vs b R g
  generalize auto_half cs vs b 0 = A at hA ⊢
  generalize auto_half cs vs b R = B at hB ⊢
  obtain ⟨ta, va, ka⟩ := A
  obtain ⟨tb, vb, kb⟩ := B
  dsimp only at hA hB
  refine auto_merge_gen a b ta va ka tb vb kb g
    (fun r => auto_S r.1 r.2 g = auto_S cs vs (auto_T R a b g)) fun s _ h => ?_
  dsimp only
  rw [h, hA, hB]
  unfold auto_S auto_T
  simp only [add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The composed steps. -/
def auto_Tc (R : ℕ) (A B : ℕ → 𝔽) : List ℕ → (ℕ → 𝔽) → (ℕ → 𝔽)
  | [], g => g
  | k :: l, g => auto_T R (A k) (B k) (auto_Tc R A B l g)

theorem auto_nat (t u m : ℕ) :
    (t + 2 * u) % 2 ^ (m + 1) % 2 = t % 2 ∧ (t + 2 * u) % 2 ^ (m + 1) / 2 = (t / 2 + u) % 2 ^ m ∧
      (t + 2 * u) / 2 ^ (m + 1) = (t / 2 + u) / 2 ^ m := by
  rw [pow_succ']
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]; (clear * - t u; omega)
  · rw [Nat.mod_mul_right_div_self, show (t + 2 * u) / 2 = t / 2 + u from Nat.add_mul_div_left t u (by decide)]
  · rw [← Nat.div_div_eq_div_mul, show (t + 2 * u) / 2 = t / 2 + u from Nat.add_mul_div_left t u (by decide)]

theorem auto_eqW_cons (r : 𝔽) (rs : List 𝔽) (x : ℕ) :
    eqWG (r :: rs) x = auto_e r x * eqWG rs (x / 2) := rfl

theorem auto_term (b : 𝔽) (bs : List 𝔽) (g : ℕ → 𝔽) (m t u : ℕ) :
    eqWG (b :: bs) ((t + 2 * u) % 2 ^ (m + 1)) * g ((t + 2 * u) / 2 ^ (m + 1)) =
      auto_e b t * (eqWG bs ((t / 2 + u) % 2 ^ m) * g ((t / 2 + u) / 2 ^ m)) := by
  obtain ⟨h1, h2, h3⟩ := auto_nat t u m
  rw [auto_eqW_cons, h2, h3, mul_assoc]
  congr 1
  unfold auto_e; rw [h1]

theorem auto_e_even (r : 𝔽) (j : ℕ) : auto_e r (2 * j) = 1 - r := by
  unfold auto_e; rw [if_neg (by (clear * - j; omega))]

theorem auto_e_odd (r : 𝔽) (j : ℕ) : auto_e r (2 * j + 1) = r := by
  unfold auto_e; rw [if_pos (by (clear * - j; omega))]

theorem auto_sum_double (f : ℕ → 𝔽) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

theorem auto_Tc_eq (R : ℕ) (A B : ℕ → 𝔽) (g : ℕ → 𝔽) (m : ℕ) :
    ∀ k0 s, auto_Tc R A B (List.range' k0 m) g s =
      ∑ j ∈ Finset.range (2 ^ m), eqWG ((List.range' k0 m).map A) j *
        eqWG ((List.range' k0 m).map B) ((s + R * j) % 2 ^ m) * g ((s + R * j) / 2 ^ m) := by
  induction m with
  | zero => intro k0 s; simp only [List.range'_zero, auto_Tc, pow_zero, Finset.range_one, List.map_nil, eqWG, mul_one, Nat.div_one, one_mul, Finset.sum_singleton, mul_zero, add_zero]
  | succ m ih =>
    intro k0 s
    simp only [List.range'_succ, auto_Tc, List.map_cons]
    unfold auto_T
    rw [ih, ih, show Finset.range (2 ^ (m + 1)) = Finset.range (2 * 2 ^ m) by rw [pow_succ'],
      auto_sum_double, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show s + R * (2 * j) = s + 2 * (R * j) by ring, mul_assoc (eqWG _ (2 * j)), auto_term, auto_eqW_cons,
        show 2 * j / 2 = j from Nat.mul_div_right j (by decide), auto_e_even]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show s + R * (2 * j + 1) = s + R + 2 * (R * j) by ring, mul_assoc (eqWG _ (2 * j + 1)), auto_term,
        auto_eqW_cons, show (2 * j + 1) / 2 = j by rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_add], auto_e_odd]
      ring

theorem auto_fold (R : ℕ) (A B : ℕ → 𝔽) (l : List ℕ) (s : Array ℕ × Array 𝔽) (g : ℕ → 𝔽) :
    auto_S (l.foldl (fun b a => ((autoStepPG R (A a) (B a) b.1 b.2).1, (autoStepPG R (A a) (B a) b.1 b.2).2))
        s).1
      (l.foldl (fun b a => ((autoStepPG R (A a) (B a) b.1 b.2).1, (autoStepPG R (A a) (B a) b.1 b.2).2)) s).2 g =
      auto_S s.1 s.2 (auto_Tc R A B l g) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons, ih]
    exact auto_step_sum R (A k) (B k) s.1 s.2 _

theorem auto_listsum (f : ℕ → 𝔽) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty]
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem auto_out (cs : Array ℕ) (vs : Array 𝔽) (g : ℕ → 𝔽) :
    (((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0)).toList.map fun cv => cv.2 * g cv.1).sum =
      auto_S cs vs g := by
  simp only [Array.toList_map, Array.toList_range, List.map_map]
  rw [auto_listsum]; rfl

theorem auto_init (st : Array (ℕ × 𝔽)) (h : ℕ → 𝔽) :
    auto_S (st.map (·.1)) (st.map (·.2)) h = (st.toList.map fun sv => sv.2 * h sv.1).sum := by
  unfold auto_S
  rw [← auto_listsum]
  congr 1
  apply List.ext_getElem (by simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.size_map, List.length_map, List.length_range, Array.length_toList])
  intro i h1 h2
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.size_map, List.length_map, List.length_range] at h1
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.size_map, List.getElem_map, List.getElem_range, h1, getElem?_pos, Option.map_some, Option.getD_some, Array.getElem_toList]

theorem auto_rx (rx : Array 𝔽) (xs : Array ℕ) :
    (List.range' 0 xs.size).map (fun a => rx.getD (xs.getD a 0) 0) = xs.toList.map fun i => rx.getD i 0 := by
  apply List.ext_getElem (by simp only [Array.getD_eq_getD_getElem?, List.length_map, List.length_range', Array.length_toList])
  intro i h1 h2
  simp only [Array.getD_eq_getD_getElem?, List.length_map, List.length_range'] at h1
  simp only [Array.getD_eq_getD_getElem?, List.getElem_map, List.getElem_range', one_mul, zero_add, h1, getElem?_pos, Option.getD_some, Array.getElem_toList]

theorem auto_ry (ry : Array 𝔽) (n : ℕ) : (List.range' 0 n).map (fun a => ry.getD a 0) = sub ry 0 n := by
  unfold sub
  rw [List.range_eq_range']
  simp only [Array.getD_eq_getD_getElem?, zero_add]

/-- **The automaton** (statement): on states sorted with distinct keys, the final states carry
`Σ_s v_s Σ_j eq(r_x,xs, j)·eq(r_y[0,n), (s + R·j) mod 2^n)` on `(s + R·j) / 2^n`. Owner L-A. -/
theorem runAuto_eq (P : PtG 𝔽) (xs : Array ℕ) (R : ℕ) (st : Array (ℕ × 𝔽))
    (hs : st.toList.Pairwise fun a b ↦ a.1 < b.1) (g : ℕ → 𝔽) :
    ((runAutoG P xs R st).toList.map fun cv ↦ cv.2 * g cv.1).sum =
      (st.toList.map fun sv ↦ sv.2 * ((List.range (2 ^ xs.size)).map fun j ↦
        eqWG (xs.toList.map fun i ↦ P.rx.getD i 0) j *
          eqWG (sub P.ry 0 xs.size) ((sv.1 + R * j) % 2 ^ xs.size) * g ((sv.1 + R * j) / 2 ^ xs.size)).sum).sum := by
  unfold runAutoG
  simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have hn : [:xs.size].size = xs.size := by simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one]
  rw [hn, auto_out, auto_fold R (fun a => P.rx.getD (xs.getD a 0) 0) (fun a => P.ry.getD a 0), auto_init]
  refine congrArg List.sum (List.map_congr_left fun sv _ => ?_)
  rw [auto_Tc_eq, auto_listsum, auto_rx, auto_ry]

section L1
variable [KRing 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

end L1

section L1
variable [KRing 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

end L1

/-! ## The executable evaluator is the twin at `FE` (S2GT-W)

Each executable function equals its twin at `𝔽 = FE` by its equation lemmas (the twins differ by `mulI` against
`*`, `fmul`/`wmul`/`FE.smulBase` against the weights' map, and `Pt` against `PtG FE`). -/

end Lvm.Typed.K
