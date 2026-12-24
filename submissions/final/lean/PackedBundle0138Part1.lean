import PackedBundle0121
import PackedBundle0120
import PackedBundle0121Part1
import LvmSelfEval
import PackedBundle0128Part1
import LvmDecideBase
import LvmE2QFieldCorrect

section BroadPackedBundle0128
section ScopeLvmQWhirBatch


/-!
# QA2: `eq` tables, powers and dot products (WHIR fold kernel, batching `λ`, stacked batching)

* **`eqTab`**: the `eq` table of a point by levels (WP-10's `eqLevel` written with the builder):
  each level prepends one coordinate `ρ`, a loop of dims `[k]` with two rows
  `T'[2x] = T[x]·(1+ρ)`, `T'[2x+1] = T[x]·ρ`. Processing the coordinates `n−1, …, 0` from the
  table `[1]` gives `F`'s `eqKernelA` (`eqKernelA_getD`: entry `x` is `eqW pt x`); with `rev` the
  two factors swap and the table is reversed (`eqW_compl`), which the level-0 row fold reads.
  Cost: `2^(n+1) − 2` `E·E` rows + `n` `lin` rows.
* **`pows`**: `1, λ, …, λ^(2^a)` (`F`'s `powers`, for the query weights and the stacked scales):
  a copy of `1`, then a loop with the running product.
* **`dotG`**: `Σ_{i<n} x_i · y_i` (`n ≤ 2^a`: the loop runs `2^a` terms, the difference row stops at
  `n`, so non-power-of-two counts are exact) at affine cells (`F`'s `dot`: the enforced sum
  `Σ_q λ^q fold_q`, the stacked target and basis): a running `muladd` and one difference row.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm Lvm.Loop

/-! ## `eqKernelA` is `eqW` -/

theorem eqW_append : ∀ (a b : List FE) (x : Nat),
    eqW (a ++ b) x = eqW a (x % 2 ^ a.length) * eqW b (x / 2 ^ a.length)
  | [], b, x => by simp [eqW]
  | r :: a, b, x => by
    simp only [List.cons_append, eqW, List.length_cons]
    rw [eqW_append a b (x / 2)]
    have h1 : x % 2 ^ (a.length + 1) % 2 = x % 2 := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have h2 : x % 2 ^ (a.length + 1) / 2 = x / 2 % 2 ^ a.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : x / 2 / 2 ^ a.length = x / 2 ^ (a.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    simp only [h1, h2, h3]; ring

theorem eqKernelA_toList (pt : List FE) : (eqKernelA pt).toList = eqKernel pt := by
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih =>
    simp only [eqKernelA, eqKernel, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [Array.toList_append, Array.toList_map, Array.toList_map, ih]

theorem eqKernel_length (pt : List FE) : (eqKernel pt).length = 2 ^ pt.length := by
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih =>
    simp only [eqKernel, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [List.length_append, List.length_map, List.length_map, ih]; simp [pow_succ]; ring

theorem eqKernel_get? (pt : List FE) : ∀ x < 2 ^ pt.length, (eqKernel pt)[x]? = some (eqW pt x) := by
  induction pt using List.reverseRecOn with
  | nil => intro x hx; simp at hx; subst hx; simp [eqKernel, eqW]
  | append_singleton l r ih =>
    intro x hx
    have hs := eqKernel_length l
    have hT : eqKernel (l ++ [r]) = (eqKernel l).map (· * (1 + r)) ++ (eqKernel l).map (· * r) := by
      simp [eqKernel, List.foldl_append]
    rw [hT, eqW_append]
    simp only [List.length_append, List.length_singleton] at hx
    by_cases hlt : x < 2 ^ l.length
    · rw [List.getElem?_append_left (by simp [hs, hlt]), List.getElem?_map, ih x hlt]
      simp [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, eqW]
      left; rw [sub_eq_add_neg, CharTwo.neg_eq]
    · have hge : 2 ^ l.length ≤ x := by (clear * - hlt; omega)
      have hlt2 : x - 2 ^ l.length < 2 ^ l.length := by rw [pow_succ] at hx; (clear * - hx hlt; omega)
      rw [List.getElem?_append_right (by simp [hs, hge]), List.getElem?_map, List.length_map, hs,
        ih _ hlt2]
      have hmod : x % 2 ^ l.length = x - 2 ^ l.length := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have hdiv : x / 2 ^ l.length = 1 := by
        apply Nat.div_eq_of_lt_le <;> [rw [pow_succ] at hx; skip] <;> (clear * - hlt hx; omega)
      simp [hmod, hdiv, eqW, mul_comm]

/-- **`F`'s `eq` table**: entry `x` of `eqKernelA pt` is `eqW pt x` (first coordinate lowest). -/
theorem eqKernelA_getD (pt : List FE) (x : Nat) (hx : x < 2 ^ pt.length) :
    (eqKernelA pt).getD x 0 = eqW pt x := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, eqKernelA_toList, eqKernel_get? pt x hx]
  rfl

/-- The reversed table is the table of the complemented point (`1 − r = 1 + r`). -/
theorem eqW_compl : ∀ (pt : List FE) (x : Nat), x < 2 ^ pt.length →
    eqW (pt.map (1 + ·)) x = eqW pt (2 ^ pt.length - 1 - x)
  | [], x, hx => by simp [eqW]
  | r :: pt, x, hx => by
    simp only [List.map_cons, eqW, List.length_cons] at hx ⊢
    have hx2 : x / 2 < 2 ^ pt.length := by rw [pow_succ] at hx; omega
    rw [eqW_compl pt (x / 2) hx2]
    have hy : (2 ^ (pt.length + 1) - 1 - x) / 2 = 2 ^ pt.length - 1 - x / 2 := by
      rw [pow_succ] at hx ⊢; omega
    have hpar : (2 ^ (pt.length + 1) - 1 - x) % 2 = 1 ↔ ¬ (x % 2 = 1) := by
      rw [pow_succ] at hx ⊢; (clear * - hx2; omega)
    rw [hy]
    by_cases h : x % 2 = 1
    · rw [if_pos h, if_neg (by rw [hpar]; exact not_not.mpr h)]
      congr 1
    · rw [if_neg h, if_pos (hpar.mpr h)]
      congr 1; rw [sub_eq_add_neg, CharTwo.neg_eq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-! ## The `eq` table gadget -/

/-- The coordinate a level prepends: `α_i`, or `1 + α_i` for the reversed table. -/
def eqCoord (rev : Bool) (α : FE) : FE := if rev then 1 + α else α

/-- The levels of an `eq` table: prepend the coordinates `is` (in order) to the table at `tb`
(`2^k` cells); the base of the final table. `al i` holds `α_i`; `z` an `E` zero cell. -/
def eqTabGo (al : Nat → Cell) (z : Cell) (rev : Bool) : List Nat → Nat → Nat → BM Nat
  | [], tb, _ => pure tb
  | i :: is, tb, k => do
    let o ← lin .E 0 1 (al i) (al i)
    let p ← getPtr
    let _ ← loop [k] [⟨.muladd, .E, [.abs ⟨.E, tb, [1]⟩, (if rev then al i else o).opd, z.opd]⟩,
      ⟨.muladd, .E, [.abs ⟨.E, tb, [1]⟩, (if rev then o else al i).opd, z.opd]⟩]
    eqTabGo al z rev is p.e (k + 1)

variable {c : Ctx} {M : Mem}

/-- With at least one coordinate to prepend, `eqTabGo` leaves the `E` pointer immediately
after its final table of `2^(k + is.length)` cells. -/
theorem eqTabGo_end (al : Nat → Cell) (z : Cell) (rev : Bool) :
    ∀ (is : List Nat) (tb k : Nat) (p : Ptr), is ≠ [] →
      (p.adv (eqTabGo al z rev is tb k p).2).e =
        (eqTabGo al z rev is tb k p).1 + 2 ^ (k + is.length)
  | [], _, _, _, hn => (hn rfl).elim
  | i :: is, tb, k, p, _ => by
    simp only [eqTabGo, bind_apply, getPtr, List.nil_append, Ptr.adv_nil,
      Ptr.adv_append]
    cases is with
    | nil =>
      simp only [eqTabGo, pure_apply, Ptr.adv_nil, List.length_cons, List.length_nil,
        Nat.zero_add]
      rw [loop_adv]
      simp [ltw, LRow.w, Row.w, Row.writes, pow_succ]
      omega
    | cons j js =>
      rw [eqTabGo_end al z rev (j :: js) _ (k + 1) _ (by simp)]
      simp only [List.length_cons]
      congr 2
      omega

theorem eqTabGo_spec (al : Nat → Cell) (z : Cell) (rev : Bool) (hz : z.val M = 0)
    (hal : ∀ i, (al i).ty = .E) :
    ∀ (is : List Nat) (tb k : Nat) (pt : List FE) (p : Ptr), pt.length = k →
      SegsHold c M p (eqTabGo al z rev is tb k p).2 →
      (∀ x < 2 ^ k, M.e (tb + x) = eqW pt x) →
      ∀ x < 2 ^ (k + is.length), M.e ((eqTabGo al z rev is tb k p).1 + x) =
        eqW ((is.map fun i => eqCoord rev ((al i).val M)).reverse ++ pt) x
  | [], tb, k, pt, p, _, _, hT => by simpa [eqTabGo, pure_apply] using hT
  | i :: is, tb, k, pt, p, hk, h, hT => by
    simp only [eqTabGo, bind_apply, getPtr, pure_apply, List.nil_append, List.append_nil,
      Ptr.adv_nil] at h ⊢
    rw [segsHold_append] at h
    have ho := lin_spec h.1
    set p₁ := p.adv (lin Ty.E 0 1 (al i) (al i) p).2 with hp₁
    rw [segsHold_append] at h
    have hT' : ∀ x < 2 ^ (k + 1), M.e (p₁.e + x) = eqW (eqCoord rev ((al i).val M) :: pt) x := by
      intro x hx
      have hx2 : x / 2 < 2 ^ [k].sum := by simp; rw [pow_succ] at hx; (clear * - hx; omega)
      have hu : unflat [k] (x / 2) = [x / 2] := by simp [unflat, Nat.mod_eq_of_lt (by simpa using hx2)]
      have r0 := loop_rel h.2.1 (jf := x / 2) (t := 0) hx2 (by simp)
      have r1 := loop_rel h.2.1 (jf := x / 2) (t := 1) hx2 (by simp)
      have hTx := hT (x / 2) (by simpa using hx2)
      have hov : (lin Ty.E 0 1 (al i) (al i) p).1.val M = 1 + (al i).val M := by
        rw [ho, ofK_zero, ofK_one, zero_mul, add_zero, add_comm]
      cases rev <;>
      · simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
          LoopOut.cell_val, Opd.val_abs, Cell.opd, if_true, if_false, Bool.false_eq_true] at r0 r1
        simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E,
          Cell.addr] at r0 r1
        have hzv : M.rd z.ty z.n = 0 := hz
        have hav : M.rd (al i).ty (al i).n = (al i).val M := rfl
        have hov' : M.rd (lin Ty.E 0 1 (al i) (al i) p).1.ty (lin Ty.E 0 1 (al i) (al i) p).1.n =
            1 + (al i).val M := hov
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · have ex : x = 2 * (x / 2) := by (clear * - h0; omega)
          rw [ex, r0, hTx, hzv, add_zero, eqW_even]
          simp only [eqCoord, hav, hov', Bool.false_eq_true, if_true, if_false, sub_eq_add_neg,
            CharTwo.neg_eq]
          first | ring1 |
            linear_combination (-(eqW pt (x / 2))) * (CharTwo.two_eq_zero (R := FE))
        · have ex : x = 2 * (x / 2) + 1 := by (clear * - h1; omega)
          rw [ex, show p₁.e + (2 * (x / 2) + 1) = p₁.e + 1 + 2 * (x / 2) by ring, r1, hTx, hzv,
            add_zero, eqW_odd]
          simp only [eqCoord, hav, hov', Bool.false_eq_true, if_true, if_false, sub_eq_add_neg,
            CharTwo.neg_eq]
          ring
    have ih := eqTabGo_spec al z rev hz hal is p₁.e (k + 1) (eqCoord rev ((al i).val M) :: pt)
      (p₁.adv (loop [k] _ p₁).2) (by simp [hk]) h.2.2 hT'
    intro x hx
    rw [List.length_cons, show k + (is.length + 1) = k + 1 + is.length by ring] at hx
    rw [ih x hx]
    simp

/-- **The `eq` table of `n` coordinates** `α_i = (al i).val` (`rev`: of `1 + α_i`), from an `E`
cell `one` holding `1`; the base cell of the `2^n` entries. -/
def eqTab (al : Nat → Cell) (z one : Cell) (rev : Bool) (n : Nat) : BM Nat :=
  eqTabGo al z rev (List.range n).reverse one.n 0

/-- For a positive number of coordinates, `eqTab` leaves the `E` pointer immediately after
the returned table of `2^n` cells. -/
theorem eqTab_end (al : Nat → Cell) (z one : Cell) (rev : Bool) {n : Nat}
    (hn : 0 < n) (p : Ptr) :
    (p.adv (eqTab al z one rev n p).2).e = (eqTab al z one rev n p).1 + 2 ^ n := by
  simpa [eqTab] using eqTabGo_end al z rev (List.range n).reverse one.n 0 p (by
    intro he
    have := congrArg List.length he
    simp at this
    (clear * - hn this; omega))

theorem eqTab_spec (al : Nat → Cell) (z one : Cell) (rev : Bool) (n : Nat) {p : Ptr}
    (h : SegsHold c M p (eqTab al z one rev n p).2) (hz : z.val M = 0) (hal : ∀ i, (al i).ty = .E)
    (hone : M.e one.n = 1) :
    ∀ x < 2 ^ n, M.e ((eqTab al z one rev n p).1 + x) =
      eqW ((List.range n).map fun i => eqCoord rev ((al i).val M)) x := by
  intro x hx
  have := eqTabGo_spec al z rev hz hal (List.range n).reverse one.n 0 [] p rfl h
    (fun y hy => by simp at hy; subst hy; simpa [eqW] using hone) x (by simpa using hx)
  rw [eqTab, this]
  simp [List.map_reverse]

/-- **Q_arith_eq, `eq` tables**: the table is `F`'s `eqKernelA αs`, entry by entry; reversed with
`rev` (the level-0 row fold's `e[k] = eq[2^l − 1 − k]`). -/
theorem eqTab_eq (al : Nat → Cell) (z one : Cell) (rev : Bool) {p : Ptr} (αs : List FE)
    (h : SegsHold c M p (eqTab al z one rev αs.length p).2) (hz : z.val M = 0)
    (hal : ∀ i, (al i).ty = .E) (hone : M.e one.n = 1)
    (hv : ∀ i < αs.length, (al i).val M = αs.getD i 0) :
    ∀ x < 2 ^ αs.length, M.e ((eqTab al z one rev αs.length p).1 + x) =
      (eqKernelA αs).getD (if rev then 2 ^ αs.length - 1 - x else x) 0 := by
  intro x hx
  rw [eqTab_spec al z one rev αs.length h hz hal hone x hx]
  have hm : (List.range αs.length).map (fun i => eqCoord rev ((al i).val M)) =
      αs.map (eqCoord rev) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hv i (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [hm]
  cases rev
  · have e : eqCoord false = fun a => a := funext fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [e, List.map_id', eqKernelA_getD αs x hx]
  · have e : eqCoord true = fun a => 1 + a := funext fun _ => rfl
    simp only [↓reduceIte]
    rw [e, eqW_compl αs x hx, eqKernelA_getD αs _ (by (clear * - hx; omega))]

/-! ## Powers and dot products -/

/-- **`1, λ, …, λ^(2^a)`** at consecutive `E` cells from the returned one (`one` holds `1`). -/
def pows (a : Nat) (lam one z : Cell) : BM Nat := do
  let o ← copy one
  let _ ← loop [a] [⟨.muladd, .E, [.prev 0, lam.opd, z.opd]⟩]
  pure o.n

theorem pows_spec {a : Nat} {lam one z : Cell} {p : Ptr} (h : SegsHold c M p (pows a lam one z p).2)
    (hz : z.val M = 0) (hone : one.val M = 1) (hE : one.ty = .E) :
    ∀ i ≤ 2 ^ a, M.e ((pows a lam one z p).1 + i) = lam.val M ^ i := by
  simp only [pows, bind_apply, pure_apply, List.append_nil] at h ⊢
  rw [segsHold_append] at h
  have hc := lin_spec h.1
  have hp1 : (p.adv (copy one p).2).e = p.e + 1 := by
    simp [copy, lin, rowRes, Ptr.adv, segsW_eq_sum, Seg.w, Row.w, Row.writes, hE]
  have hcn : (copy one p).1.n = p.e := by simp [copy, lin, rowRes, hE, Ptr.at]
  have h0 : M.e p.e = 1 := by
    have : (copy one p).1.val M = M.e p.e := by simp [copy, lin, rowRes, hE, Ptr.at, Cell.val, Mem.rd_E]
    rw [← this]; simp only [copy] at hc ⊢; rw [hc, hone, ofK_zero]; ring
  rw [hcn]
  intro i hi
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have hjf : i < 2 ^ [a].sum := by simpa using hi
    have r := loop_rel h.2 (jf := i) (t := 0) hjf (by simp)
    simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
      LoopOut.cell_val, Cell.opd, Opd.val_abs] at r
    rw [Opd.val_prev M _ hjf] at r
    simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, Mem.rd_E, hp1,
      Cell.addr] at r
    have hzv : M.rd z.ty z.n = 0 := hz
    rw [show p.e + (i + 1) = p.e + 1 + i by ring, r, hzv, add_zero, ih (by (clear * - hi; omega)), pow_succ]
    rfl

/-- `F`'s `powers`: entry `i` is `base^i`. -/
theorem powers_getD (b : FE) : ∀ (n i : Nat), i < n → (powers b n).getD i 0 = b ^ i := by
  have key : ∀ (acc : FE) (n i : Nat), i < n → (powersFrom acc b n).getD i 0 = acc * b ^ i := by
    intro acc n
    induction n generalizing acc with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      cases i with
      | zero => simp [powersFrom]
      | succ i => simp only [powersFrom, List.getD_cons_succ]; rw [ih _ i (by (clear * - hi; omega))]; ring
  intro n i hi
  rw [powers, key 1 n i hi, one_mul]

/-- **`Σ_i x_i · y_i`** over `2^a` terms, `x_i`, `y_i` at the `E` cells `xb + xs·i`, `yb + ys·i`. -/
def dotG (a n xb xs yb ys : Nat) : BM Cell := do
  let p ← getPtr
  let s ← loop [a] [⟨.muladd, .E, [.abs ⟨.E, xb, [xs]⟩, .abs ⟨.E, yb, [ys]⟩, .prev 0]⟩]
  add (s.cell 0 (n - 1)) (ec (p.e - 1))

theorem dotG_spec {p : Ptr} {a n xb xs yb ys : Nat} (h : SegsHold c M p (dotG a n xb xs yb ys p).2)
    (hp : 1 ≤ p.e) (hn : 1 ≤ n) (hna : n ≤ 2 ^ a) :
    (dotG a n xb xs yb ys p).1.val M =
      ∑ i ∈ Finset.range n, M.e (xb + xs * i) * M.e (yb + ys * i) := by
  simp only [dotG, bind_apply, getPtr, pure_apply, List.nil_append, Ptr.adv_nil] at h ⊢
  rw [segsHold_append] at h
  have hs := lin_spec h.2
  simp only [add] at hs ⊢
  rw [hs]
  have hstep : ∀ x < 2 ^ a, M.e (p.e + 1 * x) =
      M.e (xb + xs * x) * M.e (yb + ys * x) + M.e (p.e - 1 + 1 * x) := by
    intro x hx
    have hjf : x < 2 ^ [a].sum := by simpa using hx
    have hu : unflat [a] x = [x] := by simp [unflat, Nat.mod_eq_of_lt hx]
    have r := loop_rel h.1 (jf := x) (t := 0) hjf (by simp)
    simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
      LoopOut.cell_val, Opd.val_abs] at r
    rw [Opd.val_prev M _ hjf] at r
    simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E] at r
    simp only [Nat.one_mul]
    rw [r]
  have hpre := prefix_cells M.e p.e 1 (2 ^ a) hp _ hstep
  have hl := hpre n hna
  simp only [Nat.one_mul] at hl
  have hc : (LoopOut.cell ⟨p, [a], [⟨.muladd, .E, [.abs ⟨.E, xb, [xs]⟩, .abs ⟨.E, yb, [ys]⟩,
      .prev 0]⟩]⟩ 0 (n - 1)).val M = M.e (p.e - 1 + n) := by
    simp [LoopOut.cell_val, lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Mem.rd_E]
    congr 1; (clear * - hp hn; omega)
  simp only [loop_apply] at hc ⊢
  rw [hc, hl, ofK_one, ofK_zero, one_mul, add_zero, Cell.val_E, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]

/-- `F`'s `dot` on lists of one length is the sum of the products. -/
theorem foldl_add_id : ∀ (l : List FE) (a : FE), l.foldl (fun x1 x2 => x1 + x2) a = a + l.sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_id l]; simp [add_assoc]

theorem dot_eq_sum : ∀ (l r : List FE), l.length = r.length →
    Lvm.dot l r = ∑ i ∈ Finset.range l.length, l.getD i 0 * r.getD i 0
  | [], [], _ => by simp [Lvm.dot]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l, y :: r, h => by
    have ih := dot_eq_sum l r (by simpa using h)
    simp only [Lvm.dot, foldl_add_id, zero_add] at ih ⊢
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

end Lvm.Loop.Build

end ScopeLvmQWhirBatch

section ScopeLvmQAccParts
-- New for lvm (AC-Q): the two sums of Q_acc (BLUEPRINT §12.5 steps 1 and 4). Reuses QA2's
-- `eqTab`/`eqTab_spec`/`eqW_append` (`LvmQWhirBatch`) and the building blocks of `LvmQAccBase`.




-- (GOLF2: 25 declarations that `certified` does not use moved verbatim to `LvmQAccSoundOff`, outside its import closure.)

-- ===== merged from `LvmQAccBase` (GOLF module merge: `LvmQAccBase.lean` is now a stub importing `LvmQAccParts`) =====
section
-- New for lvm (AC-Q). Searched for reusable straight-line chains: QA2's `dotG`/`pows`/`eqTab`
-- (`LvmQWhirBatch`, loops over affine cells, reused for the `eq` tables), Q_sig's `Ok`/`seqAll`
-- helpers (`LvmQSigHdr`, reused), FR's `FRVIR*` (R1CS, no LoopIR). The glue chains below (a dot
-- product over arbitrary cells, Horner, the line point, gated `E` equalities) had no counterpart.

/-!
# Q_acc's building blocks (BLUEPRINT §12.5)

Straight-line gadgets over `E` cells, each with a pointer-generic spec (QL's frame form):

* `ldE q`: the `E` scalar of stream lanes `q, q+1, q+2` (`ldE_feAt`: `F`'s `feAt Σ (8q)` on
  streamed cells); `ldEs qs`: one per entry.
* `macChain l acc`: `acc + Σ a·b` over the cell pairs `l` (one `muladd` row each).
* `horner cs t z`: `polyEval cs t` (`F`'s Horner, constant first; `z` holds `0`).
* `linePt a b t`: `a + t·(a + b)` (the accumulator's line, characteristic 2).
* `assertEqE a b g`: `g·(a + b) = 0` (`a = b` when the gate `g` is `1`).
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1

variable {c : Ctx} {M : Mem}

/-! ## Stream scalars -/

/-- The `E` scalar at stream lanes `q, q + 1, q + 2`. -/
def ldE (q : Nat) : BM Cell := loadE (kc q) (kc (q + 1)) (kc (q + 2))

/-- The scalars at the lanes `qs`, in order. -/
def ldEs (qs : List Nat) : BM (List Cell) := seqAll (qs.map ldE)

/-- The scalars at the lanes `qs` at consecutive `E` cells; their first cell. -/
def ldEsB (qs : List Nat) : BM Nat := do
  let p ← getPtr
  let _ ← ldEs qs
  pure p.e

/-! ## A dot product with `K` cells -/

/-! ## Constants -/

/-- The `E` constants `0` and `1` (`x + x + k'`, from any `K` cell `x`), at `p.e`, `p.e + 1`. -/
def consts (x : Nat) : BM (Cell × Cell) := do
  let z ← const .E 0 (kc x)
  let o ← const .E 1 (kc x)
  pure (z, o)

/-! ## Dot products over cell pairs -/

/-- `acc + Σ a·b` over the pairs, one `E` `muladd` row per pair. -/
def macChain : List (Cell × Cell) → Cell → BM Cell
  | [], acc => pure acc
  | ab :: l, acc => do
    let acc' ← mulAdd .E ab.1 ab.2 acc
    macChain l acc'

/-! ## Horner and the line -/

/-- `polyEval cs t` (constant first): `z` (a cell holding `0`) for no coefficient, else
`horner rest · t + c₀`. -/
def horner : List Cell → Cell → Cell → BM Cell
  | [], _, z => pure z
  | c₀ :: cs, t, z => do
    let r ← horner cs t z
    mulAdd .E r t c₀

/-- `a + t·(a + b)`: the point of the line through `a` (at `0`) and `b` (at `1`) at `t`. -/
def linePt (a b t : Cell) : BM Cell := do
  let s ← add a b
  mulAdd .E t s a

/-- The line point of every coordinate pair, in order. -/
def linePts (ab : List (Cell × Cell)) (t : Cell) : BM (List Cell) :=
  seqAll (ab.map fun x => linePt x.1 x.2 t)

/-! ## Gated equalities -/

/-- Assert `g·(a + b) = 0`. -/
def assertEqE (a b g : Cell) : BM Unit := assertEq a b g

theorem assertEqE_spec {a b g : Cell} {p : Ptr} (h : Ok c M (assertEqE a b g) p) (hg : g.val M = 1) :
    a.val M = b.val M := by
  obtain ⟨h1, h2⟩ := h
  simp only [assertEqE, assertEq, bind_apply] at h1 h2
  rw [segsHold_append] at h1
  rw [segsAssert_append] at h2
  have hs := lin_spec h1.1
  have ha := assert0_spec h2.2
  simp only [add] at hs ha
  rw [hg, one_mul] at ha
  have : (lin (jn a.ty b.ty) 1 0 a b p).1.val M = 0 := ha
  rw [hs, ofK_one, ofK_zero, one_mul, add_zero] at this
  exact (CharTwo.add_eq_zero (R := FE)).mp this

/-- Assert `a_i = b_i` for every pair. -/
def assertEqs (ab : List (Cell × Cell)) (g : Cell) : BM (List Unit) :=
  seqAll (ab.map fun x => assertEqE x.1 x.2 g)

end Lvm.QAcc
end
-- ===== end of `LvmQAccBase` =====

/-!
# Q_acc's sums

* **`qyown kb la dk z one fx`** (step 1): `y' = Σ_{k<|fx|} eq(κ', k) · v'_k`, `κ'` the `dk` `E` cells
  from `kb`, `v'_k` the cell `fx[k]` (the child's evaluations of `fixCols`, the table gadget's cells). The
  `eq` table is built as two halves (`la` low coordinates, `dk − la` high ones, `eqW_append`) and
  multiplied per column: `2^la + 2^(dk−la)` table entries instead of `2^dk`.
* **`qpub al z one τp hd vkc nL`** (step 4): `Σ_{i<nL} eq(r', i) · L_i` (`r'` the `τp` cells `al i`), the extension of the
  child's `PUB` lanes `L` at the table point's first `τp` coordinates: `L_i` is stream lane `hd + i`
  except the key lanes `1 … 4`, which are the current proof's `PUB` cells `vkc …` (the child's `pubOf`
  takes `vk` from `V`'s argument, not from its header).
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1

variable {c : Ctx} {M : Mem}

/-! ## Lists of gadgets with pointer-generic values -/

/-! ## `Σ_k eq(pt, k)·x_k` by blocks -/

/-- **`Σ_{k<|xs|} eq(pt, k) · x_k`**, `pt` the `dk` `E` cells `al i`: two half `eq` tables (`la` low
coordinates, `dk − la` high ones), per block `h` of `2^la` entries the chain `Σ_l eqL[l]·x_{h·2^la+l}`,
then `Σ_h eqH[h]·acc_h` (entries past `|xs|` are `z`). -/
def eqDot (al : Nat → Cell) (la dk : Nat) (z one : Cell) (xs : List Cell) : BM Cell := do
  let eL ← eqTab al z one false la
  let eH ← eqTab (fun i => al (la + i)) z one false (dk - la)
  let accs ← forN ((xs.length + 2 ^ la - 1) / 2 ^ la) fun h =>
    macChain ((List.range (2 ^ la)).map fun l => (ec (eL + l), xs.getD (h * 2 ^ la + l) z)) z
  macChain ((List.range ((xs.length + 2 ^ la - 1) / 2 ^ la)).map fun h =>
    (ec (eH + h), accs.getD h default)) z

/-! ## Step 1: `y' = Σ_k eq(κ', k)·v'_k` -/

/-- `y'`: `eqDot` over `κ'` (the `dk` cells from `kb`) and the child's `fixCols` evaluations. -/
def qyown (kb la dk : Nat) (z one : Cell) (fx : List Cell) : BM Cell :=
  eqDot (fun i => ec (kb + i)) la dk z one fx

/-! ## Step 4: the child's `PUB` evaluation -/

/-- Its cell. -/
def pubLaneC (hd vkc i : Nat) : Cell := if 1 ≤ i ∧ i < 5 then kc (vkc + (i - 1)) else kc (hd + i)

/-- `Σ_{i<nL} eq(r', i) · L_i` (`r'` the `τp` cells `al i`; `eqDot` split `τp/2`). -/
def qpub (al : Nat → Cell) (z one : Cell) (τp hd vkc nL : Nat) : BM Cell :=
  eqDot al (τp / 2) τp z one ((List.range nL).map (pubLaneC hd vkc))

end Lvm.QAcc

end ScopeLvmQAccParts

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

/-- **A ground answer whose lane 2 passed the range rows passes `powOK g`** (`powOKR`, V's executable check:
`eToNat c < 2^(192 − g)`). -/
theorem powOK_of_range {g : ℕ} (hg : g ≤ 64) {c : FE} (h : kToNat c.c₂ < 2 ^ (64 - g)) :
    DM.powOKR g c = true := by
  unfold DM.powOKR eToNat
  have h0 : kToNat c.c₀ < 2 ^ 64 := c.c₀.val.toNat_lt
  have h1 : kToNat c.c₁ < 2 ^ 64 := c.c₁.val.toNat_lt
  have he : (2 : ℕ) ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by rw [← pow_add]; congr 1; (clear * - g hg c; omega)
  rw [he, decide_eq_true_eq]
  generalize (2 : ℕ) ^ (64 - g) = A at h ⊢
  (clear * - c A g h0 h1 h; omega)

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

/-- The bit words of the answers. -/
def powWords (as : List (Nat × Nat)) : Nat := (as.map fun a => 64 - a.2).sum

/-- **The PoW block gives V's check**: if its rows hold (at iteration 0) and the `K` cell `q + 2` of the memory read
off the words is lane 2 of the answer `c`, then `powOKR g c`. -/
theorem powBlk_ok (lay : Lay) (z : ℕ → FK) {g bw q : ℕ} (hg : g ≤ 64) {c : FE}
    (hc : (memOf lay z).k (q + 2) = c.c₂) (h : ∀ r ∈ (powBlk g bw q).rows, ARowHolds lay z 0 r) :
    DM.powOKR g c = true := by
  have hv : FE.ofK (aopVal lay z 0 (.cell ⟨.K, q + 2, []⟩)).c₀ = aopVal lay z 0 (.cell ⟨.K, q + 2, []⟩) := rfl
  have := powRange_sem lay z 0 g hg (fun i => .word (bw + i) 0) (.cell ⟨.K, q + 2, []⟩)
    (fun i => ⟨bw + i, 0, rfl⟩) hv h
  apply powOK_of_range hg
  rw [← hc]
  exact this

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

/-- The PoW lanes of `R` rounds from lane `q`. -/
def sc2Pow (R q : Nat) : List Nat := (List.range R).map fun k => q + roundLanes2 * k + 7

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

/-- The `KS` link's outputs. -/
structure KsLinkOut2 where
  /-- The `hk + 5` challenges. -/
  kchal : List C2
  /-- The shift point `ρ'` (`hk`) and the sumcheck's final claim. -/
  shift : List C2
  final : C2
  /-- `Y, in, M, X`. -/
  vals : List C2
  /-- `eq(λ, ·)` (32 values). -/
  om : List C2
  /-- `selXF xl ρ'`. -/
  sel : C2

/-- The lanes of the link from its first answer lane `qa`: the shift sumcheck's first message, the four values. -/
def ksLinkQ1 (hk qa : Nat) : Nat := qa + 10 * hk + 49

/-- The values' lane. -/
def ksLinkQV (hk qa : Nat) : Nat := ksLinkQ1 hk qa + roundLanes2 * hk

/-- **V's `ksLinkD hk xl contRowsF`** at `E2`, `contRowsF = [1, B) ∪ [K + 1, K + 32)` (`B = spongeBlocks`,
`K = ksSplit + 399`), first answer lane `qa`, every check gated by `gate`. -/
def ksLinkG2 (hk xl B K qa : Nat) (gate : Cell) : BM KsLinkOut2 :=
  let kchal := (List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)
  let rho := kchal.take hk
  let vals := (List.range 4).map fun k => ld2 (ksLinkQV hk qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z => g2One z >>= fun one =>
  sc2 hk (ksLinkQ1 hk qa) z >>= fun sh =>
  let rho' := sh.1
  g2PreRec z rho rho' (B - 1) (z, z, one) >>= fun p1 =>
  g2PreRec z rho rho' (K + 31) (z, z, one) >>= fun p2 =>
  g2PreRec z rho rho' K (z, z, one) >>= fun p3 =>
  g2Add p1.1 p2.1 >>= fun s12 => g2Add s12 p3.1 >>= fun cs =>
  g2EqEval z one rho rho' >>= fun ee =>
  g2Prod z one (rho'.drop xl) >>= fun sel =>
  g2Add (vals.getD 1 default) (vals.getD 2 default) >>= fun im =>
  g2Mul sel (vals.getD 3 default) im >>= fun inner =>
  g2Mul ee inner z >>= fun t1 =>
  g2Mul cs (vals.getD 0 default) t1 >>= fun rhs =>
  g2Add sh.2 rhs >>= fun e =>
  g2Assert e gate >>= fun _ =>
  g2EqTab z [one] (kchal.drop hk) >>= fun om =>
  pure ⟨kchal, rho', sh.2, vals, om, sel⟩

/-- The PoW lanes of the link. -/
def ksLinkPow (hk qa : Nat) : List Nat :=
  (List.range (hk + 5)).map (fun i => qa + 10 * i + 2) ++ sc2Pow hk (ksLinkQ1 hk qa)

end Lvm.Q2

end ScopeLvmE2QL
end BroadPackedBundle0138Part1
