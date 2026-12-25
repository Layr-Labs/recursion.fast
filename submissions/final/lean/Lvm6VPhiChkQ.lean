import Lvm6VPhiRows
import Lvm6VPhiCons
import LvmWiringXF
import LvmE2VPhiTEq
import LvmWiringX

section
-- Lvm6VPhiChk
-- New for lvm6 (ST-4, STARTUP2 route (b)): `cancelChk`, a cancellation check of entry lists, and its soundness.

/-!
# The cancellation check

`cancelChk ka ix pe` decides that the entries `pe` (coefficient, index) sum like the keyed array `ka`, at every weight:
* `D := ka`'s coefficients. Each entry `(c, k)` of `pe` is looked up through the **untrusted** slot index `ix`; a
  candidate position counts only if its key is `k` (`findK`). Found: `D[i] := D[i] - c`. Not found: the entry goes to a
  side list (the exporter's exception pairs, which cancel among themselves).
* `zpass`: each non-zero `D[i]` moves to a position of the same key (`findK`); then `D` must be all zero. The side
  list is made a keyed array and treated the same way.
* One invariant, `T ka D f = Σ_i D[i]·f(key i)`: a found entry lowers it by `c·f(k)`, a move keeps it.
  **`cancelChk_sound`**: on `true`, `Σ_{pe} c·f(k) = Σ_{ka} c·f(k)` for every `f`. A wrong index can only make the check false.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Specification -/

/-- The weighted sum of a list of (coefficient, index) entries. -/
def sumL (l : List (FE2 × ℕ)) (f : ℕ → FE2) : FE2 := (l.map fun p => p.1 * f p.2).sum

/-- An index's slot (`idxOf`'s slot bits). -/
@[inline] def slotOf (k : ℕ) : ℕ := k / 4 % 2 ^ 20

/-- **An untrusted slot index**: offsets by slot and positions grouped by slot. -/
structure SlotIx where
  off : Array ℕ
  pos : Array ℕ

/-- The candidate positions of index `k`. -/
def SlotIx.cands (ix : SlotIx) (k : ℕ) : List ℕ :=
  let s := slotOf k
  (List.range' (ix.off.getD s 0) (ix.off.getD (s + 1) 0 - ix.off.getD s 0)).map fun p => ix.pos.getD p 0

/-- A position of key `k` in `ka` among the candidates (checked). -/
def findK (ka : Array (FE2 × ℕ)) (ix : SlotIx) (k : ℕ) : Option ℕ :=
  (ix.cands k).find? fun i => decide (i < ka.size) && (ka.getD i (0, 0)).2 == k

/-- One entry of `pe`: cancelled at its position, or onto the side list. -/
def cancelStep (ka : Array (FE2 × ℕ)) (ix : SlotIx) (st : Array FE2 × List (FE2 × ℕ)) (p : FE2 × ℕ) :
    Array FE2 × List (FE2 × ℕ) :=
  match findK ka ix p.2 with
  | some i => (st.1.modify i (· - p.1), st.2)
  | none => (st.1, p :: st.2)

/-- Position `i`'s coefficient moved to a position of the same key. -/
def zstep (ka : Array (FE2 × ℕ)) (ix : SlotIx) (D : Array FE2) (i : ℕ) : Array FE2 :=
  let d := D.getD i 0
  if d == 0 then D else
    match findK ka ix (ka.getD i (0, 0)).2 with
    | some j => if j == i then D else (D.modify j (· + d)).modify i (fun _ => 0)
    | none => D

/-- Every non-zero coefficient moved to a position of the same key. -/
def zpass (ka : Array (FE2 × ℕ)) (ix : SlotIx) (D : Array FE2) : Array FE2 :=
  (List.range ka.size).foldl (zstep ka ix) D

/-- The slot index of a keyed array (counting pass; untrusted). -/
def mkIx (ka : Array (FE2 × ℕ)) : SlotIx := Id.run do
  let n := 2 ^ 20
  let mut cnt : Array ℕ := Array.replicate (n + 1) 0
  for p in ka do
    cnt := cnt.modify (slotOf p.2 + 1) (· + 1)
  for s in [0:n] do
    cnt := cnt.set! (s + 1) (cnt[s + 1]! + cnt[s]!)
  let mut fill := cnt
  let mut pos : Array ℕ := Array.replicate ka.size 0
  for i in [0:ka.size] do
    let s := slotOf (ka[i]!).2
    pos := pos.set! (fill[s]!) i
    fill := fill.modify s (· + 1)
  return ⟨cnt, pos⟩

/-- **The cancellation check** of `pe` against `ka` with the index `ix`. -/
def cancelChk (ka : Array (FE2 × ℕ)) (ix : SlotIx) (pe : List (FE2 × ℕ)) : Bool :=
  let st := pe.foldl (cancelStep ka ix) (ka.map (·.1), [])
  let sa := st.2.toArray
  (zpass ka ix st.1).all (· == 0) && (zpass sa (mkIx sa) (sa.map (·.1))).all (· == 0)

/-! ## The invariant -/

/-- `Σ_i D[i]·f(key i)`. -/
def tsum (ka : Array (FE2 × ℕ)) (D : Array FE2) (f : ℕ → FE2) : FE2 :=
  ((List.range ka.size).map fun i => D.getD i 0 * f (ka.getD i (0, 0)).2).sum

theorem findK_some {ka : Array (FE2 × ℕ)} {ix : SlotIx} {k i : ℕ} (h : findK ka ix k = some i) :
    i < ka.size ∧ (ka.getD i (0, 0)).2 = k := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem getD_modify' (D : Array FE2) (i j : ℕ) (g : FE2 → FE2) (hi : i < D.size) :
    (D.modify i g).getD j 0 = if j = i then g (D.getD i 0) else D.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

theorem sum_range_update (a : ℕ → FE2) (b : FE2) (i : ℕ) : ∀ n, i < n →
    ((List.range n).map fun j => if j = i then b else a j).sum = ((List.range n).map a).sum + (b - a i)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    by_cases hi : i < n
    · rw [sum_range_update a b i n hi]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_neg (show n ≠ i by omega)]
      ring
    · have hin : i = n := by omega
      subst hin
      have e : ((List.range i).map fun j => if j = i then b else a j) = (List.range i).map a :=
        List.map_congr_left fun j hj => if_neg (by have := List.mem_range.1 hj; omega)
      rw [e]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ↓reduceIte]
      ring

theorem tsum_modify (ka : Array (FE2 × ℕ)) (D : Array FE2) (f : ℕ → FE2) (i : ℕ) (g : FE2 → FE2)
    (hD : D.size = ka.size) (hi : i < ka.size) :
    tsum ka (D.modify i g) f = tsum ka D f + (g (D.getD i 0) - D.getD i 0) * f (ka.getD i (0, 0)).2 := by
  unfold tsum
  have e : ((List.range ka.size).map fun j => (D.modify i g).getD j 0 * f (ka.getD j (0, 0)).2) =
      (List.range ka.size).map fun j => if j = i then g (D.getD i 0) * f (ka.getD i (0, 0)).2
        else D.getD j 0 * f (ka.getD j (0, 0)).2 := by
    refine List.map_congr_left fun j _ => ?_
    rw [getD_modify' D i j g (by omega)]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [e, sum_range_update _ _ i _ hi]
  ring

theorem tsum_init (ka : Array (FE2 × ℕ)) (f : ℕ → FE2) : tsum ka (ka.map (·.1)) f = sumL ka.toList f := by
  unfold tsum sumL
  have h := sum_getD ka.toList fun p => p.1 * f p.2
  simp only [Array.length_toList] at h
  rw [← h]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < ka.size := List.mem_range.1 hj
  have e1 : (ka.map (·.1)).getD j 0 = ka[j].1 := by simp [Array.getD, hj']
  have e2 : ka.getD j (0, 0) = ka[j] := by simp [Array.getD, hj']
  have e3 : ka.toList.getD j default = ka[j] := by simp [List.getD_eq_getElem?_getD, hj']
  rw [e1, e2, e3]

theorem tsum_zero (ka : Array (FE2 × ℕ)) (D : Array FE2) (f : ℕ → FE2) (hD : D.size = ka.size)
    (h : D.all (· == 0) = true) : tsum ka D f = 0 := by
  unfold tsum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj' : j < D.size := by rw [hD]; exact List.mem_range.1 hj
  have hz := (Array.all_eq_true.1 h) j hj'
  simp only [beq_iff_eq] at hz
  simp [Array.getD, hj', hz]

/-! ## The passes -/

theorem cancel_inv (ka : Array (FE2 × ℕ)) (ix : SlotIx) (f : ℕ → FE2) : ∀ (ps : List (FE2 × ℕ))
    (st : Array FE2 × List (FE2 × ℕ)), st.1.size = ka.size →
    (ps.foldl (cancelStep ka ix) st).1.size = ka.size ∧
      tsum ka (ps.foldl (cancelStep ka ix) st).1 f - sumL (ps.foldl (cancelStep ka ix) st).2 f + sumL ps f =
        tsum ka st.1 f - sumL st.2 f
  | [], st, h => by simp [sumL, h]
  | p :: ps, st, h => by
    rw [List.foldl_cons]
    have hs : (cancelStep ka ix st p).1.size = ka.size := by
      unfold cancelStep; split <;> simp [h]
    obtain ⟨h1, h2⟩ := cancel_inv ka ix f ps _ hs
    refine ⟨h1, ?_⟩
    have hp : sumL (p :: ps) f = p.1 * f p.2 + sumL ps f := by simp [sumL]
    rw [hp]
    have e : tsum ka (cancelStep ka ix st p).1 f - sumL (cancelStep ka ix st p).2 f =
        tsum ka st.1 f - sumL st.2 f - p.1 * f p.2 := by
      unfold cancelStep
      split
      · rename_i i hk
        obtain ⟨hi, hkey⟩ := findK_some hk
        simp only
        rw [tsum_modify ka st.1 f i _ h hi, hkey]
        ring
      · simp only [sumL, List.map_cons, List.sum_cons]
        ring
    calc _ = (tsum ka (List.foldl (cancelStep ka ix) (cancelStep ka ix st p) ps).1 f -
          sumL (List.foldl (cancelStep ka ix) (cancelStep ka ix st p) ps).2 f + sumL ps f) + p.1 * f p.2 := by ring
      _ = _ := by rw [h2, e]; ring

theorem zstep_inv (ka : Array (FE2 × ℕ)) (ix : SlotIx) (f : ℕ → FE2) (D : Array FE2) (i : ℕ)
    (h : D.size = ka.size) : (zstep ka ix D i).size = ka.size ∧ tsum ka (zstep ka ix D i) f = tsum ka D f := by
  unfold zstep
  simp only
  split
  · exact ⟨h, rfl⟩
  · rename_i hd
    split
    · rename_i j hk
      split
      · exact ⟨h, rfl⟩
      · rename_i hji
        have hne : j ≠ i := by simpa using hji
        obtain ⟨hj, hkey⟩ := findK_some hk
        have hi : i < ka.size := by
          by_contra hi
          apply hd
          simp [Array.getD, show ¬ i < D.size by omega]
        have hs1 : (D.modify j (· + D.getD i 0)).size = ka.size := by simp [h]
        refine ⟨by simp [h], ?_⟩
        rw [tsum_modify ka _ f i _ hs1 hi, tsum_modify ka D f j _ h hj, getD_modify' D j i _ (by omega),
          if_neg (Ne.symm hne), hkey]
        ring
    · exact ⟨h, rfl⟩

theorem zpass_inv (ka : Array (FE2 × ℕ)) (ix : SlotIx) (f : ℕ → FE2) : ∀ (l : List ℕ) (D : Array FE2),
    D.size = ka.size → (l.foldl (zstep ka ix) D).size = ka.size ∧ tsum ka (l.foldl (zstep ka ix) D) f = tsum ka D f
  | [], D, h => ⟨h, rfl⟩
  | i :: l, D, h => by
    rw [List.foldl_cons]
    obtain ⟨hs, ht⟩ := zstep_inv ka ix f D i h
    obtain ⟨h1, h2⟩ := zpass_inv ka ix f l _ hs
    exact ⟨h1, h2.trans ht⟩

theorem zpass_tsum (ka : Array (FE2 × ℕ)) (ix : SlotIx) (f : ℕ → FE2) (D : Array FE2) (h : D.size = ka.size) :
    (zpass ka ix D).size = ka.size ∧ tsum ka (zpass ka ix D) f = tsum ka D f :=
  zpass_inv ka ix f (List.range ka.size) D h

/-! ## Soundness -/

/-- **The cancellation check is sound**: on `true`, `pe` and `ka` have equal sums at every weight (any index `ix`). -/
theorem cancelChk_sound {ka : Array (FE2 × ℕ)} {ix : SlotIx} {pe : List (FE2 × ℕ)} (h : cancelChk ka ix pe = true)
    (f : ℕ → FE2) : sumL pe f = sumL ka.toList f := by
  simp only [cancelChk, Bool.and_eq_true] at h
  obtain ⟨hq, hs⟩ := h
  set st := pe.foldl (cancelStep ka ix) (ka.map (·.1), []) with hst
  obtain ⟨h1, h2⟩ := cancel_inv ka ix f pe (ka.map (·.1), []) (by simp)
  rw [← hst] at h1 h2
  obtain ⟨hz1, hz2⟩ := zpass_tsum ka ix f st.1 h1
  have hT : tsum ka st.1 f = 0 := hz2.symm.trans (tsum_zero ka _ f hz1 hq)
  set sa := st.2.toArray with hsa
  obtain ⟨hs1, hs2⟩ := zpass_tsum sa (mkIx sa) f (sa.map (·.1)) (by simp)
  have hS : sumL st.2 f = 0 := by
    have e := tsum_init sa f
    rw [hsa, List.toList_toArray] at e
    rw [← e, ← hs2]
    exact tsum_zero _ _ f hs1 hs
  rw [hT, hS, tsum_init] at h2
  simp only [sumL, List.map_nil, List.sum_nil, sub_zero, zero_sub] at h2
  have : sumL pe f = sumL ka.toList f := by
    unfold sumL; linear_combination h2
  exact this

end Lvm6.V

end

section
-- Lvm6VPhiConsA
-- New for lvm6 (ST-4): the constructed class table on arrays, twin of `ptOfRowsG` (generic in the rows).

/-!
# The constructed table on arrays

* `pushL`, **`foldl_app`**: a fold that appends `F x` per element builds `l.flatMap F` (the one twin lemma).
* `restA`: the rest's singles pushed in one pass (gaps' rows, then each accepted hint's differences);
  **`restA_eq`**: it is `restQ`'s list, in bounds. `ptOfRowsA`, **`ptOfRowsA_eq`**: `= ptOfRowsG`.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## The array twin -/

/-- Push `f` of every element of `l`. -/
@[inline] def pushL {α β : Type} (f : α → β) (a : Array β) (l : List α) : Array β := l.foldl (fun a x => a.push (f x)) a

theorem pushL_toList {α β : Type} (f : α → β) : ∀ (l : List α) (a : Array β), (pushL f a l).toList = a.toList ++ l.map f
  | [], a => by simp [pushL]
  | x :: l, a => by
    have ih := pushL_toList f l (a.push (f x))
    simp only [pushL, List.foldl_cons] at ih ⊢
    rw [ih, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]

/-- **A fold appending `F x` per element builds `l.flatMap F`.** -/
theorem foldl_app {α β : Type} (G : Array β → α → Array β) (F : α → List β)
    (hG : ∀ a x, (G a x).toList = a.toList ++ F x) :
    ∀ (l : List α) (a : Array β), (l.foldl G a).toList = a.toList ++ l.flatMap F
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_app G F hG l, hG, List.flatMap_cons, List.append_assoc]

/-- An entry as pushed (the identity: the row kind takes the entries). -/
def toSgl (q : Q4) : Q4 := q

/-- The rest's singles in one pass: the gaps' rows, then each accepted hint's differences. -/
def restA (ρ : ℕ → List EntT) (N : ℕ) (A : List (HCls × CTpl × Array (List (ℕ × Q4)))) : Array Q4 :=
  let a0 := (gaps 0 (A.map (·.1)) N).foldl (fun a p =>
    (List.range' p.1 p.2).foldl (fun a g => pushL (fun e => toSgl (nrmB (toQ e))) a (ρ g)) a) #[]
  A.foldl (fun a c => (List.range c.1.n).foldl (fun a j => (List.range c.1.len).foldl (fun a t =>
    pushL (fun q => toSgl (nrmB q)) a (diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t []))) a) a) a0

theorem restA_eq (ρ : ℕ → List EntT) (N : ℕ) (A : List (HCls × CTpl × Array (List (ℕ × Q4)))) :
    (restA ρ N A).toList = ((restQ ρ N A).map nrmB).map toSgl := by
  have hrow : ∀ (a : Array Q4) (g : ℕ), (pushL (fun e => toSgl (nrmB (toQ e))) a (ρ g)).toList =
      a.toList ++ (((ρ g).map toQ).map nrmB).map toSgl := by
    intro a g; rw [pushL_toList]; simp [List.map_map, Function.comp_def]
  have hgap : ∀ (a : Array Q4) (p : ℕ × ℕ), ((List.range' p.1 p.2).foldl
      (fun a g => pushL (fun e => toSgl (nrmB (toQ e))) a (ρ g)) a).toList =
      a.toList ++ (((List.range' p.1 p.2).flatMap fun g => (ρ g).map toQ).map nrmB).map toSgl := by
    intro a p
    rw [foldl_app _ (fun g => (((ρ g).map toQ).map nrmB).map toSgl) hrow]
    simp [List.map_flatMap]
  have hd : ∀ (c : HCls × CTpl × Array (List (ℕ × Q4))) (j : ℕ) (a : Array Q4), ((List.range c.1.len).foldl
      (fun a t => pushL (fun q => toSgl (nrmB q)) a (diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t []))) a).toList =
      a.toList ++ (((List.range c.1.len).flatMap fun t => diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t [])).map
        nrmB).map toSgl := by
    intro c j a
    rw [foldl_app _ (fun t => ((diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t [])).map nrmB).map toSgl)
      (fun a t => by rw [pushL_toList]; simp [List.map_map, Function.comp_def])]
    simp [List.map_flatMap]
  have hc : ∀ (a : Array Q4) (c : HCls × CTpl × Array (List (ℕ × Q4))), ((List.range c.1.n).foldl (fun a j =>
      (List.range c.1.len).foldl (fun a t => pushL (fun q => toSgl (nrmB q)) a
        (diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t []))) a) a).toList =
      a.toList ++ ((clsDiff ρ c).map nrmB).map toSgl := by
    intro a c
    rw [foldl_app _ _ (fun a j => hd c j a)]
    simp [clsDiff, List.map_flatMap]
  unfold restA
  simp only
  rw [foldl_app _ (fun c => ((clsDiff ρ c).map nrmB).map toSgl) hc,
    foldl_app _ (fun p => (((List.range' p.1 p.2).flatMap fun g => (ρ g).map toQ).map nrmB).map toSgl) hgap]
  simp [restQ, List.map_flatMap]

/-- **The constructed table on arrays.** -/
def ptOfRowsA (ρ : ℕ → List EntT) (N : ℕ) (H : Array HCls) : PT :=
  let A := accH ρ N 0 H.toList
  ⟨(A.map (·.2.1)).toArray, sglCov [], #[], #[], #[], #[], rkOf (restA ρ N A).toList⟩

theorem ptOfRowsA_eq (ρ : ℕ → List EntT) (N : ℕ) (H : Array HCls) : ptOfRowsA ρ N H = ptOfRowsG ρ N H := by
  have h : (restA ρ N (accH ρ N 0 H.toList)).toList = (restQ ρ N (accH ρ N 0 H.toList)).map nrmB := by
    rw [restA_eq]; simp [toSgl]
  simp only [ptOfRowsA, ptOfRowsG, h]

end Lvm6.V

end

section
-- Lvm6VPhiRowsQ
section
-- LvmE2VPhiTEqC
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

theorem w_sum_getD {α : Type} [Inhabited α] (l : List α) (h : α → M) :
    ((List.range l.length).map fun i ↦ h (l.getD i default)).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih]
    rfl

theorem w_sum_keys (Q : Program) (lay : Lay) (s : Bool) (ts : List CTerm) (F : TSrc → ℕ → M)
    (hkeys : ts.map (fun t ↦ (t.src, t.idx)) = termKeysX Q lay s) :
    (ts.map fun t ↦ F t.src t.idx).sum =
      ((rowsOf Q lay).map fun src ↦ ((List.range (srcEntsX Q lay s src 0).length).map (F src)).sum).sum := by
  have : (ts.map fun t ↦ F t.src t.idx) = (ts.map fun t ↦ (t.src, t.idx)).map fun p ↦ F p.1 p.2 := by
    rw [List.map_map]; rfl
  rw [this, hkeys, termKeysX, tw_sum_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem w_row_swap (Q : Program) (lay : Lay) (s : Bool) (G : Ent → M) (src : TSrc) :
    ((List.range (srcEntsX Q lay s src 0).length).map fun i ↦ ((List.range (2 ^ srcL Q lay src)).map fun jf ↦
      G ((srcEntsX Q lay s src jf).getD i default)).sum).sum =
    ((List.range (2 ^ srcL Q lay src)).map fun jf ↦ ((srcEntsX Q lay s src jf).map G).sum).sum := by
  rw [w_sum_comm (srcEntsX Q lay s src 0).length (2 ^ srcL Q lay src) fun i jf ↦
      G ((srcEntsX Q lay s src jf).getD i default)]
  apply congrArg
  apply List.map_congr_left
  intro jf _
  rw [← lhx_len Q lay s src jf]
  exact w_sum_getD (srcEntsX Q lay s src jf) G

/-- **The terms of a checked coordinate are its rows' entries**, for any summand of the entries. -/
theorem w_terms_rows (Q : Program) (lay : Lay) (s : Bool)
    (hc : PhiCache.okBX Q lay s ⟨(deriveTermsX Q lay s).toList, K.compileT (deriveTermsX Q lay s)⟩ = true)
    (G : Ent → M) :
    ((deriveTermsX Q lay s).toList.map fun t ↦ ((List.range (2 ^ t.l)).map fun jf ↦ G (t.at jf)).sum).sum =
      ((rowsOf Q lay).map fun src ↦ ((List.range (2 ^ srcL Q lay src)).map fun jf ↦
        ((srcEntsX Q lay s src jf).map G).sum).sum).sum := by
  set ts := deriveTermsX Q lay s
  unfold PhiCache.okBX at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.toArray_toList] at hc
  obtain ⟨⟨hkeys, hall⟩, hchk⟩ := hc
  have hl : ∀ t ∈ ts.toList, t.l = srcL Q lay t.src := fun t ht ↦ (hall t ht).1
  have hg := phi_checkTermsG (srcEntsX Q lay s) ts
    (fun k k' hk hk' hs ↦ by rw [hl _ (phi_getD_mem _ k hk), hl _ (phi_getD_mem _ k' hk'), hs]) hchk
  rw [List.map_congr_left fun t ht ↦ show ((List.range (2 ^ t.l)).map fun jf ↦ G (t.at jf)).sum =
      ((List.range (2 ^ srcL Q lay t.src)).map fun jf ↦ G ((srcEntsX Q lay s t.src jf).getD t.idx default)).sum by
    rw [← hl t ht]
    refine congrArg List.sum (List.map_congr_left fun jf hjf ↦ ?_)
    obtain ⟨k, hk, rfl⟩ := phi_mem_getD _ t ht
    rw [← hg k hk jf (List.mem_range.1 hjf), Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getD_eq_getElem?_getD]]
  rw [w_sum_keys Q lay s _ (fun src i ↦ ((List.range (2 ^ srcL Q lay src)).map fun jf ↦
      G ((srcEntsX Q lay s src jf).getD i default)).sum) hkeys]
  simp only [w_row_swap]

theorem w_foldr_eq_sum {α : Type} (f : α → M) (l : List α) :
    l.foldr (fun x acc ↦ f x + acc) 0 = (l.map f).sum := tw_foldr_sum l f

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

/-- A row's raw entries, coordinate `s` (entries below matrix `8`). -/
theorem w_raw_split (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : Bool) (G : Ent → M) (src : TSrc) (jf : ℕ) :
    ((rawX Q lay src jf).map fun e ↦ if (e.o / 4 == 1) == s then G { e with o := e.o % 4 } else 0).sum =
      ((srcEntsX Q lay s src jf).map G).sum := by
  cases src with
  | row b t =>
    simp only [rawX, srcEntsX, List.map_map]
    rw [← tw_sum_filter_map]
    rfl
  | aux k r =>
    have ho := auxRowEnts_o' hlay k r jf
    simp only [rawX, srcEntsX]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
      have h4 := ho e he
      rw [if_pos (by simp [show e.o / 4 = 0 by omega]), Nat.mod_eq_of_lt h4]
    | true =>
      simp only [↓reduceIte, List.map_nil, List.sum_nil]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have h4 := ho e he
      rw [if_neg (by simp [show e.o / 4 = 0 by omega])]

/-- **Coordinate `s`'s rows are `S1`'s entries of coordinate `s`** (matrix `o mod 4`). -/
theorem w_rows_ents (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : Bool) (G : Ent → M) :
    ((rowsOf Q lay).map fun src ↦ ((List.range (2 ^ srcL Q lay src)).map fun jf ↦
        ((srcEntsX Q lay s src jf).map G).sum).sum).sum =
      ((entsX Q lay).map fun e ↦ if (e.o / 4 == 1) == s then G { e with o := e.o % 4 } else 0).sum := by
  rw [w_ents_rows]
  simp only [w_raw_split Q lay hlay s G]

end Rows

/-- A `K`-linear coefficient map `c ↦ Σ_j σ_j·c_j` (both `lamS` and `lamE` are). -/
def coefMap (σ0 σ1 σ2 : FE2) (c : FE) : FE2 := σ0 * FE2.ofK c.c₀ + σ1 * FE2.ofK c.c₁ + σ2 * FE2.ofK c.c₂

/-! ## The slow path -/

theorem w_foldl_add {α : Type} (l : List α) (f : α → FE2) (a : FE2) :
    l.foldl (fun acc x ↦ a2 acc (f x)) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons, a2_fun]; ring

theorem lamS_eq (s0 s1 s2 : FE2) (c : FE) : lamS s0 s1 s2 c = coefMap s0 s1 s2 c := by
  simp only [lamS, coefMap, a2_fun, mK_eq]

/-- **The slow path** is the terms' sums under `lamS`. -/
theorem termsSum2_eq (s0 s1 s2 : FE2) (ts : List CTerm) (p' : List FE2) :
    termsSum2 s0 s1 s2 ts p' = (ts.map fun t ↦ ((List.range (2 ^ t.l)).map fun jf ↦
      coefMap s0 s1 s2 (t.at jf).c * eqWT p' (t.at jf).idx).sum).sum := by
  unfold termsSum2
  suffices h : ∀ a : FE2, ts.foldl (fun acc t ↦ (List.range (2 ^ t.l)).foldl (fun acc jf ↦
      a2 acc (m2 (lamS s0 s1 s2 (t.at jf).c) (eqWT p' (t.at jf).idx))) acc) a = a + (ts.map fun t ↦
        ((List.range (2 ^ t.l)).map fun jf ↦ coefMap s0 s1 s2 (t.at jf).c * eqWT p' (t.at jf).idx).sum).sum by
    rw [h 0, zero_add]
  intro a
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, w_foldl_add]
    simp only [m2_fun, lamS_eq]
    ring

/-! ## The fast path -/

theorem eqWG_eqWT (l : List FE2) (x : ℕ) : eqWG l x = eqWT l x := by
  induction l generalizing x with
  | nil => rfl
  | cons r rs ih => simp only [eqWG, eqWT, ih, kt_sub2]

theorem nat_eqWG {R S : Type} [CommRing R] [CharP R 2] [CommRing S] [CharP S 2] (f : R →+* S) (l : List R)
    (x : ℕ) : eqWG (l.map f) x = f (eqWG l x) := by
  induction l generalizing x with
  | nil => simp [eqWG]
  | cons r rs ih => simp only [List.map_cons, eqWG, ih, map_mul, apply_ite f, map_sub, map_one]

theorem lamE_coef (L : Lam) (c : FE) : lamE L c = coefMap 1 L.r1 L.r2 c := by
  simp only [lamE, coefMap]
  ring

/-- **The fast path on a checked, linear coordinate** is the terms' sums under `λ/sel₀`. -/
theorem evalC2_cache (L : Lam) (Q : Program) (lay : Lay) (s : Bool)
    (hcs : PhiCache.okBX Q lay s ⟨(deriveTermsX Q lay s).toList, K.compileT (deriveTermsX Q lay s)⟩ = true)
    (hl : linOk (K.compileT (deriveTermsX Q lay s)) = true) (p' : List FE2) (hp' : p'.length = 2 + xVars + yVars) :
    evalC2 L (K.compileT (deriveTermsX Q lay s)) p' = some ((deriveTermsX Q lay s).toList.map fun t ↦
      ((List.range (2 ^ t.l)).map fun jf ↦ coefMap 1 L.r1 L.r2 (t.at jf).c * eqWT p' (t.at jf).idx).sum).sum := by
  have hwf : ∀ t ∈ deriveTermsX Q lay s, K.TermWF t := by
    unfold PhiCache.okBX at hcs
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcs
    exact fun t ht ↦ phi_termWF t (hcs.1.2 t (Array.mem_toList_iff.2 ht)).2
  rw [evalC2_sim L _ hl p', compileT_eqG _ hwf (ptA p') (by simp [ptA, hp'])]
  congr 1
  rw [show lam L = lamAdd L from rfl, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  rw [Function.comp_apply, termSumG, tw_foldr_sum, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun jf _ ↦ ?_)
  simp only [Function.comp_apply, termAtG, ptA, nat_eqWG emb, show lamAdd L = (lam L : FEA → FE2) from rfl]
  rw [lam_ofE_mul_emb, eqWG_eqWT, lamE_coef, mul_comm]
  rfl

/-! ## The two paths -/

/-- **A coordinate's entry sum under a coefficient map is the pieces' combination.** -/
theorem w_piece (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : Bool) (σ0 σ1 σ2 : FE2) (p' : List FE2) :
    ((entsX Q lay).map fun e ↦ if (e.o / 4 == 1) == s then
        coefMap σ0 σ1 σ2 e.c * eqWT p' ({ e with o := e.o % 4 } : Ent).idx else 0).sum =
      σ0 * PhiPieceFT Q lay (if s then 1 else 0) 0 p' + σ1 * PhiPieceFT Q lay (if s then 1 else 0) 1 p' +
        σ2 * PhiPieceFT Q lay (if s then 1 else 0) 2 p' := by
  have hp : ∀ e ∈ entsX Q lay, ((e.o / 4 == 1) == s) = (e.o / 4 == if s then 1 else 0) := by
    intro e he
    have := tw_entsX_o Q lay hlay e he
    have h8 : e.o / 4 = 0 ∨ e.o / 4 = 1 := by omega
    rcases h8 with h | h <;> cases s <;> simp [h]
  unfold PhiPieceFT
  simp only [tw_foldr_filter, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
  rw [hp e he]
  split_ifs <;> first | (simp only [coefMap, feCoord, Ent.idx]; ring) | simp

/-- **STMT 6** (S2GT-W): the fast `Φ_Q` at `E2` on a checked, linear cache is `Φ_Q`. -/
theorem PhiQGC_eqW (Q : Lvm.Loop.Program) (lay : Lay) (hlay : lay.Ok Q)
    (hc : (Lvm.Typed.cacheWX Q lay).okB Q lay = true) (hlin : linOkX (Lvm.Typed.cacheWX Q lay) = true)
    (pt : List FE2) (hpt : pt.length = phiVarsT) :
    PhiQGCK (Lvm.Typed.cacheWX Q lay) pt = PhiQFT Q lay pt := by
  -- the pieces' form (`PhiQCT_eq`)
  rw [← PhiQCT_eq Q lay hlay (fun s j p ↦ PhiPieceFT Q lay s j p) (fun _ _ _ _ _ _ ↦ rfl) pt hpt]
  obtain ⟨p0, p1, p2, p3, rest, rfl⟩ : ∃ p0 p1 p2 p3 rest, pt = p0 :: p1 :: p2 :: p3 :: rest := by
    match pt, hpt with
    | p0 :: p1 :: p2 :: p3 :: rest, _ => exact ⟨p0, p1, p2, p3, rest, rfl⟩
  have hrest : (p0 :: p1 :: rest).length = 2 + xVars + yVars := by
    simp only [List.length_cons, phiVarsT, selBitsT] at hpt ⊢; omega
  have hc0 := (Bool.and_eq_true _ _).mp hc
  have hl0 := (Bool.and_eq_true _ _).mp hlin
  -- each coordinate under a coefficient map
  have hcoord : ∀ (s : Bool) (σ0 σ1 σ2 : FE2),
      ((deriveTermsX Q lay s).toList.map fun t ↦ ((List.range (2 ^ t.l)).map fun jf ↦
        coefMap σ0 σ1 σ2 (t.at jf).c * eqWT (p0 :: p1 :: rest) (t.at jf).idx).sum).sum =
      σ0 * PhiPieceFT Q lay (if s then 1 else 0) 0 (p0 :: p1 :: rest) +
        σ1 * PhiPieceFT Q lay (if s then 1 else 0) 1 (p0 :: p1 :: rest) +
        σ2 * PhiPieceFT Q lay (if s then 1 else 0) 2 (p0 :: p1 :: rest) := by
    intro s σ0 σ1 σ2
    have hcs : PhiCache.okBX Q lay s ⟨(deriveTermsX Q lay s).toList, K.compileT (deriveTermsX Q lay s)⟩ = true := by
      cases s
      · exact hc0.1
      · exact hc0.2
    exact (w_terms_rows Q lay s hcs (fun e ↦ coefMap σ0 σ1 σ2 e.c * eqWT (p0 :: p1 :: rest) e.idx)).trans
      ((w_rows_ents Q lay hlay s _).trans (w_piece Q lay hlay s σ0 σ1 σ2 _))
  -- the target, `Σ_s X^s Σ_j sel_j·piece(s, j)`
  have hX : ∀ v : FE2, mX v = ⟨0, 1⟩ * v := mX_eq
  set P := fun (s j : ℕ) ↦ PhiPieceFT Q lay s j (p0 :: p1 :: rest) with hP
  have htarget : PhiQCT (fun s j p ↦ PhiPieceFT Q lay s j p) (p0 :: p1 :: p2 :: p3 :: rest) =
      (selJT 0 p2 p3 * P 0 0 + selJT 1 p2 p3 * P 0 1 + selJT 2 p2 p3 * P 0 2) +
        ⟨0, 1⟩ * (selJT 0 p2 p3 * P 1 0 + selJT 1 p2 p3 * P 1 1 + selJT 2 p2 p3 * P 1 2) := by
    simp only [PhiQCT, List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, hP]
    rw [show List.range 2 = [0, 1] from rfl, show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, xPowT]
    simp only [Nat.one_ne_zero, ↓reduceIte, one_mul]
    ring
  rw [htarget]
  have hsel : m2 (a2 1 p2) (a2 1 p3) = selJT 0 p2 p3 ∧ m2 p2 (a2 1 p3) = selJT 1 p2 p3 ∧
      m2 (a2 1 p2) p3 = selJT 2 p2 p3 := ⟨by simp [m2_fun, a2_fun, selJT], by simp [m2_fun, a2_fun, selJT],
        by simp [m2_fun, a2_fun, selJT]⟩
  -- the slow path
  have hslow : a2 (termsSum2 (selJT 0 p2 p3) (selJT 1 p2 p3) (selJT 2 p2 p3) (deriveTermsX Q lay false).toList
      (p0 :: p1 :: rest)) (mX (termsSum2 (selJT 0 p2 p3) (selJT 1 p2 p3) (selJT 2 p2 p3)
        (deriveTermsX Q lay true).toList (p0 :: p1 :: rest))) =
      (selJT 0 p2 p3 * P 0 0 + selJT 1 p2 p3 * P 0 1 + selJT 2 p2 p3 * P 0 2) +
        ⟨0, 1⟩ * (selJT 0 p2 p3 * P 1 0 + selJT 1 p2 p3 * P 1 1 + selJT 2 p2 p3 * P 1 2) := by
    rw [termsSum2_eq, termsSum2_eq, hX, a2_fun, hcoord, hcoord]
    simp only [Bool.false_eq_true, ↓reduceIte, hP]
  have hC : Lvm.Typed.cacheWX Q lay = ⟨⟨(deriveTermsX Q lay false).toList, K.compileT (deriveTermsX Q lay false)⟩,
      ⟨(deriveTermsX Q lay true).toList, K.compileT (deriveTermsX Q lay true)⟩⟩ := rfl
  unfold PhiQGCK
  rw [hC]
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, hsel.1, hsel.2.1, hsel.2.2]
  split_ifs with h0
  · exact hslow
  · have hne : selJT 0 p2 p3 ≠ 0 := by simpa using h0
    rw [evalC2_cache _ Q lay false hc0.1 hl0.1 _ hrest, evalC2_cache _ Q lay true hc0.2 hl0.2 _ hrest]
    simp only [hcoord, Bool.false_eq_true, ↓reduceIte, hX, m2_fun, a2_fun, hP]
    field_simp

end Lvm.Typed.KT

end

-- New for lvm6 (ST-4): the class table of `(Q, lay)` from its rows and the hints, `ptOfRows_ok`.

/-!
# `ptOfRows` and `rowsChk` on `(Q, lay)` (ST-4)

* `rowIs Q lay`: the row instances, template rows (then auxiliary rows) in `rowsOf`'s order, each at every iteration;
  `rowE`: an instance's entries, `entsE`'s (split at `E2`, `o < 4`). **`sum_entsE_rows`**: `Φ_Q` is their sum.
* `rawXF` (`rawX` on the layout's caches `FLF`, **`rawXF_eq`** on a checked layout); `rowsRes` reads a row only
  when `rowsResG` asks for it.
* **`rowsChk Q lay H`**, **`ptOfRows Q lay H`**; **`ptOfRows_ok`**: `lay.Ok Q → rowsChk Q lay H = true →
  PhiOk (ptOfRows Q lay H).eval Q lay`. `ptCheck`, `phiOk_pt` stay the reference.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop


/-- The row instances: template rows (then auxiliary rows) in `rowsOf`'s order, each at every iteration. -/
def rowIs (Q : Program) (lay : Lay) : List (TSrc × ℕ) :=
  (rowsOf Q lay).flatMap fun s => (List.range (2 ^ srcL Q lay s)).map (s, ·)

/-- **A row instance's entries**: `entsE`'s (split at `E2`, matrices `< 4`). -/
def rowE (Q : Program) (lay : Lay) (r : TSrc × ℕ) : List EntT :=
  ((rawX Q lay r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)

/-- `rawX` on the layout's caches (`FLF`). -/
def rawXF (G : K.FLF) : TSrc → ℕ → List Ent
  | .row b t, jf => G.rowEntsX b t jf
  | .aux k r, j => G.srcEnts (.aux k r) j

theorem rawXF_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : TSrc) (jf : ℕ) :
    rawXF (K.FLF.ofLay Q lay) s jf = rawX Q lay s jf := by
  cases s with
  | row b t => simp only [rawXF, rawX]; rw [flf_rowEntsX, fl_rowEntsX Q lay hlay]
  | aux k r =>
    simp only [rawXF, rawX]
    rw [K.flf_srcEnts, rowEnts_eq Q lay hlay]
    rfl

/-- The row instances as an array, and one row's entries on the caches, computed when asked (`rowsResG` reads the
template rows, the rows under no hint and, in `clsRowsB`, the hinted rows). -/
def rowsRes (Q : Program) (lay : Lay) (H : Hints) : PT × Bool :=
  let G := K.FLF.ofLay Q lay
  let R := (rowIs Q lay).toArray
  rowsResG (fun g => (R[g]?.map fun r => ((rawXF G r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)).getD [])
    R.size H

/-- **The start-up check** (ST-4): sorted disjoint hints, every class instance's rows the template, the covers and
the rest's kinds equal to their inputs by `normB`. -/
def rowsChk (Q : Program) (lay : Lay) (H : Hints) : Bool := (rowsRes Q lay H).2

/-- **The class table of `(Q, lay)` from the hints.** -/
def ptOfRows (Q : Program) (lay : Lay) (H : Hints) : PT := (rowsRes Q lay H).1


theorem rows_getElem? {β : Type} (l : List β) (f : β → List EntT) (F : List EntT → FE2)
    (g : β → List EntT) (hfg : ∀ b, f b = g b) :
    ((List.range l.length).map fun i => F ((l.toArray[i]?.map f).getD [])).sum = (l.map fun b => F (g b)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih]
    simp [hfg, Function.comp_def]

/-- `Φ_Q`'s sum is the sum over the row instances. -/
theorem sum_entsE_rows (Q : Program) (lay : Lay) (pt : List FE2) :
    Lvm6.Ty.PhiQFE Q lay pt = ((rowIs Q lay).map fun r => ((rowE Q lay r).map (qval (phW pt) ∘ toQ)).sum).sum := by
  have hφ : ∀ e : EntT, e.c * eqWT pt (Lvm6.Ty.EntT.idxE e) = (qval (phW pt) ∘ toQ) e := by
    intro e; rw [eqWT_eq]; rfl
  rw [Lvm6.Ty.PhiQFE, foldr_add_eq, List.map_congr_left fun e _ => hφ e, Lvm6.Ty.entsE, entsT, List.filter_flatMap,
    sum_map_flatMap]
  rw [Lvm.Typed.KT.w_ents_rows Q lay (fun e => (((splitEnt e).filter fun e => decide (e.o < 4)).map
    (qval (phW pt) ∘ toQ)).sum)]
  rw [rowIs, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun jf _ => ?_)
  simp only [Function.comp_apply, rowE, List.filter_flatMap, sum_map_flatMap]

/-- **The class table from the rows computes `Φ_Q`** on a checked layout once `rowsChk` passed. -/
theorem ptOfRows_ok {Q : Program} {lay : Lay} {H : Hints} (hlay : lay.Ok Q) (h : rowsChk Q lay H = true) :
    PhiOk (ptOfRows Q lay H).eval Q lay := by
  intro pt
  rw [ptOfRows, rowsRes, rowsResG_eval h, sum_entsE_rows, sum_map_flatMap, List.size_toArray]
  exact rows_getElem? (rowIs Q lay) _ (fun l => (l.map (qval (phW pt) ∘ toQ)).sum) (rowE Q lay)
    (fun r => by simp only [rowE, rawXF_eq Q lay hlay])

end Lvm6.V

end

-- New for lvm6 (ST-4, STARTUP2 route (b)): `rowsK`, `phiChk`, `phiChk_ok` — the class table checked against `Q`'s rows.

/-!
# `phiChk`: an untrusted class table checked against the rows

* `rowsK Q lay`: `Q`'s entries as (coefficient, index), one push per entry over the row instances through the layout's
  caches (`FLF`); **`rowsK_toList`**: on a checked layout, `((rowIs Q lay).flatMap (rowE Q lay)).map keyE`.
* **`phiChk Q lay P`**: `P.okB`, `P`'s entries on `Φ_Q`'s cube, and `cancelChk` of `P`'s entries against `rowsK`.
* **`phiChk_ok`**: `lay.Ok Q → phiChk Q lay P = true → PhiOk P.eval Q lay`, for every `P` (`P` untrusted, e.g. embedded).
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- **`Q`'s entries as (coefficient, index)**, pushed row by row through the caches. -/
def rowsK (Q : Program) (lay : Lay) : Array (FE2 × ℕ) :=
  let G := K.FLF.ofLay Q lay
  (rowIs Q lay).foldl (fun a r => pushL keyE a (((rawXF G r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)))
    (Array.mkEmpty 1700000)

theorem rowsK_toList (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    (rowsK Q lay).toList = ((rowIs Q lay).flatMap (rowE Q lay)).map keyE := by
  unfold rowsK
  rw [foldl_app _ (fun r => (rowE Q lay r).map keyE) (fun a r => by rw [pushL_toList, rowE, rawXF_eq Q lay hlay])]
  simp [List.map_flatMap]

/-- **The start-up check of a class table** `P` against `(Q, lay)`. -/
def phiChk (Q : Program) (lay : Lay) (P : PT) : Bool :=
  let ka := rowsK Q lay
  let pe := P.ents
  P.okB && pe.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) && cancelChk ka (mkIx ka) (pe.map toIdx)

/-- **A checked class table computes `Φ_Q`.** -/
theorem phiChk_ok {Q : Program} {lay : Lay} {P : PT} (hlay : lay.Ok Q) (h : phiChk Q lay P = true) :
    PhiOk P.eval Q lay := by
  intro pt
  simp only [phiChk, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hb⟩, hc⟩ := h
  rw [eval_ents P hok hb pt]
  have hs := cancelChk_sound hc (eqAtF pt)
  unfold sumL at hs
  rw [hs, rowsK_toList Q lay hlay, sum_entsE_rows, List.map_map, sum_map_flatMap]
  rfl

end Lvm6.V
