import Lvm6VPhiCons
import PackedBundle0240
import PackedBundle0194

section BroadPackedBundle0245
section ScopeLvm6VPhiConsA
-- Array accumulation used by the direct row check.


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

end Lvm6.V

end ScopeLvm6VPhiConsA

section ScopeLvm6VPhiChkQ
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

end ScopeLvm6VPhiChkQ

section ScopeLvm6VPhiRowsF
-- New for lvm6 (ST-6, start-up speed): `rowsK`'s fast twin. The row instances over arrays (`rowIs` reads the blocks
-- and the auxiliary blocks with `List.getD`, once per row source) and the entries by LAY4's bisections
-- (`Lvm6FLB`: `rowEntsXB`, `auxEntsB`, equal to `FLF`'s searches when the chunk tables are sorted, checked once).



/-!
# `rowsK`, fast

* `rowIsF Q lay`: `rowIs` with the blocks and auxiliary blocks read from arrays; **`rowIsF_eq`**.
* `rawXB C G`: `rawXF G` by the bisections; **`rawXB_eq`**: equal when `(SC.of G.F).okB`. `rawXA A C G`: the same
  with the chunk and row reads from arrays (`Lvm6FLA`); **`rawXA_eq`**.
* **`rowsKF Q lay`**: `rowsK`'s fold on `rowIsF` and `rawXA` when the chunk tables are sorted (`SC.okBL`), else `rowsK`;
  **`rowsKF_eq : rowsKF Q lay = rowsK Q lay`** (no hypothesis).
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- **The row instances, over arrays** (`rowIs`'s order). -/
def rowIsF (Q : Program) (lay : Lay) : List (TSrc × ℕ) :=
  let ab := Q.blocks.toArray
  let ax := lay.aux.toArray
  ((List.range ab.size).flatMap fun b =>
      let B := ab.getD b default
      (List.range B.tpl.length).flatMap fun t => (List.range (2 ^ B.lsize)).map (TSrc.row b t, ·)) ++
    (List.range ax.size).flatMap fun k =>
      let A := ax.getD k default
      (List.range A.rows.length).flatMap fun r => (List.range (2 ^ A.l)).map (TSrc.aux k r, ·)

theorem rowIsF_eq (Q : Program) (lay : Lay) : rowIsF Q lay = rowIs Q lay := by
  unfold rowIsF rowIs rowsOf
  rw [List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
  simp only [List.size_toArray, List.flatMap_map, Array.getD_eq_getD_getElem?, List.getElem?_toArray, srcL,
    Program.blk, List.getD_eq_getElem?_getD]

/-- `rawXF` by the bisections. -/
def rawXB (C : K.SC) (G : K.FLF) : TSrc → ℕ → List Ent
  | .row b t, jf => K.rowEntsXB C G b t jf
  | .aux k r, j => K.auxEntsB C G k r j

theorem rawXB_eq (G : K.FLF) (h : (K.SC.of G.F).okB = true) (s : TSrc) (jf : ℕ) :
    rawXB (K.SC.of G.F) G s jf = rawXF G s jf := by
  cases s with
  | row b t => exact K.rowEntsXB_eq G h b t jf
  | aux k r => exact K.auxEntsB_eq G h k r jf

/-- `rawXB` with the chunk and row reads from arrays. -/
def rawXA (A : K.AC) (C : K.SC) (G : K.FLF) : TSrc → ℕ → List Ent
  | .row b t, jf => K.rowEntsXA A C G b t jf
  | .aux k r, j => K.auxEntsA A C G k r j

theorem rawXA_eq (G : K.FLF) (h : (K.SC.of G.F).okB = true) (s : TSrc) (jf : ℕ) :
    rawXA (K.AC.of G.F) (K.SC.of G.F) G s jf = rawXF G s jf := by
  rw [← rawXB_eq G h]
  cases s with
  | row b t => exact K.rowEntsXA_eq _ G b t jf
  | aux k r => exact K.auxEntsA_eq _ G k r jf

/-- **`rowsK`, fast**: on sorted chunk tables, `rowsK`'s fold on the arrays and the bisections; else `rowsK`. -/
def rowsKF (Q : Program) (lay : Lay) : Array (FE2 × ℕ) :=
  let G := K.FLF.ofLay Q lay
  let C := K.SC.of G.F
  let A := K.AC.of G.F
  if C.okBL then
    (rowIsF Q lay).foldl
      (fun a r => pushL keyE a (((rawXA A C G r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)))
      (Array.mkEmpty 1700000)
  else rowsK Q lay

theorem rowsKF_eq (Q : Program) (lay : Lay) : rowsKF Q lay = rowsK Q lay := by
  unfold rowsKF
  dsimp only
  by_cases hL : (K.SC.of (K.FLF.ofLay Q lay).F).okBL = true
  · have h := K.SC.okBL_okB hL
    rw [if_pos hL, rowIsF_eq]
    unfold rowsK
    simp only [rawXA_eq _ h]
  · rw [if_neg hL]

end Lvm6.V

end ScopeLvm6VPhiRowsF
end BroadPackedBundle0245

section BroadPackedBundle0248Part1
section ScopeLvm6VPhiChkF
-- New for lvm6 (ST-6, start-up speed): `phiChk`'s fast twin. `findK` builds the slot's candidate list per lookup
-- and `zpass` folds over `List.range`; here both are loops over the index arrays. With `rowsKF` (`Lvm6VPhiRowsF`),
-- `phiChkF` is `phiChk` (`phiChkF_eq`), so the guard calls `phiChkF` and its facts are `phiChk`'s.


/-!
# `phiChk`, fast

* `findGo`, `findKA`: `findK` as a loop; **`findKA_eq`**.
* `foldRange`: `(List.range' i n).foldl` as a loop; **`foldRange_eq`**.
* `cancelStepF`, `zstepF`, `zpassF`, **`cancelChkF`**: `cancelChk`'s text on them; **`cancelChkF_eq`**.
* **`phiChkF Q lay P`**: `phiChk` on `rowsKF` and `cancelChkF`; **`phiChkF_eq : phiChkF Q lay P = phiChk Q lay P`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- The candidates `pos[p], …, pos[p + n - 1]` scanned for key `k`. -/
def findGo (ka : Array (FE2 × ℕ)) (pos : Array ℕ) (k : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | p, n + 1 =>
    let i := pos.getD p 0
    if decide (i < ka.size) && (ka.getD i (0, 0)).2 == k then some i else findGo ka pos k (p + 1) n

theorem findGo_eq (ka : Array (FE2 × ℕ)) (pos : Array ℕ) (k : ℕ) : ∀ p n,
    findGo ka pos k p n =
      ((List.range' p n).map fun q => pos.getD q 0).find? fun i => decide (i < ka.size) && (ka.getD i (0, 0)).2 == k
  | _, 0 => rfl
  | p, n + 1 => by
    rw [List.range'_succ, List.map_cons, List.find?_cons, findGo, findGo_eq ka pos k (p + 1) n]
    cases (decide (pos.getD p 0 < ka.size) && (ka.getD (pos.getD p 0) (0, 0)).2 == k) <;> rfl

/-- **`findK` as a loop.** -/
def findKA (ka : Array (FE2 × ℕ)) (ix : SlotIx) (k : ℕ) : Option ℕ :=
  let s := slotOf k
  findGo ka ix.pos k (ix.off.getD s 0) (ix.off.getD (s + 1) 0 - ix.off.getD s 0)

theorem findKA_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) (k : ℕ) : findKA ka ix k = findK ka ix k := by
  unfold findKA findK SlotIx.cands
  rw [findGo_eq]

/-- `(List.range' i n).foldl f b` as a loop. -/
def foldRange {β : Type} (f : β → ℕ → β) : ℕ → ℕ → β → β
  | _, 0, b => b
  | i, n + 1, b => foldRange f (i + 1) n (f b i)

theorem foldRange_eq {β : Type} (f : β → ℕ → β) : ∀ i n b, foldRange f i n b = (List.range' i n).foldl f b
  | _, 0, _ => rfl
  | i, n + 1, b => by rw [List.range'_succ, List.foldl_cons, foldRange, foldRange_eq f (i + 1) n]

/-- `cancelStep` on `findKA`. -/
def cancelStepF (ka : Array (FE2 × ℕ)) (ix : SlotIx) (st : Array FE2 × List (FE2 × ℕ)) (p : FE2 × ℕ) :
    Array FE2 × List (FE2 × ℕ) :=
  match findKA ka ix p.2 with
  | some i => (st.1.modify i (· - p.1), st.2)
  | none => (st.1, p :: st.2)

/-- `zstep` on `findKA`. -/
def zstepF (ka : Array (FE2 × ℕ)) (ix : SlotIx) (D : Array FE2) (i : ℕ) : Array FE2 :=
  let d := D.getD i 0
  if d == 0 then D else
    match findKA ka ix (ka.getD i (0, 0)).2 with
    | some j => if j == i then D else (D.modify j (· + d)).modify i (fun _ => 0)
    | none => D

/-- `zpass` as a loop on `zstepF`. -/
def zpassF (ka : Array (FE2 × ℕ)) (ix : SlotIx) (D : Array FE2) : Array FE2 :=
  foldRange (zstepF ka ix) 0 ka.size D

/-- **`cancelChk`, fast.** -/
def cancelChkF (ka : Array (FE2 × ℕ)) (ix : SlotIx) (pe : List (FE2 × ℕ)) : Bool :=
  let st := pe.foldl (cancelStepF ka ix) (ka.map (·.1), [])
  let sa := st.2.toArray
  (zpassF ka ix st.1).all (· == 0) && (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0)

theorem cancelStepF_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) : cancelStepF ka ix = cancelStep ka ix := by
  funext st p
  unfold cancelStepF cancelStep
  rw [findKA_eq]
  rfl

theorem zpassF_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) (D : Array FE2) : zpassF ka ix D = zpass ka ix D := by
  have hz : zstepF ka ix = zstep ka ix := by
    funext D i
    unfold zstepF zstep
    rw [findKA_eq]
    rfl
  unfold zpassF zpass
  rw [foldRange_eq, hz, List.range_eq_range']

theorem cancelChkF_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) (pe : List (FE2 × ℕ)) :
    cancelChkF ka ix pe = cancelChk ka ix pe := by
  unfold cancelChkF cancelChk
  simp only [cancelStepF_eq, zpassF_eq]

/-- **`phiChk`, fast**: `rowsKF` and `cancelChkF`. -/
def phiChkF (Q : Program) (lay : Lay) (P : PT) : Bool :=
  let ka := rowsKF Q lay
  let pe := P.ents
  P.okB && pe.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) && cancelChkF ka (mkIx ka) (pe.map toIdx)

theorem phiChkF_eq (Q : Program) (lay : Lay) (P : PT) : phiChkF Q lay P = phiChk Q lay P := by
  unfold phiChkF phiChk
  simp only [rowsKF_eq, cancelChkF_eq]

end Lvm6.V

end ScopeLvm6VPhiChkF

section ScopeLvm6VPhiRowsG
-- New for lvm6 (PHF, start-up speed): `rowsK` without intermediate lists. `rowsKF` builds every row's entry list,
-- splits it (`splitEnt`), filters `o < 4` and pushes the keys; the row instances come from a list too. Here the keys
-- are pushed straight from the cells' (word, coefficient) pairs, in loops over the row instances.


/-!
# `rowsK`, fused

* `pushEnt a e`: the one key of `e` that survives `splitEnt` and `o < 4` (coordinate 0); **`pushL_split`**:
  `pushL keyE a ((l.flatMap splitEnt).filter (o < 4)) = l.foldl pushEnt a`.
* `pushT`, `rowPushA`, `rowPushXA`, `auxPushA`: `rowEntsA`, `rowEntsXA`, `auxEntsA` folded by `pushEnt`
  (**`rowPushA_eq`**, **`rowPushXA_eq`**, **`auxPushA_eq`**).
* **`rowsKG Q lay`**: `rowsKF`'s fold as loops; **`rowsKG_eq : rowsKG Q lay = rowsK Q lay`** (no hypothesis).
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## The layout caches -/

/-- `Row.w` by cases. -/
@[inline] def wF (τ : Ty) (r : Row) : ℕ :=
  match r.op with
  | .assert0 => 0
  | _ => match r.ty, τ with
    | .K, .K => 1
    | .E, .E => 1
    | _, _ => 0

theorem wF_eq (τ : Ty) : wF τ = Row.w τ := by
  funext r
  unfold wF Row.w Row.writes
  cases r.op <;> cases r.ty <;> cases τ <;> rfl

/-- `Block.tw` as a fold. -/
def twF (τ : Ty) (B : Block) : ℕ := B.tpl.foldl (fun s r => s + wF τ r) 0

theorem foldl_add_sum (f : Row → ℕ) : ∀ (l : List Row) (s : ℕ), l.foldl (fun s r => s + f r) s = s + (l.map f).sum
  | [], s => by simp
  | r :: l, s => by rw [List.foldl_cons, foldl_add_sum f l, List.map_cons, List.sum_cons]; omega

theorem twF_eq (τ : Ty) : twF τ = fun B : Block => B.tw τ := by
  funext B
  unfold twF Block.tw
  rw [foldl_add_sum, wF_eq, Nat.zero_add]

/-- **`FL.ofLay` with the writer counts as folds.** -/
def flOfLayG (Q : Program) (lay : Lay) : Lvm.Typed.K.FL :=
  let qb := Q.blocks.toArray
  let tpls := qb.map (·.tpl.toArray)
  let bl := lay.blocks.toArray
  let stK := K.psumA (qb.map fun B ↦ twF .K B * B.size) Q.nInK
  let stE := K.psumA (qb.map fun B ↦ twF .E B * B.size) Q.nInE
  let rk (τ : Ty) : Array (Array ℕ) := tpls.map fun tp ↦ K.psumA (tp.map (wF τ)) 0
  let own (τ : Ty) : Array (ℕ × ℕ × ℕ) := Id.run do
    let mut out : Array (ℕ × ℕ × ℕ) := #[]
    for b in [0:bl.size] do
      let B := bl.getD b default
      if B.tw τ > 0 then out := out.push (B.st τ, B.st τ + B.tw τ * 2 ^ B.l, b)
    return out
  let nB := bl.size
  let nX := nB + lay.aux.length
  let xch : Array (Array XChunk) := Id.run do
    let mut out : Array (Array XChunk) := Array.replicate nX #[]
    for c in lay.xs do
      if c.blk < nX then out := out.modify c.blk (·.push c)
    return out
  ⟨Q, lay, qb, tpls, bl, stK, stE, rk .K, rk .E, own .K, own .E, (lay.dense ++ lay.inp).toArray, xch,
    bl.map (·.srcK.toArray), bl.map (·.srcE.toArray), bl.map (·.cr.toArray),
    (lay.cst.map fun r ↦ (r.1, r.2.toArray)).toArray⟩

theorem flOfLayG_eq (Q : Program) (lay : Lay) : flOfLayG Q lay = Lvm.Typed.K.FL.ofLay Q lay := by
  unfold flOfLayG Lvm.Typed.K.FL.ofLay
  simp only [twF_eq, wF_eq]

/-- **`FLF.ofLay` with the writer counts as folds.** -/
def flfOfLayG (Q : Program) (lay : Lay) : K.FLF :=
  let F := flOfLayG Q lay
  ⟨F, F.qb.map (twF .K), F.qb.map (twF .E)⟩

theorem flfOfLayG_eq (Q : Program) (lay : Lay) : flfOfLayG Q lay = K.FLF.ofLay Q lay := by
  unfold flfOfLayG K.FLF.ofLay
  simp only [flOfLayG_eq, twF_eq]

/-! ## One entry's key -/

/-- **The key of an entry** that survives `splitEnt` and `o < 4`: its coordinate-0 part, if non-zero. -/
@[inline] def pushEnt (a : Array (FE2 × ℕ)) (e : Ent) : Array (FE2 × ℕ) :=
  if e.c.c₀ == 0 then a
  else a.push (if e.o / 4 = 0 then ⟨e.c.c₀, 0⟩ else ⟨0, e.c.c₀⟩, e.o % 4 + 4 * (e.x + 2 ^ 20 * e.y))

/-- `c·X^s` without the product. -/
theorem ofK_mul_xPowT (c : FK) (s : ℕ) : FE2.ofK c * xPowT s = if s = 0 then ⟨c, 0⟩ else ⟨0, c⟩ := by
  unfold xPowT
  split
  · show FE2.mul ⟨c, 0⟩ ⟨1, 0⟩ = ⟨c, 0⟩
    simp only [FE2.mul, FE2.mk.injEq, mul_one, mul_zero, add_zero]
    exact ⟨trivial, CharTwo.add_self_eq_zero c⟩
  · show FE2.mul ⟨c, 0⟩ ⟨0, 1⟩ = ⟨0, c⟩
    simp only [FE2.mul, mul_one, mul_zero, add_zero, zero_add]

theorem splitEnt_filter (e : Ent) : (splitEnt e).filter (fun e => decide (e.o < 4)) =
    if feCoord e.c 0 == 0 then [] else [⟨e.o % 4 + 4 * 0, e.x, e.y, FE2.ofK (feCoord e.c 0) * xPowT (e.o / 4)⟩] := by
  have h1 : ¬ e.o % 4 + 4 * 1 < 4 := by omega
  have h2 : ¬ e.o % 4 + 4 * 2 < 4 := by omega
  have h0 : e.o % 4 + 4 * 0 < 4 := by omega
  have hr : List.range 3 = [0, 1, 2] := rfl
  unfold splitEnt
  rw [hr]
  by_cases c0 : feCoord e.c 0 == 0 <;> by_cases c1 : feCoord e.c 1 == 0 <;> by_cases c2 : feCoord e.c 2 == 0 <;>
    simp only [List.filterMap_cons, List.filterMap_nil, c0, c1, c2, ite_true, ite_false, Bool.false_eq_true,
      List.filter_cons, List.filter_nil, decide_eq_true h0, decide_eq_false h1, decide_eq_false h2]

theorem pushEnt_eq (a : Array (FE2 × ℕ)) (e : Ent) :
    pushL keyE a ((splitEnt e).filter fun e => decide (e.o < 4)) = pushEnt a e := by
  rw [splitEnt_filter]
  unfold pushEnt
  simp only [feCoord, ofK_mul_xPowT]
  by_cases h : (e.c.c₀ == 0) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- **The keys of a list of entries, one by one.** -/
theorem pushL_split (a : Array (FE2 × ℕ)) (l : List Ent) :
    pushL keyE a ((l.flatMap splitEnt).filter fun e => decide (e.o < 4)) = l.foldl pushEnt a := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.filter_append, List.foldl_cons, ← pushEnt_eq, ← ih]
    unfold pushL
    rw [List.foldl_append]

/-! ## A row's keys -/

/-- `tagE o x l` folded by `pushEnt`. -/
@[inline] def pushT (o x : ℕ) (a : Array (FE2 × ℕ)) (l : List (ℕ × FE)) : Array (FE2 × ℕ) :=
  l.foldl (fun a p => pushEnt a ⟨o, x, p.1, p.2⟩) a

theorem foldl_tagE (o x : ℕ) (a : Array (FE2 × ℕ)) (l : List (ℕ × FE)) :
    (tagE o x l).foldl pushEnt a = pushT o x a l := by
  unfold tagE pushT
  rw [List.foldl_map]

/-- `rowEntsA` folded by `pushEnt`. -/
def rowPushA (A : K.AC) (C : K.SC) (G : K.FLF) (b t jf : ℕ) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => K.slotRA C F b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    K.cellEntsFA A C F a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := K.cellEntsFA A C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => pushT 3 x (pushT 2 x (pushT 1 x (pushT 0 x a (arg 0 1)) (arg 1 1)) (arg 2 1)) res
  | .lin k k' => pushT 3 x (pushT 2 x (pushT 2 x (pushT 2 x a (arg 0 1)) (arg 1 (FE.ofK k)))
      [(F.lay.one, FE.ofK k')]) res
  | .assert0 => pushT 1 x (pushT 0 x a (arg 1 1)) (arg 0 1)
  | .fixmul => pushT 3 x (pushT 2 x (pushT 2 x a (arg 0 (FE.ofK (F.Q.fixMat j)))) (arg 1 1)) res
  | _ => a

theorem rowPushA_eq (A : K.AC) (C : K.SC) (G : K.FLF) (b t jf : ℕ) (a : Array (FE2 × ℕ)) :
    rowPushA A C G b t jf a = (K.rowEntsA A C G b t jf).foldl pushEnt a := by
  unfold rowPushA K.rowEntsA
  dsimp only
  cases ((G.F.tpls.getD b #[]).getD t default).op <;>
    simp only [List.foldl_append, foldl_tagE, List.foldl_nil, List.foldl_cons, pushT] <;> rfl

/-- `rowEntsXA` folded by `pushEnt`. -/
def rowPushXA (A : K.AC) (C : K.SC) (G : K.FLF) (b t jf : ℕ) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => K.slotRA C F b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    K.cellEntsFA A C F a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := K.cellEntsFA A C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1 : List (ℕ × FE) := K.cellEntsFA A C F .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      pushT 7 x (pushT 3 x (pushT 6 x (pushT 2 x (pushT 5 x (pushT 1 x (pushT 4 x (pushT 0 x a
        (arg 0 1)) (arg 1 1)) (arg 2 1)) (arg 3 1)) (arg 4 1)) (arg 5 1)) res) res1
  | .e2 (.lin k k₀ k₁) false =>
      pushT 7 x (pushT 3 x (pushT 6 x (pushT 6 x (pushT 6 x (pushT 2 x (pushT 2 x (pushT 2 x a
        (arg 0 1)) (arg 2 (FE.ofK k))) [(F.lay.one, FE.ofK k₀)]) (arg 1 1)) (arg 3 (FE.ofK k)))
        [(F.lay.one, FE.ofK k₁)]) res) res1
  | .e2 _ true => a
  | _ => rowPushA A C G b t jf a

theorem rowPushXA_eq (A : K.AC) (C : K.SC) (G : K.FLF) (b t jf : ℕ) (a : Array (FE2 × ℕ)) :
    rowPushXA A C G b t jf a = (K.rowEntsXA A C G b t jf).foldl pushEnt a := by
  unfold rowPushXA K.rowEntsXA
  dsimp only
  cases ((G.F.tpls.getD b #[]).getD t default).op with
  | e2 f h =>
    cases f <;> cases h <;> simp only [List.foldl_append, foldl_tagE, List.foldl_nil, List.foldl_cons, pushT] <;> rfl
  | _ => exact rowPushA_eq A C G b t jf a

/-- `auxEntsA` folded by `pushEnt`. -/
def auxPushA (A : K.AC) (C : K.SC) (G : K.FLF) (k r j : ℕ) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
  let F := G.F
  let x := K.slotRA C F (F.bl.size + k) r j
  ((A.aux.getD k #[]).getD r default).ops.foldl (fun a e ↦
    pushT e.1 x a (match e.2.1 with
      | .word base stride => [(base + stride * j, e.2.2)]
      | .cell c => K.cellEntsFA A C F c.ty (c.at [j]) e.2.2
      | .one => [(F.lay.one, e.2.2)])) a

theorem auxPushA_eq (A : K.AC) (C : K.SC) (G : K.FLF) (k r j : ℕ) (a : Array (FE2 × ℕ)) :
    auxPushA A C G k r j a = (K.auxEntsA A C G k r j).foldl pushEnt a := by
  unfold auxPushA K.auxEntsA
  dsimp only
  rw [List.foldl_flatMap]
  simp only [foldl_tagE]
  rfl

/-- `rawXA` folded by `pushEnt`. -/
def rawPushA (A : K.AC) (C : K.SC) (G : K.FLF) (a : Array (FE2 × ℕ)) : TSrc → ℕ → Array (FE2 × ℕ)
  | .row b t, jf => rowPushXA A C G b t jf a
  | .aux k r, j => auxPushA A C G k r j a

theorem rawPushA_eq (A : K.AC) (C : K.SC) (G : K.FLF) (a : Array (FE2 × ℕ)) (s : TSrc) (jf : ℕ) :
    rawPushA A C G a s jf = (rawXA A C G s jf).foldl pushEnt a := by
  cases s with
  | row b t => exact rowPushXA_eq A C G b t jf a
  | aux k r => exact auxPushA_eq A C G k r jf a

/-! ## The `K` words in a table -/

/-- A table of `wordKFA`'s values at `L, L + 1, …`. -/
structure WM where
  L : ℕ
  M : Array ℕ

/-- `wordKFA` read from a table where it has one. -/
@[inline] def wordKM (W : WM) (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (n : ℕ) : ℕ :=
  if h : W.L ≤ n ∧ n - W.L < W.M.size then W.M[n - W.L] else K.wordKFA A C F n

/-- **The table of `wordKFA`** on `[L, N)`. -/
def memoK (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (L N : ℕ) : WM :=
  ⟨L, (Array.range (N - L)).map fun i => K.wordKFA A C F (L + i)⟩

theorem wordKM_memoK (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (L N n : ℕ) :
    wordKM (memoK A C F L N) A C F n = K.wordKFA A C F n := by
  unfold wordKM memoK
  dsimp only
  split
  · rename_i h
    simp only [Array.getElem_map, Array.getElem_range]
    congr 1
    omega
  · rfl

/-- A cell's keys (`cellEntsFA` tagged and folded), the `K` words from `M`. -/
@[inline] def pushC (M : WM) (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (o x : ℕ) (a : Array (FE2 × ℕ)) (τ : Ty)
    (n : ℕ) (w : FE) : Array (FE2 × ℕ) :=
  match τ with
  | .K => match F.cst n with
    | some v => pushEnt a ⟨o, x, F.lay.one, w * FE.ofK v⟩
    | none => pushEnt a ⟨o, x, wordKM M A C F n, w⟩
  | .E => pushT o x a (K.cellEntsFA A C F .E n w)

theorem pushC_memoK (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (L N o x : ℕ) (a : Array (FE2 × ℕ)) (τ : Ty) (n : ℕ)
    (w : FE) : pushC (memoK A C F L N) A C F o x a τ n w = pushT o x a (K.cellEntsFA A C F τ n w) := by
  unfold pushC K.cellEntsFA
  cases τ with
  | K =>
    cases F.cst n with
    | some v => rfl
    | none =>
      show pushEnt a ⟨o, x, wordKM (memoK A C F L N) A C F n, w⟩ = _
      rw [wordKM_memoK]
      rfl
  | E => rfl

/-- `unflat` with the dimensions' powers given (no `2 ^ d` per call). -/
def unflatP : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | d :: ds, n => n % d.2 :: unflatP ds (n / d.2)

theorem unflatP_eq : ∀ (ds : List ℕ) (n : ℕ), unflatP (ds.map fun d => (d, 2 ^ d)) n = unflat ds n
  | [], _ => rfl
  | d :: ds, n => by
    rw [List.map_cons, unflatP, unflat, unflatP_eq ds]

/-- A template row's data that does not move with the iteration. -/
structure RowD where
  row : Row
  /-- The loop dimensions with their powers. -/
  dims : List (ℕ × ℕ)
  /-- The slot without the iteration (`slotRA C F b r 0`'s search), if any. -/
  xb : Option ℕ
  sK : ℕ
  tK : ℕ
  rK : ℕ
  sE : ℕ
  tE : ℕ
  rE : ℕ

/-- The slot search of `slotRA`, once per template row. -/
def slotB (C : K.SC) (F : Lvm.Typed.K.FL) (b r : ℕ) : Option ℕ :=
  match K.bsI (C.xt.getD b #[]) r with
  | some i =>
    let c := (F.xch.getD b #[]).getD i default
    some (c.base + (r - c.r0) * 2 ^ c.l)
  | none => none

theorem slotB_eq (C : K.SC) (F : Lvm.Typed.K.FL) (b r jf : ℕ) :
    (match slotB C F b r with | some v => v + jf | none => 0) = K.slotRA C F b r jf := by
  unfold slotB K.slotRA
  cases K.bsI (C.xt.getD b #[]) r <;> rfl

/-- **Row `t` of block `b`'s data.** -/
def RowD.of (C : K.SC) (G : K.FLF) (b t : ℕ) : RowD :=
  let F := G.F
  ⟨(F.tpls.getD b #[]).getD t default, (F.qb.getD b default).dims.map fun d => (d, 2 ^ d),
    match (F.crA.getD b #[]).getD t none with
    | some r => slotB C F b r
    | none => none,
    F.stK.getD b 0, G.twK.getD b 0, (F.rkK.getD b #[]).getD t 0,
    F.stE.getD b 0, G.twE.getD b 0, (F.rkE.getD b #[]).getD t 0⟩

/-- `rowPushA` on `RowD` and `pushC`. -/
def rowPushM (M : WM) (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (D : RowD) (jf : ℕ) (a : Array (FE2 × ℕ)) :
    Array (FE2 × ℕ) :=
  let row := D.row
  let j := unflatP D.dims jf
  let x := match D.xb with
    | some v => v + jf
    | none => 0
  let ck := D.sK + D.tK * jf + D.rK
  let ce := D.sE + D.tE * jf + D.rE
  let arg (k : ℕ) (o : ℕ) (w : FE) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
    let c := row.args.getD k default
    pushC M A C F o x a c.ty (c.at j) w
  let res (o : ℕ) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
    pushC M A C F o x a row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => res 3 (arg 2 2 1 (arg 1 1 1 (arg 0 0 1 a)))
  | .lin k k' => res 3 (pushEnt (arg 1 2 (FE.ofK k) (arg 0 2 1 a)) ⟨2, x, F.lay.one, FE.ofK k'⟩)
  | .assert0 => arg 0 1 1 (arg 1 0 1 a)
  | .fixmul => res 3 (arg 1 2 1 (arg 0 2 (FE.ofK (F.Q.fixMat j)) a))
  | _ => a

/-- `rowPushXA` on `RowD` and `pushC`. -/
def rowPushXM (M : WM) (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (D : RowD) (jf : ℕ) (a : Array (FE2 × ℕ)) :
    Array (FE2 × ℕ) :=
  let row := D.row
  let j := unflatP D.dims jf
  let x := match D.xb with
    | some v => v + jf
    | none => 0
  let ck := D.sK + D.tK * jf + D.rK
  let ce := D.sE + D.tE * jf + D.rE
  let arg (k : ℕ) (o : ℕ) (w : FE) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
    let c := row.args.getD k default
    pushC M A C F o x a c.ty (c.at j) w
  let res (o : ℕ) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
    pushC M A C F o x a row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .e2 .mul false =>
      pushC M A C F 7 x (res 3 (arg 5 6 1 (arg 4 2 1 (arg 3 5 1 (arg 2 1 1 (arg 1 4 1 (arg 0 0 1 a))))))) .K (ck + 1) 1
  | .e2 (.lin k k₀ k₁) false =>
      pushC M A C F 7 x (res 3 (pushEnt (arg 3 6 (FE.ofK k) (arg 1 6 1
        (pushEnt (arg 2 2 (FE.ofK k) (arg 0 2 1 a)) ⟨2, x, F.lay.one, FE.ofK k₀⟩))) ⟨6, x, F.lay.one, FE.ofK k₁⟩))
        .K (ck + 1) 1
  | .e2 _ true => a
  | _ => rowPushM M A C F D jf a

theorem rowPushM_eq (A : K.AC) (C : K.SC) (G : K.FLF) (L N b t jf : ℕ) (a : Array (FE2 × ℕ)) :
    rowPushM (memoK A C G.F L N) A C G.F (RowD.of C G b t) jf a = rowPushA A C G b t jf a := by
  unfold rowPushM rowPushA RowD.of
  dsimp only
  simp only [pushC_memoK, unflatP_eq]
  have hx : (match (match (G.F.crA.getD b #[]).getD t none with
      | some r => slotB C G.F b r
      | none => none) with
      | some v => v + jf
      | none => 0) = (match (G.F.crA.getD b #[]).getD t none with
      | some r => K.slotRA C G.F b r jf
      | none => 0) := by
    cases (G.F.crA.getD b #[]).getD t none with
    | some r => exact slotB_eq C G.F b r jf
    | none => rfl
  rw [hx]
  cases ((G.F.tpls.getD b #[]).getD t default).op <;> simp only [pushT, List.foldl_cons, List.foldl_nil]

theorem rowPushXM_eq (A : K.AC) (C : K.SC) (G : K.FLF) (L N b t jf : ℕ) (a : Array (FE2 × ℕ)) :
    rowPushXM (memoK A C G.F L N) A C G.F (RowD.of C G b t) jf a = rowPushXA A C G b t jf a := by
  unfold rowPushXM rowPushXA
  rw [← rowPushM_eq A C G L N b t jf a]
  unfold RowD.of
  dsimp only
  simp only [pushC_memoK, unflatP_eq]
  have hx : (match (match (G.F.crA.getD b #[]).getD t none with
      | some r => slotB C G.F b r
      | none => none) with
      | some v => v + jf
      | none => 0) = (match (G.F.crA.getD b #[]).getD t none with
      | some r => K.slotRA C G.F b r jf
      | none => 0) := by
    cases (G.F.crA.getD b #[]).getD t none with
    | some r => exact slotB_eq C G.F b r jf
    | none => rfl
  rw [hx]
  cases ((G.F.tpls.getD b #[]).getD t default).op with
  | e2 f h =>
    cases f <;> cases h <;> simp only [pushT, List.foldl_cons, List.foldl_nil]
  | _ => rfl

/-- `auxPushA` with the `K` words from `M`. -/
def auxPushM (M : WM) (A : K.AC) (C : K.SC) (F : Lvm.Typed.K.FL) (k r j : ℕ) (a : Array (FE2 × ℕ)) :
    Array (FE2 × ℕ) :=
  let x := K.slotRA C F (F.bl.size + k) r j
  ((A.aux.getD k #[]).getD r default).ops.foldl (fun a e ↦
    match e.2.1 with
    | .word base stride => pushEnt a ⟨e.1, x, base + stride * j, e.2.2⟩
    | .cell c => pushC M A C F e.1 x a c.ty (c.at [j]) e.2.2
    | .one => pushEnt a ⟨e.1, x, F.lay.one, e.2.2⟩) a

theorem auxPushM_eq (A : K.AC) (C : K.SC) (G : K.FLF) (L N k r j : ℕ) (a : Array (FE2 × ℕ)) :
    auxPushM (memoK A C G.F L N) A C G.F k r j a = auxPushA A C G k r j a := by
  unfold auxPushM auxPushA
  dsimp only
  congr 1
  funext a e
  cases e.2.1 <;> simp only [pushC_memoK, pushT, List.foldl_cons, List.foldl_nil]

/-- `auxPushM` with the row's entries and slot search given. -/
def auxRowM (M : WM) (A : K.AC) (C : K.SC) (F : K.FL) (ops : List (ℕ × AOp × FE)) (xb : Option ℕ) (j : ℕ)
    (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
  let x := match xb with
    | some v => v + j
    | none => 0
  ops.foldl (fun a e ↦
    match e.2.1 with
    | .word base stride => pushEnt a ⟨e.1, x, base + stride * j, e.2.2⟩
    | .cell c => pushC M A C F e.1 x a c.ty (c.at [j]) e.2.2
    | .one => pushEnt a ⟨e.1, x, F.lay.one, e.2.2⟩) a

theorem auxRowM_eq (M : WM) (A : K.AC) (C : K.SC) (F : K.FL) (k r j : ℕ) (a : Array (FE2 × ℕ)) :
    auxRowM M A C F ((A.aux.getD k #[]).getD r default).ops (slotB C F (F.bl.size + k) r) j a =
      auxPushM M A C F k r j a := by
  unfold auxRowM auxPushM
  rw [slotB_eq]

/-! ## All rows -/

/-- The keys of the row instances of `Q`'s blocks (`rowIsF`'s first part), as loops. -/
def blkPush (A : K.AC) (C : K.SC) (G : K.FLF) (ab : Array Block) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
  foldRange (fun a b =>
    let B := ab.getD b default
    foldRange (fun a t => foldRange (fun a jf => rowPushXA A C G b t jf a) 0 (2 ^ B.lsize) a) 0 B.tpl.length a)
    0 ab.size a

/-- The keys of the auxiliary row instances (`rowIsF`'s second part), as loops. -/
def auxPush (A : K.AC) (C : K.SC) (G : K.FLF) (ax : Array ABlk) (a : Array (FE2 × ℕ)) : Array (FE2 × ℕ) :=
  foldRange (fun a k =>
    let X := ax.getD k default
    foldRange (fun a r => foldRange (fun a j => auxPushA A C G k r j a) 0 (2 ^ X.l) a) 0 X.rows.length a)
    0 ax.size a

/-- `blkPush` on `RowD` and the word table. -/
def blkPushM (M : WM) (A : K.AC) (C : K.SC) (G : K.FLF) (ab : Array Block) (a : Array (FE2 × ℕ)) :
    Array (FE2 × ℕ) :=
  foldRange (fun a b =>
    let B := ab.getD b default
    foldRange (fun a t =>
      let D := RowD.of C G b t
      foldRange (fun a jf => rowPushXM M A C G.F D jf a) 0 (2 ^ B.lsize) a) 0 B.tpl.length a)
    0 ab.size a

/-- `auxPush` on the word table. -/
def auxPushW (M : WM) (A : K.AC) (C : K.SC) (G : K.FLF) (ax : Array ABlk) (a : Array (FE2 × ℕ)) :
    Array (FE2 × ℕ) :=
  foldRange (fun a k =>
    let X := ax.getD k default
    foldRange (fun a r =>
      let ops := ((A.aux.getD k #[]).getD r default).ops
      let xb := slotB C G.F (G.F.bl.size + k) r
      foldRange (fun a j => auxRowM M A C G.F ops xb j a) 0 (2 ^ X.l) a) 0 X.rows.length a)
    0 ax.size a

theorem blkPushM_eq (A : K.AC) (C : K.SC) (G : K.FLF) (L N : ℕ) (ab : Array Block) (a : Array (FE2 × ℕ)) :
    blkPushM (memoK A C G.F L N) A C G ab a = blkPush A C G ab a := by
  unfold blkPushM blkPush
  simp only [rowPushXM_eq]

theorem auxPushW_eq (A : K.AC) (C : K.SC) (G : K.FLF) (L N : ℕ) (ax : Array ABlk) (a : Array (FE2 × ℕ)) :
    auxPushW (memoK A C G.F L N) A C G ax a = auxPush A C G ax a := by
  unfold auxPushW auxPush
  simp only [auxRowM_eq, auxPushM_eq]

/-- **`rowsK`, fused**: on sorted chunk tables, the keys pushed in loops (the `K` words below the last `K` cell
read from a table); else `rowsK`. -/
def rowsKG (Q : Program) (lay : Lay) : Array (FE2 × ℕ) :=
  let G := flfOfLayG Q lay
  let C := K.SC.of G.F
  let A := K.AC.of G.F
  if C.okBL then
    let M := memoK A C G.F Q.nInK (G.F.stK.getD (G.F.stK.size - 1) 0)
    auxPushW M A C G lay.aux.toArray (blkPushM M A C G Q.blocks.toArray (Array.mkEmpty 3000000))
  else rowsK Q lay

theorem foldl_rowIsF (Q : Program) (lay : Lay) (A : K.AC) (C : K.SC) (G : K.FLF) (a : Array (FE2 × ℕ)) :
    (rowIsF Q lay).foldl (fun a r => (rawXA A C G r.1 r.2).foldl pushEnt a) a =
      auxPush A C G lay.aux.toArray (blkPush A C G Q.blocks.toArray a) := by
  unfold rowIsF auxPush blkPush
  simp only [List.foldl_append, List.foldl_flatMap, List.foldl_map, foldRange_eq, ← List.range_eq_range',
    ← rawPushA_eq]
  rfl

/-- **`rowsKG` is `rowsK`.** -/
theorem rowsKG_eq (Q : Program) (lay : Lay) : rowsKG Q lay = rowsK Q lay := by
  rw [← rowsKF_eq]
  unfold rowsKG rowsKF
  rw [flfOfLayG_eq]
  dsimp only
  split
  · simp only [pushL_split, blkPushM_eq, auxPushW_eq]
    rw [foldl_rowIsF]
    simp [Array.mkEmpty]
  · rfl

end Lvm6.V

end ScopeLvm6VPhiRowsG
end BroadPackedBundle0248Part1

section BroadLvm6VPhiChkG
-- New for lvm6 (PHF, start-up speed): `phiChk` without the table's entry list. `phiChkF` builds `P.ents` (2.9 M
-- entries as list cells and tuples), maps it to keys and folds the cancellation over it; here the cancellation and
-- the entry bounds are folded straight over the table's kinds (`PT.foldG`), the keys of `rowsKG` read from an array
-- of keys alone.


/-!
# `phiChk`, fused

* `CTpl.foldG`, `AK.foldG`, **`PT.foldG`**: `P.ents.foldl` without the list (**`PT.foldG_eq`**), the powers
  `2 ^ a`, `2 ^ bb` of a class computed once.
* `CTpl.okBG`, `PT.okBG`: `okB` with the powers computed once (`rfl`).
* `findKs`, `zpassK`: `findKA`, `zpassF` on the keys `ka.map (·.2)` (**`findKs_eq`**, **`zpassK_eq`**).
* `CS`, `stepK`: one entry's bound check and cancellation step (**`foldl_stepK`**: the bounds and `cancelChkF`'s fold).
* **`phiChkG Q lay P`**; **`phiChkG_eq : phiChkG Q lay P = phiChk Q lay P`** (no hypothesis).
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## The table's entries as a fold -/

/-- `k.ents.foldl g` without the list (the templates' entries built once). -/
@[specialize] def CTpl.foldG {σ : Type} (g : σ → Q4 → σ) (k : CTpl) (s : σ) : σ :=
  let e0 := k.t0.ents
  let e1 := k.t1.ents
  let e2 := k.t2.ents
  if 64 ≤ k.a ∨ 64 ≤ k.bb then k.ents.foldl g s else
  let pa := 2 ^ k.a
  let pb := 2 ^ k.bb
  let s := foldRange (fun s j =>
    let xj := k.xb + j * pa
    let yj := k.yb + j * pb
    e0.foldl (fun s e => g s (e.1, e.2.1, xj + e.2.2.1, yj + e.2.2.2)) s) 0 k.n s
  let s := foldRange (fun s j =>
    let xj := k.xb + j * pa
    let yj := k.yb + (j - 1) * pb
    e1.foldl (fun s e => g s (e.1, e.2.1, xj + e.2.2.1, yj + e.2.2.2)) s) 1 (k.n - 1) s
  foldRange (fun s j =>
    let xj := k.xb + j * pa
    e2.foldl (fun s e => g s (e.1, e.2.1, xj + e.2.2.1, e.2.2.2)) s) 0 k.n s

theorem CTpl.foldG_eq {σ : Type} (g : σ → Q4 → σ) (k : CTpl) (s : σ) : k.foldG g s = k.ents.foldl g s := by
  unfold CTpl.foldG
  split
  · rfl
  · unfold CTpl.ents
    simp only [List.foldl_append, List.foldl_flatMap, List.foldl_map, foldRange_eq, List.range_eq_range']

/-- `k.ents.foldl g` without the list. -/
@[specialize] def AK.foldG {σ : Type} (g : σ → Q4 → σ) (k : AK) (s : σ) : σ :=
  let stride := 2 ^ k.a
  foldRange (fun s j =>
    let offset := j * stride
    k.rows.foldl (fun s r => r.2.foldl (fun s t =>
      g s (t.c, t.o, r.1 + offset, k.wd t j)) s) s) 0 k.n s

theorem AK.foldG_eq {σ : Type} (g : σ → Q4 → σ) (k : AK) (s : σ) : k.foldG g s = k.ents.foldl g s := by
  unfold AK.foldG AK.ents AK.rowEnts
  simp only [List.foldl_flatMap, List.foldl_map, foldRange_eq, List.range_eq_range', ← Array.foldl_toList]

/-- Stream checked gather entries in precisely the same order as GK.ents. -/
def GK.foldG {σ : Type} (f : σ → Q4 → σ) (g : GK) (s : σ) : σ :=
  g.rows.foldl (fun s r =>
    foldRange (fun s h =>
      let y := 2048 * g.gh.getD h 0
      let a := g.go.getD h 0
      foldRange (fun s c =>
        let w := g.cw.getD c 0 + y
        let b := g.co.getD c 0
        foldRange (fun s t => f s (g.coef t,r.2.1,r.1 + g.lj.getD t 0,w))
          b (g.co.getD (c+1) 0 - b) s)
        a (g.go.getD (h+1) 0 - a) s)
      r.2.2.1 (r.2.2.2-r.2.2.1) s) s

theorem GK.foldG_eq {σ : Type} (f : σ → Q4 → σ) (g : GK) (s : σ) :
    g.foldG f s = g.ents.foldl f s := by
  simp only [GK.foldG, GK.ents, rg, foldRange_eq, List.foldl_flatMap, List.foldl_map, ← Array.foldl_toList]
  rfl

def RK.foldG {σ : Type} (f : σ → Q4 → σ) (k : RK) (s : σ) : σ :=
  k.runs.foldl (fun s r =>
    r.2.2.foldl (fun s l =>
      if l.p then f (f s (l.c,r.2.1,r.1,2*l.y)) (l.c*xF,r.2.1,r.1,2*l.y+1)
      else f s (l.c,r.2.1,r.1,l.y)) s) s

theorem RK.foldG_eq {σ : Type} (f : σ → Q4 → σ) (k : RK) (s : σ) :
    k.foldG f s = k.ents.foldl f s := by
  have line (o x : ℕ) (l : RL) (a : σ) :
      (l.ents o x).foldl f a =
        if l.p then f (f a (l.c,o,x,2*l.y)) (l.c*xF,o,x,2*l.y+1)
        else f a (l.c,o,x,l.y) := by
    cases l with | mk c y b => cases b <;> rfl
  simp only [RK.foldG,RK.ents,List.foldl_flatMap,← Array.foldl_toList,line]

/-- **`P.ents.foldl g` without the list.** -/
@[specialize] def PT.foldG {σ : Type} (g : σ → Q4 → σ) (P : PT) (s : σ) : σ :=
  let s := P.cls.foldl (fun s k => k.foldG g s) s
  let s := P.ak.foldl (fun s k => k.foldG g s) s
  let s := P.str.foldl (fun s k => k.ents.foldl g s) s
  let s := P.gk.foldl (fun s k => k.foldG g s) s
  let s := P.bk.foldl (fun s k => k.toCTpl.foldG g s) s
  let s := P.rest.ents.foldl g s
  P.rk.foldG g s

theorem PT.foldG_eq {σ : Type} (g : σ → Q4 → σ) (P : PT) (s : σ) : P.foldG g s = P.ents.foldl g s := by
  unfold PT.foldG PT.ents PT.kents
  simp only [CTpl.foldG_eq, AK.foldG_eq, GK.foldG_eq, RK.foldG_eq, List.foldl_append, List.foldl_flatMap, ← Array.foldl_toList, BKB.ents]

/-! ## The table check with the powers hoisted -/

/-- `CTpl.okB` with `2 ^ a`, `2 ^ bb` computed once (not per template entry). -/
def CTpl.okBG (k : CTpl) : Bool :=
  let pa := 2 ^ k.a
  let pb := 2 ^ k.bb
  decide (k.a + k.L ≤ 20) && decide (k.bb + k.L ≤ 21) && decide (k.n ≤ 2 ^ k.L) &&
    k.xb % 2 ^ (k.a + k.L) == 0 && k.yb % 2 ^ (k.bb + k.L) == 0 &&
    k.t0.ents.all (fun e => decide (e.2.2.1 < pa) && decide (e.2.2.2 < pb)) &&
    k.t1.ents.all (fun e => decide (e.2.2.1 < pa) && decide (e.2.2.2 < pb)) &&
    k.t2.ents.all (fun e => decide (e.2.2.1 < pa)) && decide (1 ≤ k.bb)

theorem CTpl.okBG_eq : CTpl.okBG = CTpl.okB := rfl

/-- `PT.okB` on `CTpl.okBG`. -/
def PT.okBG (P : PT) : Bool :=
  P.cls.toList.all CTpl.okBG && (P.ak.toList.all AK.okB && P.str.toList.all SRunF.okB &&
    P.gk.toList.all GK.okB && P.bk.toList.all fun k =>
      k.toCTpl.okBG && decide (k.β ≤ k.a) && decide (k.β ≤ k.bb) && decide (k.nb ≤ 2 ^ k.β))

theorem PT.okBG_eq (P : PT) : P.okBG = P.okB := rfl

/-! ## The cancellation on the keys -/

/-- `findGo` on the keys. -/
def findGoK (ks : Array ℕ) (pos : Array ℕ) (k : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | p, n + 1 =>
    let i := pos.getD p 0
    if decide (i < ks.size) && ks.getD i 0 == k then some i else findGoK ks pos k (p + 1) n

theorem getD_map_snd (ka : Array (FE2 × ℕ)) (i : ℕ) : (ka.map (·.2)).getD i 0 = (ka.getD i (0, 0)).2 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ka[i]? <;> rfl

theorem findGoK_eq (ka : Array (FE2 × ℕ)) (pos : Array ℕ) (k : ℕ) : ∀ p n,
    findGoK (ka.map (·.2)) pos k p n = findGo ka pos k p n
  | _, 0 => rfl
  | p, n + 1 => by
    unfold findGoK findGo
    simp only [Array.size_map, getD_map_snd, findGoK_eq ka pos k (p + 1) n]

/-- `findKA` on the keys. -/
@[inline] def findKs (ks : Array ℕ) (ix : SlotIx) (k : ℕ) : Option ℕ :=
  let s := slotOf k
  findGoK ks ix.pos k (ix.off.getD s 0) (ix.off.getD (s + 1) 0 - ix.off.getD s 0)

theorem findKs_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) (k : ℕ) : findKs (ka.map (·.2)) ix k = findKA ka ix k := by
  unfold findKs findKA
  rw [findGoK_eq]

/-- The fold's state: the bounds so far, the coefficients, the side list. -/
structure CS where
  ok : Bool
  D : Array FE2
  side : List (FE2 × ℕ)

/-- `zstepF` on the keys alone. -/
def zstepK (ks : Array ℕ) (ix : SlotIx) (D : Array FE2) (i : ℕ) : Array FE2 :=
  let d := D.getD i 0
  if d == 0 then D else
    match findKs ks ix (ks.getD i 0) with
    | some j => if j == i then D else (D.modify j (· + d)).modify i (fun _ => 0)
    | none => D

/-- `zpassF` on the keys alone. -/
def zpassK (ks : Array ℕ) (ix : SlotIx) (D : Array FE2) : Array FE2 :=
  foldRange (zstepK ks ix) 0 ks.size D

theorem zpassK_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) (D : Array FE2) :
    zpassK (ka.map (·.2)) ix D = zpassF ka ix D := by
  have hz : zstepK (ka.map (·.2)) ix = zstepF ka ix := by
    funext D i
    unfold zstepK zstepF
    simp only [getD_map_snd, findKs_eq] <;> rfl
  unfold zpassK zpassF
  rw [hz, Array.size_map]

/-- `stepG` on the keys alone. -/
@[inline] def stepK (ks : Array ℕ) (ix : SlotIx) (st : CS) (q : Q4) : CS :=
  let ok := st.ok && (decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20))
  let k := idxOf q.2.1 q.2.2.1 q.2.2.2
  match findKs ks ix k with
  | some i => ⟨ok, st.D.modify i (· - q.1), st.side⟩
  | none => ⟨ok, st.D, (q.1, k) :: st.side⟩

theorem stepK_eq (ka : Array (FE2 × ℕ)) (ix : SlotIx) (b : Bool) (D : Array FE2) (L : List (FE2 × ℕ)) (q : Q4) :
    stepK (ka.map (·.2)) ix ⟨b, D, L⟩ q =
      ⟨b && (decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)), (cancelStepF ka ix (D, L) (toIdx q)).1,
        (cancelStepF ka ix (D, L) (toIdx q)).2⟩ := by
  unfold stepK cancelStepF toIdx
  dsimp only
  rw [findKs_eq]
  cases findKA ka ix (idxOf q.2.1 q.2.2.1 q.2.2.2) <;> rfl

/-- **The fused fold is the bounds check and `cancelChkF`'s fold.** -/
theorem foldl_stepK (ka : Array (FE2 × ℕ)) (ix : SlotIx) : ∀ (pe : List Q4) (b : Bool) (D : Array FE2)
    (L : List (FE2 × ℕ)),
    pe.foldl (stepK (ka.map (·.2)) ix) ⟨b, D, L⟩ =
      ⟨b && pe.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)),
        ((pe.map toIdx).foldl (cancelStepF ka ix) (D, L)).1, ((pe.map toIdx).foldl (cancelStepF ka ix) (D, L)).2⟩
  | [], b, D, L => by simp
  | q :: pe, b, D, L => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, List.all_cons, stepK_eq, foldl_stepK ka ix pe,
      Bool.and_assoc]

/-- **`phiChk`, fused.** -/
def phiChkG (Q : Program) (lay : Lay) (P : PT) : Bool :=
  let ka := rowsKG Q lay
  let ks := ka.map (·.2)
  let ix := mkIx ka
  let st := P.foldG (stepK ks ix) ⟨true, ka.map (·.1), []⟩
  let sa := st.side.toArray
  P.okBG && st.ok && (zpassK ks ix st.D).all (· == 0) && (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0)

/-- **`phiChkG` is `phiChk`.** -/
theorem phiChkG_eq (Q : Program) (lay : Lay) (P : PT) : phiChkG Q lay P = phiChk Q lay P := by
  rw [← phiChkF_eq]
  unfold phiChkG phiChkF cancelChkF
  rw [rowsKG_eq, ← rowsKF_eq, PT.okBG_eq]
  dsimp only
  rw [PT.foldG_eq, foldl_stepK, zpassK_eq]
  simp only [Bool.true_and, Bool.and_assoc]

end Lvm6.V
end BroadLvm6VPhiChkG
