import Lvm6VPhiCons
import PackedBundle0240
import PackedBundle0194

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
