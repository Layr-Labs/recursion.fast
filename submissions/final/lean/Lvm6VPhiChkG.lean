import Lvm6VPhiChkQ
import LvmWiringXF
import LvmQTypedSWire

section
-- Lvm6VPhiRowsG
section
-- Lvm6VPhiChkF
section
-- Lvm6VPhiRowsF
section
-- Lvm6FLA
section
-- Lvm6FLB
-- New for lvm6 (WP LAY4): binary-search twins of the wiring cache's chunk searches (`FL.slotR`, `BLay.slotWord`)
-- and of the entry functions the blob exporter calls (`FLF.rowEntsX`, `FLF.auxEnts`), equal to them when the chunk
-- tables are sorted (`SC.okB`, checked once).

/-!
# Chunk searches by bisection

`FL.slotR b r jf` (the slot of constraint rank `r` of block `b`) and `BLay.slotWord τ s jf m` (the word of result
`s`) scan the block's chunk lists with `find?`, once per entry. LAY4's first-fit layout splits a glue block into
hundreds of chunks (CC's block 105: 413), so the exporter's entry pass grew from 136 s to more than 400 s.

* **`trs lo len L k`**: the intervals `[lo c, lo c + len c)` of a list, tagged with their positions from `k`;
  **`trs_find`**: a `find?` on them, mapped back through the position, is the list's own `find?`.
* **`SC`**, **`SC.of F`**: per block the interval tables of the constraint chunks and of the `K`/`E` word chunks;
  **`SC.okB`**: every table sorted and disjoint (`fl_bsLoop_spec`'s hypothesis), checked once.
* **`slotRB`**, **`slotWordB`**: the searches by `FL.bsRec` (the owner search); **`slotRB_eq`**,
  **`slotWordB_eq`**: equal to `FL.slotR`, `BLay.slotWord` under `SC.okB`.
* **`rowEntsXB`**, **`auxEntsB`**: `FLF.rowEntsX`, `FLF.auxEnts` with the bisections (the same text otherwise);
  **`rowEntsXB_eq`**, **`auxEntsB_eq`**: equal under `SC.okB`. Nothing here is a statement of the entry: the
  exporter uses them, the blob's entries are the same.
-/

set_option autoImplicit false

namespace Lvm.Typed.K

open Lvm.Loop

/-! ## Interval tables -/

/-- The intervals `[lo c, lo c + len c)` of `L`, tagged with their positions from `k`. -/
def trs {α : Type} (lo len : α → ℕ) : List α → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | c :: L, k => (lo c, lo c + len c, k) :: trs lo len L (k + 1)

theorem trs_ge {α : Type} (lo len : α → ℕ) : ∀ (L : List α) (k : ℕ), ∀ x ∈ trs lo len L k, k ≤ x.2.2
  | [], _, x, hx => by simp [trs] at hx
  | c :: L, k, x, hx => by
    simp only [trs, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]
    · have := trs_ge lo len L (k + 1) x hx
      omega

theorem trs_wf {α : Type} (lo len : α → ℕ) : ∀ (L : List α) (k : ℕ), ∀ x ∈ trs lo len L k, x.1 ≤ x.2.1
  | [], _, x, hx => by simp [trs] at hx
  | c :: L, k, x, hx => by
    simp only [trs, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Nat.le_add_right _ _
    · exact trs_wf lo len L (k + 1) x hx

/-- **A search on the tagged intervals is the list's search.** -/
theorem trs_find {α : Type} [Inhabited α] (lo len : α → ℕ) (r : ℕ) : ∀ (L : List α) (k : ℕ),
    ((trs lo len L k).find? fun x ↦ decide (x.1 ≤ r ∧ r < x.2.1)).map (fun x ↦ L.getD (x.2.2 - k) default) =
      L.find? fun c ↦ decide (lo c ≤ r ∧ r < lo c + len c)
  | [], _ => rfl
  | c :: L, k => by
    by_cases h : lo c ≤ r ∧ r < lo c + len c
    · rw [trs, List.find?_cons_of_pos (by simpa using h), List.find?_cons_of_pos (by simpa using h)]
      simp
    · rw [trs, List.find?_cons_of_neg (by simpa using h), List.find?_cons_of_neg (by simpa using h),
        ← trs_find lo len r L (k + 1)]
      cases hf : (trs lo len L (k + 1)).find? (fun x ↦ decide (x.1 ≤ r ∧ r < x.2.1)) with
      | none => rfl
      | some x =>
        have hx := trs_ge lo len L (k + 1) x (List.mem_of_find?_eq_some hf)
        obtain ⟨d, hd⟩ : ∃ d, x.2.2 = k + 1 + d := ⟨x.2.2 - (k + 1), by omega⟩
        simp only [Option.map_some, hd, show k + 1 + d - k = d + 1 by omega,
          show k + 1 + d - (k + 1) = d by omega, List.getD_cons_succ]

/-! ## The tables of a cache -/

/-- The interval table of a block's constraint chunks. -/
def tblX (a : Array XChunk) : Array (ℕ × ℕ × ℕ) := (trs XChunk.r0 XChunk.n a.toList 0).toArray

/-- The interval table of a block's word chunks. -/
def tblR (l : List RChunk) : Array (ℕ × ℕ × ℕ) := (trs RChunk.s0 RChunk.n l 0).toArray

/-- **The search tables**: per block (and auxiliary block) its constraint chunks, per block its `K` and `E`
word chunks. -/
structure SC where
  /-- Constraint chunks (`FL.xch`). -/
  xt : Array (Array (ℕ × ℕ × ℕ))
  /-- `K` word chunks (`BLay.chK`). -/
  kt : Array (Array (ℕ × ℕ × ℕ))
  /-- `E` word chunks (`BLay.chE`). -/
  et : Array (Array (ℕ × ℕ × ℕ))

/-- The tables of `F`. -/
def SC.of (F : FL) : SC :=
  ⟨F.xch.map tblX, F.bl.map fun B ↦ tblR B.chK, F.bl.map fun B ↦ tblR B.chE⟩

/-- A table is sorted and disjoint. -/
def sortedB (a : Array (ℕ × ℕ × ℕ)) : Bool := decide (a.toList.Pairwise fun x y ↦ x.2.1 ≤ y.1)

/-- **Every table sorted** (the bisection's hypothesis; checked once). -/
def SC.okB (C : SC) : Bool := C.xt.all sortedB && C.kt.all sortedB && C.et.all sortedB

theorem sortedB_getD (A : Array (Array (ℕ × ℕ × ℕ))) (h : A.all sortedB = true) (b : ℕ) :
    sortedB (A.getD b #[]) = true := by
  by_cases hb : b < A.size
  · rw [Array.all_eq_true] at h
    simpa [Array.getD, hb] using h b hb
  · simp [Array.getD, hb, sortedB]

theorem getD_map_tbl {β : Type} [Inhabited β] (A : Array β) (g : β → Array (ℕ × ℕ × ℕ)) (hg : g default = #[])
    (b : ℕ) : (A.map g).getD b #[] = g (A.getD b default) := by
  by_cases hb : b < A.size
  · simp [Array.getD, hb]
  · simp [Array.getD, hb, hg]

/-- The bisection of a table (`FL.bsRec`, the owner search). -/
def bsI (a : Array (ℕ × ℕ × ℕ)) (n : ℕ) : Option ℕ := FL.bsRec a n 0 a.size (a.size + 1)

/-- **`bsI` on a sorted table of a list is the list's search**, mapped back through the position. -/
theorem bsI_trs {α : Type} [Inhabited α] (lo len : α → ℕ) (L : List α) (r : ℕ)
    (hs : sortedB (trs lo len L 0).toArray = true) :
    (bsI (trs lo len L 0).toArray r).map (fun i ↦ L.getD i default) =
      L.find? fun c ↦ decide (lo c ≤ r ∧ r < lo c + len c) := by
  unfold bsI
  rw [bsRec_eq, fl_bsLoop_spec _ _ (by simpa [sortedB] using hs)
    (by simpa using trs_wf lo len L 0), ← trs_find lo len r L 0]
  simp only [Option.map_map]
  rfl

/-! ## The searches -/

/-- **`FL.slotR` by bisection.** -/
def slotRB (C : SC) (F : FL) (b r jf : ℕ) : ℕ :=
  match bsI (C.xt.getD b #[]) r with
  | some i =>
    let c := (F.xch.getD b #[]).toList.getD i default
    c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0

theorem slotRB_eq (F : FL) (h : (SC.of F).okB = true) (b r jf : ℕ) :
    slotRB (SC.of F) F b r jf = F.slotR b r jf := by
  simp only [SC.okB, Bool.and_eq_true] at h
  have hs := sortedB_getD _ h.1.1 b
  have hx : (SC.of F).xt.getD b #[] = tblX (F.xch.getD b #[]) := getD_map_tbl _ _ rfl b
  rw [hx] at hs
  have key := bsI_trs XChunk.r0 XChunk.n (F.xch.getD b #[]).toList r hs
  unfold slotRB FL.slotR
  rw [hx, ← Array.find?_toList, ← key]
  unfold tblX
  cases bsI (trs XChunk.r0 XChunk.n (F.xch.getD b #[]).toList 0).toArray r <;> rfl

/-- **`BLay.slotWord` by bisection** (block `b`'s copy). -/
def slotWordB (C : SC) (F : FL) (b : ℕ) (τ : Ty) (s jf m : ℕ) : ℕ :=
  let B := F.bl.getD b default
  match bsI ((match τ with | .K => C.kt | .E => C.et).getD b #[]) s with
  | some i =>
    let c := (B.ch τ).getD i default
    c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0

theorem slotWordB_eq (F : FL) (h : (SC.of F).okB = true) (b : ℕ) (τ : Ty) (s jf m : ℕ) :
    slotWordB (SC.of F) F b τ s jf m = (F.bl.getD b default).slotWord τ s jf m := by
  simp only [SC.okB, Bool.and_eq_true] at h
  have hT : ((match τ with | .K => (SC.of F).kt | .E => (SC.of F).et).getD b #[]) =
      tblR ((F.bl.getD b default).ch τ) := by
    cases τ
    · exact getD_map_tbl _ (fun B : BLay ↦ tblR B.chK) rfl b
    · exact getD_map_tbl _ (fun B : BLay ↦ tblR B.chE) rfl b
  have hs : sortedB (tblR ((F.bl.getD b default).ch τ)) = true := by
    rw [← hT]
    cases τ
    · exact sortedB_getD _ h.1.2 b
    · exact sortedB_getD _ h.2 b
  have key := bsI_trs RChunk.s0 RChunk.n ((F.bl.getD b default).ch τ) s hs
  unfold slotWordB BLay.slotWord
  rw [hT, ← key]
  unfold tblR
  cases bsI (trs RChunk.s0 RChunk.n ((F.bl.getD b default).ch τ) 0).toArray s <;> rfl

/-! ## The twins of the cell words and the entries -/

/-- `FL.wordC` on `slotWordB` (block `b`). -/
def wordCB (C : SC) (F : FL) (b : ℕ) (τ : Ty) (n s jf m : ℕ) : ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => slotWordB C F b τ s jf m

theorem wordCB_eq (F : FL) (h : (SC.of F).okB = true) (b : ℕ) (τ : Ty) (n s jf m : ℕ) :
    wordCB (SC.of F) F b τ n s jf m = F.wordC (F.bl.getD b default) τ n s jf m := by
  unfold wordCB FL.wordC
  simp only [slotWordB_eq F h]
  rfl

/-- `FL.wordKF` on `wordCB`. -/
def wordKFB (C : SC) (F : FL) (n : ℕ) : ℕ :=
  match F.ownerF .K n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stK
    match (F.srcKA.getD b #[]).getD (off % B.twK) default with
    | .slot s => wordCB C F b .K n s (off / B.twK) 0
    | .alias tgt => F.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => F.wordD .K n 0

theorem wordKFB_eq (F : FL) (h : (SC.of F).okB = true) (n : ℕ) : wordKFB (SC.of F) F n = F.wordKF n := by
  unfold wordKFB FL.wordKF
  simp only [wordCB_eq F h]
  rfl

/-- `FL.wordE3` on `wordCB`, `wordKFB`. -/
def wordE3B (C : SC) (F : FL) (n : ℕ) : ℕ × ℕ × ℕ :=
  match F.ownerF .E n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stE
    match (F.srcEA.getD b #[]).getD (off % B.twE) default with
    | .slot s => (wordCB C F b .E n s (off / B.twE) 0, wordCB C F b .E n s (off / B.twE) 1,
        wordCB C F b .E n s (off / B.twE) 2)
    | .load args =>
      let j := unflat B.dims (off / B.twE)
      (wordKFB C F ((args.getD 0 default).at j), wordKFB C F ((args.getD 1 default).at j),
        wordKFB C F ((args.getD 2 default).at j))
    | .alias _ => (0, 0, 0)
  | none => (F.wordD .E n 0, F.wordD .E n 1, F.wordD .E n 2)

theorem wordE3B_eq (F : FL) (h : (SC.of F).okB = true) (n : ℕ) : wordE3B (SC.of F) F n = F.wordE3 n := by
  unfold wordE3B FL.wordE3
  simp only [wordCB_eq F h, wordKFB_eq F h]
  rfl

/-- `FL.cellEntsF` on `wordKFB`, `wordE3B`. -/
def cellEntsFB (C : SC) (F : FL) (τ : Ty) (n : ℕ) (w : FE) : List (ℕ × FE) :=
  match τ with
  | .K => match F.cst n with
    | some v => [(F.lay.one, w * FE.ofK v)]
    | none => [(wordKFB C F n, w)]
  | .E =>
    let ws := wordE3B C F n
    let wy := w * FE.y
    [(ws.1, w), (ws.2.1, wy), (ws.2.2, wy * FE.y)]

theorem cellEntsFB_eq (F : FL) (h : (SC.of F).okB = true) (τ : Ty) (n : ℕ) (w : FE) :
    cellEntsFB (SC.of F) F τ n w = F.cellEntsF τ n w := by
  unfold cellEntsFB FL.cellEntsF
  simp only [wordKFB_eq F h, wordE3B_eq F h]
  rfl

/-- `FLF.rowEnts` on the bisections. -/
def rowEntsB (C : SC) (G : FLF) (b t jf : ℕ) : List Ent :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => slotRB C F b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    cellEntsFB C F a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := cellEntsFB C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => tagE 0 x (arg 0 1) ++ tagE 1 x (arg 1 1) ++ tagE 2 x (arg 2 1) ++ tagE 3 x res
  | .lin k k' => tagE 2 x (arg 0 1 ++ arg 1 (FE.ofK k) ++ [(F.lay.one, FE.ofK k')]) ++ tagE 3 x res
  | .assert0 => tagE 0 x (arg 1 1) ++ tagE 1 x (arg 0 1)
  | .fixmul => tagE 2 x (arg 0 (FE.ofK (F.Q.fixMat j)) ++ arg 1 1) ++ tagE 3 x res
  | _ => []

theorem rowEntsB_eq (G : FLF) (h : (SC.of G.F).okB = true) (b t jf : ℕ) :
    rowEntsB (SC.of G.F) G b t jf = G.rowEnts b t jf := by
  unfold rowEntsB FLF.rowEnts
  simp only [slotRB_eq G.F h, cellEntsFB_eq G.F h]
  rfl

/-- **`FLF.rowEntsX` on the bisections.** -/
def rowEntsXB (C : SC) (G : FLF) (b t jf : ℕ) : List Ent :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => slotRB C F b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    cellEntsFB C F a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := cellEntsFB C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1 : List (ℕ × FE) := cellEntsFB C F .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => rowEntsB C G b t jf

theorem rowEntsXB_eq (G : FLF) (h : (SC.of G.F).okB = true) (b t jf : ℕ) :
    rowEntsXB (SC.of G.F) G b t jf = G.rowEntsX b t jf := by
  unfold rowEntsXB FLF.rowEntsX
  simp only [slotRB_eq G.F h, cellEntsFB_eq G.F h, rowEntsB_eq G h]
  rfl

/-- `FLF.auxEnts` on the bisections. -/
def auxEntsB (C : SC) (G : FLF) (k r j : ℕ) : List Ent :=
  let F := G.F
  let x := slotRB C F (F.bl.size + k) r j
  ((F.lay.aux.getD k default).rows.getD r default).ops.flatMap fun e ↦
    tagE e.1 x (match e.2.1 with
      | .word base stride => [(base + stride * j, e.2.2)]
      | .cell a => cellEntsFB C F a.ty (a.at [j]) e.2.2
      | .one => [(F.lay.one, e.2.2)])

theorem auxEntsB_eq (G : FLF) (h : (SC.of G.F).okB = true) (k r j : ℕ) :
    auxEntsB (SC.of G.F) G k r j = G.auxEnts k r j := by
  unfold auxEntsB FLF.auxEnts
  simp only [slotRB_eq G.F h, cellEntsFB_eq G.F h]
  rfl

end Lvm.Typed.K

end

-- New for lvm6 (ST-6, start-up speed): array twins of LAY4's bisection entry functions (`Lvm6FLB`). `slotWordB`
-- reads a block's result chunks with `List.getD` and `auxEntsB` an auxiliary block's rows with `List.getD` on the
-- auxiliary-block list, once per cell or row instance (59% of `rowsK`'s pass in a stack sample); here both are
-- arrays built once (`AC.of`). The text is `Lvm6FLB`'s otherwise.

/-!
# The entry functions on arrays

* **`AC`**, `AC.of F`: the blocks' `K`/`E` result chunks and the auxiliary blocks' rows as arrays.
* `chainB`, `sortedL`, **`SC.okBL`**, **`SC.okBL_okB`**: `SC.okB` in one pass per table (adjacent pairs; the order is
  transitive on well-formed intervals).
* `slotRA` (**`slotRA_eq`**), `slotWordA`, `wordCA`, `wordKFA`, `wordE3A`, `cellEntsFA`, `rowEntsA`, **`rowEntsXA`**, **`auxEntsA`**: `Lvm6FLB`'s
  twins with those reads from `AC`; **`rowEntsXA_eq`**, **`auxEntsA_eq`**: equal to `rowEntsXB`, `auxEntsB` (no
  hypothesis).
-/

set_option autoImplicit false

namespace Lvm.Typed.K

open Lvm.Loop

/-- The array caches of the entry functions. -/
structure AC where
  /-- Per block, `BLay.chK` as an array. -/
  chK : Array (Array RChunk)
  /-- Per block, `BLay.chE` as an array. -/
  chE : Array (Array RChunk)
  /-- Per auxiliary block, its rows as an array. -/
  aux : Array (Array ARow)

/-- **The caches of `F`.** -/
def AC.of (F : FL) : AC :=
  ⟨F.bl.map fun B ↦ B.chK.toArray, F.bl.map fun B ↦ B.chE.toArray, F.lay.aux.toArray.map fun A ↦ A.rows.toArray⟩

theorem getD_toArray {α : Type} [Inhabited α] (l : List α) (i : ℕ) : l.toArray.getD i default = l.getD i default := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem getD_map_toArray {β γ : Type} [Inhabited β] [Inhabited γ] (A : Array β) (g : β → List γ) (hg : g default = [])
    (b : ℕ) : (A.map fun x ↦ (g x).toArray).getD b #[] = (g (A.getD b default)).toArray := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases A[b]? <;> simp [hg]

theorem chA_getD (F : FL) (τ : Ty) (b i : ℕ) :
    ((match τ with | .K => (AC.of F).chK | .E => (AC.of F).chE).getD b #[]).getD i default =
      ((F.bl.getD b default).ch τ).getD i default := by
  cases τ
  · show ((F.bl.map fun B ↦ B.chK.toArray).getD b #[]).getD i default = _
    rw [getD_map_toArray F.bl BLay.chK rfl, getD_toArray]; rfl
  · show ((F.bl.map fun B ↦ B.chE.toArray).getD b #[]).getD i default = _
    rw [getD_map_toArray F.bl BLay.chE rfl, getD_toArray]; rfl

theorem auxA_getD (F : FL) (k r : ℕ) :
    ((AC.of F).aux.getD k #[]).getD r default = ((F.lay.aux.getD k default).rows.getD r default) := by
  show ((F.lay.aux.toArray.map fun A ↦ A.rows.toArray).getD k #[]).getD r default = _
  rw [getD_map_toArray F.lay.aux.toArray ABlk.rows rfl, getD_toArray, getD_toArray]

/-! ## The table check in one pass -/

/-- Adjacent intervals in order, each well formed (one pass; `sortedB` compares every pair). -/
def chainB : List (ℕ × ℕ × ℕ) → Bool
  | x :: y :: l => decide (x.1 ≤ x.2.1) && decide (x.2.1 ≤ y.1) && chainB (y :: l)
  | [x] => decide (x.1 ≤ x.2.1)
  | [] => true

theorem chainB_wf {x : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : chainB (x :: l) = true) : x.1 ≤ x.2.1 := by
  cases l with
  | nil => simpa [chainB] using h
  | cons y l => simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem chainB_tail {x : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : chainB (x :: l) = true) : chainB l = true := by
  cases l with
  | nil => rfl
  | cons y l => simp only [chainB, Bool.and_eq_true] at h; exact h.2

theorem chainB_head : ∀ (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)), chainB (x :: l) = true → ∀ z ∈ l, x.2.1 ≤ z.1
  | _, [], _, _, hz => by simp at hz
  | x, y :: l, h, z, hz => by
    have h' := h
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h'
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h'.1.2
    · exact h'.1.2.trans ((chainB_wf h'.2).trans (chainB_head y l h'.2 z hz))

theorem chainB_pairwise : ∀ l : List (ℕ × ℕ × ℕ), chainB l = true → l.Pairwise fun x y ↦ x.2.1 ≤ y.1
  | [], _ => List.Pairwise.nil
  | x :: l, h => List.Pairwise.cons (chainB_head x l h) (chainB_pairwise l (chainB_tail h))

/-- `sortedB` in one pass. -/
def sortedL (a : Array (ℕ × ℕ × ℕ)) : Bool := chainB a.toList

theorem sortedL_sortedB (a : Array (ℕ × ℕ × ℕ)) (h : sortedL a = true) : sortedB a = true := by
  unfold sortedB
  exact decide_eq_true (chainB_pairwise _ h)

/-- **`SC.okB` in one pass per table.** -/
def SC.okBL (C : SC) : Bool := C.xt.all sortedL && C.kt.all sortedL && C.et.all sortedL

theorem all_sortedL {A : Array (Array (ℕ × ℕ × ℕ))} (h : A.all sortedL = true) : A.all sortedB = true := by
  rw [Array.all_eq_true] at h ⊢
  exact fun i hi ↦ sortedL_sortedB _ (h i hi)

theorem SC.okBL_okB {C : SC} (h : C.okBL = true) : C.okB = true := by
  simp only [SC.okBL, SC.okB, Bool.and_eq_true] at h ⊢
  exact ⟨⟨all_sortedL h.1.1, all_sortedL h.1.2⟩, all_sortedL h.2⟩

/-! ## The searches and entries on arrays -/

/-- `slotRB` reading the chunk array directly (`slotRB` converts it to a list per call). -/
def slotRA (C : SC) (F : FL) (b r jf : ℕ) : ℕ :=
  match bsI (C.xt.getD b #[]) r with
  | some i =>
    let c := (F.xch.getD b #[]).getD i default
    c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0

theorem slotRA_eq (C : SC) (F : FL) (b r jf : ℕ) : slotRA C F b r jf = slotRB C F b r jf := by
  unfold slotRA slotRB
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- `slotWordB` with the chunks from `AC`. -/
def slotWordA (A : AC) (C : SC) (F : FL) (b : ℕ) (τ : Ty) (s jf m : ℕ) : ℕ :=
  let B := F.bl.getD b default
  match bsI ((match τ with | .K => C.kt | .E => C.et).getD b #[]) s with
  | some i =>
    let c := ((match τ with | .K => A.chK | .E => A.chE).getD b #[]).getD i default
    c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0

theorem slotWordA_eq (C : SC) (F : FL) (b : ℕ) (τ : Ty) (s jf m : ℕ) :
    slotWordA (AC.of F) C F b τ s jf m = slotWordB C F b τ s jf m := by
  unfold slotWordA slotWordB
  simp only [chA_getD]

/-- `wordCB` on `slotWordA`. -/
def wordCA (A : AC) (C : SC) (F : FL) (b : ℕ) (τ : Ty) (n s jf m : ℕ) : ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => slotWordA A C F b τ s jf m

theorem wordCA_eq (C : SC) (F : FL) (b : ℕ) (τ : Ty) (n s jf m : ℕ) :
    wordCA (AC.of F) C F b τ n s jf m = wordCB C F b τ n s jf m := by
  unfold wordCA wordCB
  simp only [slotWordA_eq]

/-- `wordKFB` on `wordCA`. -/
def wordKFA (A : AC) (C : SC) (F : FL) (n : ℕ) : ℕ :=
  match F.ownerF .K n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stK
    match (F.srcKA.getD b #[]).getD (off % B.twK) default with
    | .slot s => wordCA A C F b .K n s (off / B.twK) 0
    | .alias tgt => F.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => F.wordD .K n 0

theorem wordKFA_eq (C : SC) (F : FL) (n : ℕ) : wordKFA (AC.of F) C F n = wordKFB C F n := by
  unfold wordKFA wordKFB
  simp only [wordCA_eq]

/-- `wordE3B` on `wordCA`, `wordKFA`. -/
def wordE3A (A : AC) (C : SC) (F : FL) (n : ℕ) : ℕ × ℕ × ℕ :=
  match F.ownerF .E n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stE
    match (F.srcEA.getD b #[]).getD (off % B.twE) default with
    | .slot s => (wordCA A C F b .E n s (off / B.twE) 0, wordCA A C F b .E n s (off / B.twE) 1,
        wordCA A C F b .E n s (off / B.twE) 2)
    | .load args =>
      let j := unflat B.dims (off / B.twE)
      (wordKFA A C F ((args.getD 0 default).at j), wordKFA A C F ((args.getD 1 default).at j),
        wordKFA A C F ((args.getD 2 default).at j))
    | .alias _ => (0, 0, 0)
  | none => (F.wordD .E n 0, F.wordD .E n 1, F.wordD .E n 2)

theorem wordE3A_eq (C : SC) (F : FL) (n : ℕ) : wordE3A (AC.of F) C F n = wordE3B C F n := by
  unfold wordE3A wordE3B
  simp only [wordCA_eq, wordKFA_eq]

/-- `cellEntsFB` on `wordKFA`, `wordE3A`. -/
def cellEntsFA (A : AC) (C : SC) (F : FL) (τ : Ty) (n : ℕ) (w : FE) : List (ℕ × FE) :=
  match τ with
  | .K => match F.cst n with
    | some v => [(F.lay.one, w * FE.ofK v)]
    | none => [(wordKFA A C F n, w)]
  | .E =>
    let ws := wordE3A A C F n
    let wy := w * FE.y
    [(ws.1, w), (ws.2.1, wy), (ws.2.2, wy * FE.y)]

theorem cellEntsFA_eq (C : SC) (F : FL) (τ : Ty) (n : ℕ) (w : FE) :
    cellEntsFA (AC.of F) C F τ n w = cellEntsFB C F τ n w := by
  unfold cellEntsFA cellEntsFB
  simp only [wordKFA_eq, wordE3A_eq]

/-- `rowEntsB` on `cellEntsFA`. -/
def rowEntsA (A : AC) (C : SC) (G : FLF) (b t jf : ℕ) : List Ent :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => slotRA C F b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    cellEntsFA A C F a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := cellEntsFA A C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => tagE 0 x (arg 0 1) ++ tagE 1 x (arg 1 1) ++ tagE 2 x (arg 2 1) ++ tagE 3 x res
  | .lin k k' => tagE 2 x (arg 0 1 ++ arg 1 (FE.ofK k) ++ [(F.lay.one, FE.ofK k')]) ++ tagE 3 x res
  | .assert0 => tagE 0 x (arg 1 1) ++ tagE 1 x (arg 0 1)
  | .fixmul => tagE 2 x (arg 0 (FE.ofK (F.Q.fixMat j)) ++ arg 1 1) ++ tagE 3 x res
  | _ => []

theorem rowEntsA_eq (C : SC) (G : FLF) (b t jf : ℕ) :
    rowEntsA (AC.of G.F) C G b t jf = rowEntsB C G b t jf := by
  unfold rowEntsA rowEntsB
  simp only [cellEntsFA_eq, slotRA_eq]

/-- **`rowEntsXB` on `cellEntsFA`.** -/
def rowEntsXA (A : AC) (C : SC) (G : FLF) (b t jf : ℕ) : List Ent :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => slotRA C F b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    cellEntsFA A C F a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := cellEntsFA A C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1 : List (ℕ × FE) := cellEntsFA A C F .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => rowEntsA A C G b t jf

theorem rowEntsXA_eq (C : SC) (G : FLF) (b t jf : ℕ) :
    rowEntsXA (AC.of G.F) C G b t jf = rowEntsXB C G b t jf := by
  unfold rowEntsXA rowEntsXB
  simp only [cellEntsFA_eq, rowEntsA_eq, slotRA_eq]

/-- **`auxEntsB` with the rows from `AC`.** -/
def auxEntsA (A : AC) (C : SC) (G : FLF) (k r j : ℕ) : List Ent :=
  let F := G.F
  let x := slotRA C F (F.bl.size + k) r j
  ((A.aux.getD k #[]).getD r default).ops.flatMap fun e ↦
    tagE e.1 x (match e.2.1 with
      | .word base stride => [(base + stride * j, e.2.2)]
      | .cell a => cellEntsFA A C F a.ty (a.at [j]) e.2.2
      | .one => [(F.lay.one, e.2.2)])

theorem auxEntsA_eq (C : SC) (G : FLF) (k r j : ℕ) :
    auxEntsA (AC.of G.F) C G k r j = auxEntsB C G k r j := by
  unfold auxEntsA auxEntsB
  simp only [cellEntsFA_eq, auxA_getD, slotRA_eq]

end Lvm.Typed.K

end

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

end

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

end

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

end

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
  foldRange (fun s j => k.rows.foldl (fun s r => r.2.foldl (fun s t =>
    g s (t.c, t.o, r.1 + j * 2 ^ k.a, k.wd t j)) s) s) 0 k.n s

theorem AK.foldG_eq {σ : Type} (g : σ → Q4 → σ) (k : AK) (s : σ) : k.foldG g s = k.ents.foldl g s := by
  unfold AK.foldG AK.ents AK.rowEnts
  simp only [List.foldl_flatMap, List.foldl_map, foldRange_eq, List.range_eq_range', ← Array.foldl_toList]

/-- **`P.ents.foldl g` without the list.** -/
@[specialize] def PT.foldG {σ : Type} (g : σ → Q4 → σ) (P : PT) (s : σ) : σ :=
  let s := P.cls.foldl (fun s k => k.foldG g s) s
  let s := P.ak.foldl (fun s k => k.foldG g s) s
  let s := P.str.foldl (fun s k => k.ents.foldl g s) s
  let s := P.gk.foldl (fun s k => k.ents.foldl g s) s
  let s := P.bk.foldl (fun s k => k.toCTpl.foldG g s) s
  let s := P.rest.ents.foldl g s
  P.rk.ents.foldl g s

theorem PT.foldG_eq {σ : Type} (g : σ → Q4 → σ) (P : PT) (s : σ) : P.foldG g s = P.ents.foldl g s := by
  unfold PT.foldG PT.ents PT.kents
  simp only [CTpl.foldG_eq, AK.foldG_eq, List.foldl_append, List.foldl_flatMap, ← Array.foldl_toList, BKB.ents]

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
    simp only [getD_map_snd, findKs_eq]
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

/-- The empty side table needs no million-slot index. -/
private def checkSide (sa : Array (FE2 × ℕ)) : Bool :=
  sa.isEmpty || (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0)

private theorem checkSide_eq (sa : Array (FE2 × ℕ)) :
    checkSide sa = (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0) := by
  by_cases h : sa.isEmpty
  · rw [Array.isEmpty_iff.mp h]
    simp [checkSide, zpassF, foldRange]
  · simp [checkSide, h]

/-- **`phiChk`, fused.** -/
def phiChkG (Q : Program) (lay : Lay) (P : PT) : Bool :=
  let ka := rowsKG Q lay
  let ks := ka.map (·.2)
  let ix := mkIx ka
  let st := P.foldG (stepK ks ix) ⟨true, ka.map (·.1), []⟩
  let sa := st.side.toArray
  P.okBG && st.ok && (zpassK ks ix st.D).all (· == 0) && checkSide sa

/-- **`phiChkG` is `phiChk`.** -/
theorem phiChkG_eq (Q : Program) (lay : Lay) (P : PT) : phiChkG Q lay P = phiChk Q lay P := by
  rw [← phiChkF_eq]
  unfold phiChkG phiChkF cancelChkF
  rw [rowsKG_eq, ← rowsKF_eq, PT.okBG_eq]
  dsimp only
  rw [PT.foldG_eq, foldl_stepK, zpassK_eq, checkSide_eq]
  simp only [Bool.true_and, Bool.and_assoc]

end Lvm6.V
