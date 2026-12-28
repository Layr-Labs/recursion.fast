import Lvm6KMultiShapeB
import PackedBundle0121Part1
import PackedBundle0185
import PackedBundle0187
import LvmE2VFastK
import PackedBundle0181

section ScopeLvm6KsHLink
-- New for H6 (shape B): the sponge link at κ_s = hh + 1 over two halves of `2^hh` rows (H6-LOG G2; SPEC-B §3.2).
-- Half `t` (row bit `hh`) carries child `t`: its rows below the split `2^hh − 2^xl` take their message lanes from
-- child `t`'s stream `M t`, the rows from the split from `X` at `j' + 2^xl·t`. V's selector of the rows from the
-- split is `Π_{xl ≤ j < hh} ρ_j` (bit `hh` free). At shape B, `hh = 13`, `xl = 10`. `b1-link`: no shift sumcheck;
-- the zero test at the coordinates `(ρ, λ)` is left as one linear claim on the stack (`ksLinkProgB`, `LinkSumB`).

/-!
# The two-half `KS` link (`ksLinkProgB`, `ksLinkSpecB`)

* `msgH hh xl M X`: the message table of the two halves (`M t x l`: child `t`'s stream, row `x < split`;
  `X j l`: `X`'s row `j = j' + 2^xl·t`, `2^(xl+1)` rows).
* `selXHF hh xl pt = Π_{xl ≤ j < hh} pt_j`.
* `ksLinkProgB hh`: the `hh + 6` coordinates `ρ ‖ λ` (`c = 1`), nothing else (`b1-link`).
* `LinkSumB`: the zero test's value at `(ρ, λ)` as one linear form on the tables: the shifted `Y` (kernel `scKF`),
  `in`, `M`'s closed form over the halves, the selector times `X` at `ρ_{<xl} ‖ ρ_hh`; it is 0.
* **`msgH_mle`**: the message table's extension at a point is `M`'s closed form plus the selector times `X`'s.
* **`zero_of_linkSum`**: `LinkSumB` is the table's extension at `ρ ‖ λ` (`ZeroOnF`), split into the four parts.
* **`ksLinkSpecB`**: from doom of the sponge link (messages `msgH`) and `R` to doom of `LinkSumB` and `R`; lead 0,
  the coordinates `c = 1` (`zeroSpecE2`). The stack claim of `LinkSumB` (value 0, weight evaluated by V at the
  opening's point) replaces `ksLinkSpecE2`'s shift sumcheck and its four values.
-/

set_option autoImplicit false

namespace Lvm6.KsH

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open Lvm.KG (SpongeLink ksMsg ksSplitN)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Definitions -/

/-- **The two-half selector** `Π_{xl ≤ j < hh} pt_j` (bit `hh` free). -/
def selXHF {F : Type} [Field F] (hh xl : ℕ) (pt : List F) : F := selXF xl (pt.take hh)

/-! ## The split of the message table -/

section Alg

variable {F : Type} [Field F] [Algebra K F]

omit [Algebra K F] in
theorem eqAtF_cat (a b : List F) {u : ℕ} (hu : u < 2 ^ a.length) (v : ℕ) :
    eqAtF (a ++ b) (u + 2 ^ a.length * v) = eqAtF a u * eqAtF b v := by
  rw [eqAtF_append, eqAtF_mod a (u + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, zero_add]

/-- `X`'s two halves on `xl + 1` variables. -/
theorem xhalves_mle (xl : ℕ) (X : ℕ → K) {b : List F} (hb : b.length = xl) (c : F) :
    ∑ t ∈ range 2, eqAtF [c] t * ∑ j ∈ range (2 ^ xl), eqAtF b j * kF (X (j + 2 ^ xl * t)) =
      stepMleF (xl + 1) (b ++ [c]) X := by
  unfold stepMleF
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (Finset.sum_congr rfl fun j hj ↦ ?_)
  · have hj' : j < 2 ^ b.length := by rw [hb]; exact Finset.mem_range.1 hj
    have h := eqAtF_cat b [c] hj' 0
    rw [mul_zero, add_zero] at h
    rw [h]; ring
  · have hj' : j < 2 ^ b.length := by rw [hb]; exact Finset.mem_range.1 hj
    have h := eqAtF_cat b [c] hj' 1
    rw [mul_one, hb] at h
    rw [add_comm (2 ^ xl) j, h, mul_one]; ring

end Alg

/-! ## The no-split instance of `ksMsg` -/

theorem ksSplitN_self (hk : ℕ) : ksSplitN hk hk = 0 := by simp [ksSplitN]

theorem ksMsg_self (hk : ℕ) (M T : ℕ → ℕ → K) : ksMsg (ksSplitN hk hk) M T = T := by
  funext i l; simp [ksMsg, ksSplitN_self]

variable {β : Type} {C : List Ev → Set β} [Finite β]

end Lvm6.KsH

end ScopeLvm6KsHLink

section ScopeLvm6FLB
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

end ScopeLvm6FLB

section ScopeLvm6KMultiShape
-- Multi-segment (D = 3, S = 8 = 2^3, segBits = 3, slotBits = 8, unpacked packBits = 0) Keccak GKR
-- layer algebra for Shape B. Purely Shape-B-local (zero changes to P17 / core modules). Mirrors
-- `LvmE2VGkrLayer` with 8 segments (`2 ^ (h + 3)` instance-segment pairs), 3 rounds per segment,
-- and zero RMFE packing (kappa = 1, no product polynomial).

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Multi-segment shape constants (`D = 3, S = 8`) -/

/-- Grind for the 8-coordinate `(r_seg, r_lane)` start group (`admits 8 4 = true`). -/
abbrev gSegB : ℕ := 4

/-- Composing consecutive `roundsFrom` segments. -/
theorem roundsFrom_add (s a b : ℕ) (h : s + a + b ≤ 24) (x : KeccakState) :
    roundsFrom (s + a) b (roundsFrom s a x) = roundsFrom s (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [roundsFrom_succ (by omega), show a + (b + 1) = (a + b) + 1 by omega,
      roundsFrom_succ (by omega), ih (by omega), Nat.add_assoc]

/-- `keccakF1600` is 24 rounds from round 0. -/
theorem keccakF_eq_roundsFrom24 (a : KeccakState) : keccakF1600 a = roundsFrom 0 24 a := by
  rw [keccakF_eq, show (12 : ℕ) = 0 + 12 by rfl, roundsFrom_add 0 12 12 (by norm_num)]

/-! ## Unpacked claims and layer algebra over `F` (`2 ^ (h + 3)` instance-segment pairs) -/

section FieldAlg

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiB (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiB b j) : F) = bitF (b j) + (1 + bitF (b (kAlong j 1))) * bitF (b (kAlong j 2)) := by
  rw [chiB, bitF_xor, bitF_and, bitF_not]

omit [CharP F 2] in
/-- The verifier's `iota` term for `D = 3, S = 8` (generalized in the round-constant sum `rc`). -/
def iotaGB (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  sumF ((List.range 8).map fun segment ↦
    segments.getD segment 0 * rc (Lvm.keccakRC.getD (3 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F`. -/
def iotaSB (h step : ℕ) (claim : KClaim F) : F :=
  iotaGB h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

section LayerVars

variable (T : States) (h : ℕ) (w : List F)

end LayerVars

end FieldAlg

/-! ## Checks at `E2` and the first claim -/

/-- The unpacked first claim for `D = 3, S = 8`: committed middle states (`0..6`) plus segment 7's output. -/
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, firstWeightsF lanesPt⟩

end Lvm6.KB

end ScopeLvm6KMultiShape

section ScopeLvm6KTree
-- New for lvm6 (Strike 2B): zero-midstate `TreeOkG` (`D = 24, S = 1`, slots `0..7`) implies WP S's `TreeOkAt`.

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (roundsFrom roundsFrom_succ laneWord keccakF_eq)
open RecursionFast RecursionFast.Keccak

/-! ## Proof helpers -/

theorem roundsFrom_addT (s a b : ℕ) (h : s + a + b ≤ 24) (x : KeccakState) :
    roundsFrom (s + a) b (roundsFrom s a x) = roundsFrom s (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [roundsFrom_succ (by omega), show a + (b + 1) = (a + b) + 1 by omega,
      roundsFrom_succ (by omega), ih (by omega), Nat.add_assoc]

theorem keccakF_eq_roundsFrom24T (a : KeccakState) : keccakF1600 a = roundsFrom 0 24 a := by
  rw [keccakF_eq, show (12 : ℕ) = 0 + 12 by rfl, roundsFrom_addT 0 12 12 (by norm_num)]

theorem inTree_eq_rowIn (k : ℕ) (q : Stack) (x : ℕ) : inTree (k + 1) q x = rowIn k q x := by
  have e0 : wordsAt (k + 1) q x 0 = fun m ↦ slot k q x m := by
    funext j; simp only [wordsAt, slot, Nat.zero_add]
  have e4 : wordsAt (k + 1) q x 4 = fun m ↦ slot k q x (4 + m) := funext fun j ↦ rfl
  rw [inTree, rowIn, Nat.add_sub_cancel, e0, e4]

/-- Row `x`'s output lane is a lane of `keccakF` of its input (zero-midstate `D = 24, S = 1`). -/
theorem outW_eq (k : ℕ) (q : Stack) (x m : ℕ) :
    K.lane (outW (k + 1) q x m) = rowOut k q x m := by
  rw [outW, ← keccakF_eq_roundsFrom24T, Lvm.KSponge.keccakF1600_eq, inTree_eq_rowIn]
  rfl

/-! ## The statements -/

/-- **`TreeOkG` implies WP S's `TreeOkAt`.** -/
theorem treeOkG_treeOkAt : TreeOkGStmt := by
  intro k q h ht
  have hk : 2 ^ (k + 1 - 1) = 2 ^ k := by rw [Nat.add_sub_cancel]
  refine ⟨fun r h1 hr m hm ↦ ?_, fun r hr m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [slot, ht.wl r h1 (hk ▸ hr) m hm, outW_eq]
  · rw [slot, ht.wr r (hk ▸ hr) m hm, outW_eq]
  · rw [slot, zero_add, ht.root m hm]
    rfl

/-- **Tree soundness for `TreeOkG`** (S's `TreeOkAt.sound` after `treeOkG_treeOkAt`). -/
theorem treeOkG_sound {k : ℕ} {q : Stack} {h : Digest} (ht : TreeOkG (k + 1) q h) :
    dataRoot (blocksOfAt k q) = h :=
  TreeOkAt.sound k (treeOkG_treeOkAt k q h ht)

end Lvm6.K

end ScopeLvm6KTree

section ScopeLvm6KBits
-- New for lvm6 K1: the input lanes of the tree rows bit by bit (`nodeLanes`, `itemLanes`): input bit `j`
-- is the constant's bit `j` plus slot bit `j − 8` (the tag byte's shift), so a weighted sum of the
-- input bits is `C^t` plus the slot bits weighted by `w_{64o+z+8}` (BLUEPRINT §2.3 step 6, `pw^P`, `pw^L`).

/-!
# The tree rows' input bits

* `lanesU nw W c`: the uniform form of `nodeLanes` (`nw = 8`) and `itemLanes` (`nw = 4`): lane `ℓ` is
  `W (ℓ−1) >>> 56 ^^^ W ℓ <<< 8` on the words present, xor the constants `c ℓ`;
* `sbit_lanesU`: input bit `j < 1600` is `c`'s bit `j` xor slot bit `j − 8` (`8 ≤ j < 8 + 64·nw`);
* **`wsum_node`**, **`wsum_item`**: `Σ_j w_j·bit_j(In) = C^t + Σ_{o<nw} Σ_z w_{64o+z+8}·bit_z(W o)`.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (sbit)
open Lvm.E2V
open Finset

/-! ## Words, bit by bit -/

theorem wb_shl8 (a : UInt64) {z : ℕ} (hz : z < 64) :
    (a <<< 8).toBitVec.getLsbD z = (decide (8 ≤ z) && a.toBitVec.getLsbD (z - 8)) := by
  simp only [UInt64.toBitVec_shiftLeft]
  by_cases h : z < 8
  · simp [h, hz, show ¬ 8 ≤ z by omega]
  · simp [h, hz, show 8 ≤ z by omega]
    exact (BitVec.getLsbD_eq_getElem (by omega)).symm

theorem wb_shr56 (a : UInt64) {z : ℕ} (hz : z < 64) :
    (a >>> 56).toBitVec.getLsbD z = (decide (z < 8) && a.toBitVec.getLsbD (z + 56)) := by
  simp only [UInt64.toBitVec_shiftRight]
  by_cases h : z < 8
  · simp [h, Nat.add_comm]
  · simp [h]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem wb_xor (a b : UInt64) (z : ℕ) :
    (a ^^^ b).toBitVec.getLsbD z = (a.toBitVec.getLsbD z ^^ b.toBitVec.getLsbD z) := by
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor]

theorem wb_zero (z : ℕ) : (0 : UInt64).toBitVec.getLsbD z = false := by simp

/-! ## The uniform lanes -/

/-- Lane `ℓ` of a tagged, shifted block of `nw` words with constants `c`. -/
def laneU (nw : ℕ) (W : ℕ → UInt64) (c : ℕ → UInt64) (ℓ : ℕ) : UInt64 :=
  (if 1 ≤ ℓ ∧ ℓ ≤ nw then W (ℓ - 1) >>> 56 else 0) ^^^ (if ℓ < nw then W ℓ <<< 8 else 0) ^^^ c ℓ

/-- The parent constants by lane. -/
def cPl (ℓ : ℕ) : UInt64 :=
  if ℓ = 0 then 0x44 else if ℓ = 8 then 0x100 else if ℓ = 16 then 0x8000000000000000 else 0

/-- The leaf constants by lane. -/
def cLl (ℓ : ℕ) : UInt64 :=
  if ℓ = 0 then 0x48 else if ℓ = 4 then 0x100 else if ℓ = 16 then 0x8000000000000000 else 0

theorem lane_nodeLanes (W : ℕ → UInt64) {ℓ : ℕ} (hℓ : ℓ < 25) :
    Keccak.lane (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) ℓ = laneU 8 W cPl ℓ := by
  interval_cases ℓ <;> simp [Lvm6.nodeLanes, Keccak.lane, laneU, cPl] <;> rw [UInt64.xor_comm]

theorem lane_itemLanes (W : ℕ → UInt64) {ℓ : ℕ} (hℓ : ℓ < 25) :
    Keccak.lane (Lvm6.itemLanes W) ℓ = laneU 4 W cLl ℓ := by
  interval_cases ℓ <;> simp [Lvm6.itemLanes, Keccak.lane, laneU, cLl] <;> rw [UInt64.xor_comm]

/-- Slot bit `i` of the words `W`: bit `i mod 64` of word `i / 64`. -/
def wbit (W : ℕ → UInt64) (i : ℕ) : Bool := (W (i / 64)).toBitVec.getLsbD (i % 64)

/-- **An input bit**: the constant's bit, xor slot bit `j − 8` inside the block. -/
theorem sbit_laneU {nw : ℕ} (W : ℕ → UInt64) (c : ℕ → UInt64) {a : KeccakState}
    (ha : ∀ ℓ < 25, Keccak.lane a ℓ = laneU nw W c ℓ) {j : ℕ} (hj : j < 1600) :
    sbit a j = ((c (j / 64)).toBitVec.getLsbD (j % 64) ^^
      (decide (8 ≤ j ∧ j < 8 + 64 * nw) && wbit W (j - 8))) := by
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [sbit, ha _ (by omega), laneU, wb_xor, wb_xor]
  have hA : (if 1 ≤ j / 64 ∧ j / 64 ≤ nw then W (j / 64 - 1) >>> 56 else 0).toBitVec.getLsbD (j % 64) =
      (decide (j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw) && wbit W (j - 8)) := by
    split_ifs with h
    · rw [wb_shr56 _ hz]
      by_cases h8 : j % 64 < 8
      · have e1 : (j - 8) / 64 = j / 64 - 1 := by omega
        have e2 : (j - 8) % 64 = j % 64 + 56 := by omega
        simp [h8, h, wbit, e1, e2]
      · simp [h8]
    · simp only [wb_zero]
      by_cases h' : j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw
      · exact absurd ⟨h'.2.1, h'.2.2⟩ h
      · simp [h']
  have hB : (if j / 64 < nw then W (j / 64) <<< 8 else 0).toBitVec.getLsbD (j % 64) =
      (decide (8 ≤ j % 64 ∧ j / 64 < nw) && wbit W (j - 8)) := by
    split_ifs with h
    · rw [wb_shl8 _ hz]
      by_cases h8 : 8 ≤ j % 64
      · have e1 : (j - 8) / 64 = j / 64 := by omega
        have e2 : (j - 8) % 64 = j % 64 - 8 := by omega
        simp [h8, h, wbit, e1, e2]
      · simp [h8]
    · simp only [wb_zero]
      by_cases h' : 8 ≤ j % 64 ∧ j / 64 < nw
      · exact absurd h'.2 h
      · simp [h']
  rw [hA, hB]
  have hr : (8 ≤ j ∧ j < 8 + 64 * nw) ↔
      ((j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw) ∨ (8 ≤ j % 64 ∧ j / 64 < nw)) := by omega
  by_cases h1 : j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw
  · have h2 : ¬ (8 ≤ j % 64 ∧ j / 64 < nw) := by omega
    simp [h1, h2, hr.2 (Or.inl h1), Bool.xor_comm, Bool.xor_assoc]
  · by_cases h2 : 8 ≤ j % 64 ∧ j / 64 < nw
    · simp [h1, h2, hr.2 (Or.inr h2), Bool.xor_comm]
    · have h3 : ¬ (8 ≤ j ∧ j < 8 + 64 * nw) := fun h ↦ (hr.1 h).elim h1 h2
      simp [h1, h2, h3]

/-! ## The constants' bits -/

theorem bit_0x44 {z : ℕ} (hz : z < 64) :
    ((0x44 : UInt64)).toBitVec.getLsbD z = decide (z = 2 ∨ z = 6) := by
  interval_cases z <;> rfl

theorem bit_0x48 {z : ℕ} (hz : z < 64) :
    ((0x48 : UInt64)).toBitVec.getLsbD z = decide (z = 3 ∨ z = 6) := by
  interval_cases z <;> rfl

theorem bit_0x100 {z : ℕ} (hz : z < 64) : ((0x100 : UInt64)).toBitVec.getLsbD z = decide (z = 8) := by
  interval_cases z <;> rfl

theorem bit_0x80 {z : ℕ} (hz : z < 64) :
    ((0x8000000000000000 : UInt64)).toBitVec.getLsbD z = decide (z = 63) := by
  interval_cases z <;> rfl

theorem cPl_bit {j : ℕ} (hj : j < 1600) :
    (cPl (j / 64)).toBitVec.getLsbD (j % 64) = decide (j ∈ cPbits) := by
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  simp only [cPl, cPbits, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with h0 h8 h16
  · rw [bit_0x44 hz]; congr 1; apply propext; omega
  · rw [bit_0x100 hz]; congr 1; apply propext; omega
  · rw [bit_0x80 hz]; congr 1; apply propext; omega
  · rw [wb_zero]; symm; simp only [decide_eq_false_iff_not]; omega

theorem cLl_bit {j : ℕ} (hj : j < 1600) :
    (cLl (j / 64)).toBitVec.getLsbD (j % 64) = decide (j ∈ cLbits) := by
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  simp only [cLl, cLbits, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with h0 h8 h16
  · rw [bit_0x48 hz]; congr 1; apply propext; omega
  · rw [bit_0x100 hz]; congr 1; apply propext; omega
  · rw [bit_0x80 hz]; congr 1; apply propext; omega
  · rw [wb_zero]; symm; simp only [decide_eq_false_iff_not]; omega

/-! ## Weighted sums of the input bits -/

variable {F : Type} [Field F] [CharP F 2]

/-- `C^t = Σ_j w_j` over the set bits (`cW` over any field). -/
def cW' (w : List F) (bits : List ℕ) : F := (bits.map fun j ↦ w.getD j 0).sum

/-- The constants' share: `Σ_j w_j·[j ∈ bits]` over four distinct bits below 1600. -/
theorem wsum_const (w : List F) {a b c d : ℕ} (hd : [a, b, c, d].Nodup) (ha : a < 1600)
    (hb : b < 1600) (hc : c < 1600) (hd' : d < 1600) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (decide (j ∈ [a, b, c, d])) =
      ([a, b, c, d].map fun j ↦ w.getD j 0).sum := by
  classical
  have e : ∀ j, w.getD j 0 * bitF (decide (j ∈ [a, b, c, d])) =
      if j ∈ [a, b, c, d].toFinset then w.getD j 0 else 0 := by
    intro j
    by_cases h : j ∈ [a, b, c, d]
    · rw [if_pos (List.mem_toFinset.2 h), decide_eq_true h, bitF_true, mul_one]
    · rw [if_neg (fun h' ↦ h (List.mem_toFinset.1 h')), decide_eq_false h, bitF_false, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (fun x hx ↦ by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Finset.mem_range]; omega),
    List.sum_toFinset _ hd]

omit [CharP F 2] in
/-- The slot bits' share: `Σ_j w_j·[8 ≤ j < 8 + 64·nw]·bit(j − 8) = Σ_{o<nw} Σ_z w_{64o+z+8}·bit_z(W o)`. -/
theorem wsum_slots (w : List F) {nw : ℕ} (hnw : 8 + 64 * nw ≤ 1600) (W : ℕ → UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * nw) && wbit W (j - 8)) =
      ∑ o ∈ range nw, ∑ z ∈ range 64, w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z) := by
  obtain ⟨m, hm⟩ : ∃ m, 1600 = 8 + (64 * nw + m) := ⟨1600 - 8 - 64 * nw, by omega⟩
  rw [hm, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range 8, w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * nw) && wbit W (j - 8)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.1 hj
      simp [show ¬ 8 ≤ j by omega]
  have h3 : ∑ j ∈ range m, w.getD (8 + (64 * nw + j)) 0 * bitF (decide (8 ≤ 8 + (64 * nw + j) ∧
      8 + (64 * nw + j) < 8 + 64 * nw) && wbit W (8 + (64 * nw + j) - 8)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h1, h3, zero_add, add_zero, mul_comm 64 nw, sum_range_mulK]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have e1 : (64 * o + z) / 64 = o := by omega
  have e2 : (64 * o + z) % 64 = z := by omega
  have hlt : 64 * o + z < 64 * nw := by
    have := Finset.mem_range.1 ‹o ∈ range nw›; nlinarith
  rw [show 8 + (64 * o + z) = 64 * o + z + 8 by omega]
  simp [wbit, e1, e2, show 64 * o + z + 8 < 8 + nw * 64 by omega]

/-- **The parent rows' input**: `Σ_j w_j·bit_j(nodeLanes) = C^P + Σ_{o<8} Σ_z w_{64o+z+8}·bit_z(W o)`. -/
theorem wsum_node (w : List F) (W : ℕ → UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) j) =
      cW' w cPbits + ∑ o ∈ range 8, ∑ z ∈ range 64,
        w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z) := by
  have e : ∀ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) j) =
      w.getD j 0 * bitF (decide (j ∈ cPbits)) +
        w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * 8) && wbit W (j - 8)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [sbit_laneU W cPl (fun ℓ hℓ ↦ lane_nodeLanes W hℓ) hj', cPl_bit hj', bitF_xor, mul_add]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, wsum_slots w (by norm_num) W, cPbits,
    wsum_const w (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rfl

/-- **The leaf rows' input**: `Σ_j w_j·bit_j(itemLanes) = C^L + Σ_{o<4} Σ_z w_{64o+z+8}·bit_z(W o)`. -/
theorem wsum_item (w : List F) (W : ℕ → UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.itemLanes W) j) =
      cW' w cLbits + ∑ o ∈ range 4, ∑ z ∈ range 64,
        w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z) := by
  have e : ∀ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.itemLanes W) j) =
      w.getD j 0 * bitF (decide (j ∈ cLbits)) +
        w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * 4) && wbit W (j - 8)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [sbit_laneU W cLl (fun ℓ hℓ ↦ lane_itemLanes W hℓ) hj', cLl_bit hj', bitF_xor, mul_add]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, wsum_slots w (by norm_num) W, cLbits,
    wsum_const w (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rfl

end Lvm6.K

end ScopeLvm6KBits

section ScopeLvm6KHead
-- New for lvm6 (Strike 2B-RMFE): zero-midstate `16:1` packed RMFE tree head (`kHead6`, `Shape.tape`,
-- `D = 24, S = 1`) in the doom calculus: lane group `G(3) D(4)` (`5` coordinates), packed first claim,
-- 24 `Shape.tape` RMFE layers.

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS stAt sbit laneWord roundsFrom)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Groups within `εS` (also used by `Lvm6KMultiHead`) -/

theorem errG_zero_one : errG 0 1 = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by simp [errG]

/-- A group of `c` draws with escape `errG 0 1` each, after a `g`-bit grind, fits `εS`. -/
theorem grp_le {c g : ℕ} (h : grpEps 1 c g ≤ epsS) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((c : ℕ) * errG 0 1) + 0 ≤ εS := by
  have := errG_le_εS h
  rw [errG_zero_one]
  rwa [Nat.cast_one, one_mul, errG] at this

theorem εS_lt_one : εS < 1 := by
  rw [εS, epsS_eq]; exact ENNReal.ofReal_lt_one.2 (by unfold epsS; norm_num)

/-- Appending a `0` coordinate restricts a cube sum to its lower half. -/
theorem sum_eqAtF_append_zero {n : ℕ} {p : List E2} (hp : p.length = n) (f : ℕ → E2) :
    ∑ x ∈ range (2 ^ (n + 1)), eqAtF (p ++ [0]) x * f x = ∑ x ∈ range (2 ^ n), eqAtF p x * f x := by
  have hs := col_splitF (h := n) (a := p) (s := [(0 : E2)]) hp f
  simp only [List.length_singleton, pow_one] at hs
  rw [hs, Finset.sum_range_succ, Finset.sum_range_one]
  simp [eqAtF]

/-! ## `Shape.tape` indexing and the first claim -/

theorem stAt_statesOfS_tape (P : ℕ) (I : ℕ → KeccakState) (d z i j : ℕ) :
    stAt (statesOfS Shape.tape P (fun _ x ↦ I x) d) P z i j =
      sbit (roundsFrom 0 (24 - d) (I (i + 16 * z))) j := by
  have h := Nat.mod_add_div z (2 ^ P)
  have e : i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P) = i + 16 * z := by
    calc i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)
        = i + 16 * (z % 2 ^ P + 2 ^ P * (z / 2 ^ P)) := by rw [pow_add]; ring
      _ = i + 16 * z := by rw [h]
  show sbit (roundsFrom (24 * 0) (24 - d)
    (I (i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)))) j = _
  rw [e, Nat.mul_zero]

theorem firstClaimT_shape {P : ℕ} {inst lanesPt output : List E2} (hi : inst.length = P + 5) :
    ClaimShapeF P (firstClaimT inst lanesPt output) := by
  simp only [ClaimShapeF, firstClaimT, eqKernelF_length, List.length_take, List.length_drop, hi]
  refine ⟨by norm_num, by omega, ?_⟩
  rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimT_sum {F : Type} [Field F] [Algebra K F]
    (P : ℕ) (I : ℕ → KeccakState) {inst lanesPt : List F}
    (hi : inst.length = P + 5) (hl : lanesPt.length = 5) (output : List F) :
    claimSumF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P
        (firstClaimT inst lanesPt output).point
        (firstClaimT inst lanesPt output).mu
        (firstClaimT inst lanesPt output).weights =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK (P + 5) inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) := by
  have ht : (inst.take 4).length = 4 := by simp [hi]
  have hd : (inst.drop 4).length = P + 1 := by simp [hi]
  simp only [firstClaimT, claimSumF]
  have hinner : ∀ z ∈ range (2 ^ (P + 1)), ∀ i ∈ range 16,
      (eqKernelF (inst.take 4)).getD i 0 *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
      eqAtF (inst.take 4) i *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I (i + 16 * z))) l) := by
    intro z _ i hi'
    have hi16 : i < 16 := Finset.mem_range.1 hi'
    rw [eqKernelF_getD, ht, ite_eq_left (by omega)]
    refine congrArg (eqAtF (inst.take 4) i * ·) ?_
    have hbit : ∀ j ∈ range 1600,
        (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
        (firstWeightsF lanesPt).getD j 0 *
          bitF (sbit (roundsFrom 0 24 (I (i + 16 * z))) j) := fun j _ ↦ by
      rw [stAt_statesOfS_tape, Nat.sub_zero]
    rw [Finset.sum_congr rfl hbit]
    exact sum_firstWeightsK hl (roundsFrom 0 24 (I (i + 16 * z)))
  have h1 : ∑ z ∈ range (2 ^ (P + 1)), eqAtF (inst.drop 4) z *
      ∑ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF (inst.drop 4) z *
        ∑ i ∈ range 16, eqAtF (inst.take 4) i *
          ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I (i + 16 * z))) l) :=
    Finset.sum_congr rfl fun z hz ↦ congrArg _ (Finset.sum_congr rfl fun i hi' ↦ hinner z hz i hi')
  rw [h1]
  have hcol := col_splitF (h := 4) (a := inst.take 4) (s := inst.drop 4) ht
    (fun x ↦ ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I x)) l))
  rw [List.take_append_drop, hd, show 4 + (P + 1) = P + 5 by omega,
    show (2 : ℕ) ^ 4 = 16 by rfl] at hcol
  rw [← hcol]
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## Single-segment start mismatch table (`25` lanes in a `2^5` cube) -/

/-- All 25 output lanes of `roundsFrom 0 24 (I ·)` match `output` at `inst`. -/
def outClaimsTrue1 {F : Type} [Field F] [Algebra K F] (κ : ℕ) (I : ℕ → KeccakState)
    (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) = output.getD l 0

/-- The 25 lane mismatches, padded to `32` (`2^5`). -/
def startDelta1 {F : Type} [Field F] [Algebra K F] (κ : ℕ) (I : ℕ → KeccakState)
    (inst output : List F) (l : ℕ) : F :=
  if l < 25 then stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) + output.getD l 0 else 0

theorem claims_of_zeroOn1 {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (κ : ℕ) (I : ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDelta1 κ I inst output) [] 5) :
    outClaimsTrue1 κ I inst output := by
  rw [zeroOnF_nil] at hz
  intro l hl
  have h := hz l (by omega)
  rw [startDelta1, if_pos hl] at h
  exact addF_eq_zero_iff.1 h

theorem zeroOn_of_firstT {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (P : ℕ) (I : ℕ → KeccakState) {inst lanesPt output : List F}
    (hi : inst.length = P + 5) (hl : lanesPt.length = 5) (ho : output.length = 25)
    (htrue : ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P (firstClaimT inst lanesPt output)) :
    ZeroOnF (startDelta1 (P + 5) I inst output) lanesPt 5 := by
  rw [zeroOnF_full _ hl]
  rw [ClaimTrueF, firstClaimT_sum P I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  change dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hdot] at htrue
  rw [show 2 ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have hzero : ∑ x ∈ range 7, eqAtF lanesPt (25 + x) * startDelta1 (P + 5) I inst output (25 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [startDelta1, if_neg (by omega), mul_zero]
  rw [hzero, add_zero]
  have hsum : ∑ l ∈ range 25, eqAtF lanesPt l * startDelta1 (P + 5) I inst output l =
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK (P + 5) inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    rw [startDelta1, if_pos (Finset.mem_range.1 hl'), mul_add]
  rw [hsum, ← htrue, CharTwo.add_self_eq_zero]

/-! ## The zero-midstate `16:1` RMFE head in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- What the zero-midstate tree head leaves: `lanes.length = 5`, `ClaimShapeF P`, and doom of
"the claim after 24 layers holds of the inputs `I`". -/
abbrev HeadPost (P : ℕ) (I : β → ℕ → KeccakState) (R : β → Prop)
    (out : TreeHeadOut) (hist : List Ev) : Prop :=
  out.lanes.length = 5 ∧ ClaimShapeF P out.claim ∧
    Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I q x) 24) P out.claim ∧ R q) hist

def kHead6Flat (P : ℕ) (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 0 (23 + 1)) (firstClaimT inst lanes output) >>=
    fun claim ↦
  pure ⟨lanes, claim⟩

theorem kHead6_flat (P : ℕ) (inst output : List E2) :
    kHead6 (P + 5) inst output = kHead6Flat P inst output := by
  have h : List.range 24 = List.range' 0 (23 + 1) := by rw [List.range_eq_range']
  simp only [kHead6, kHead6Flat, h, layers6_eq, Shape.tape_logSteps]

open Classical in
/-- **Zero-midstate `16:1` RMFE head (`kHead6 (P + 5)`, `Shape.tape`)**: from doom of
`outClaimsTrue1 ∧ R` to `HeadPost`. -/
noncomputable def headSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (P : ℕ)
    {inst output : List E2} (hi : inst.length = P + 5) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : errG gC2 2 + T ≤ εS) :
    Spec (kHead6 (P + 5) inst output)
      (Doomed C (fun q ↦ outClaimsTrue1 (P + 5) (I q) inst output ∧ R q))
      (HeadPost (C := C) P I R) εS 0 T :=
  Spec.congr (kHead6_flat P inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDelta1 (P + 5) (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveF δ R 5) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 5 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ ⟨claims_of_zeroOn1 (P + 5) (I q) inst output hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
    ((layersSpec6 (T := T) Shape.tape_ok hst hcard R (fun q _ x ↦ I q x) P hT 23 0 rfl
        (firstClaimT inst lanes output) (firstClaimT_shape hi)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hct, hR⟩ ↦
        ⟨hl.le, zeroOn_of_firstT P (I q) hi hl ho hct, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
    (Spec.ret (Post := HeadPost (C := C) P I R) (⟨lanes, claim⟩ : TreeHeadOut)).mono
      (fun _ hd ↦ ⟨hl, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.K

end ScopeLvm6KHead

section ScopeLvm6VTwA
-- New for lvm6 (WP-V1b): the algebra under the Keccak layer twins. Twins that carry a property of the fast value
-- (`TwinP`), the season-1 layer functions under ring maps (`map_weightedCF`, `map_rcOuterF`, `map_corrGF`,
-- `map_linearTransposeF`, …), the batched weights as an outer product (`batchWF_outer`), the tail's dot product
-- as `weightedRefF` (`dot_weightedRef`), and the claim weights in symbolic form (`WRep`).

/-!
# Algebra for the layer twins

* `TwinP P d p fp`: `TwinF` and `P` on the fast value; `tw_bindG`, `twP_bind`, `twP_pure`, `twin_monoF`.
* Ring maps: `arr_getD_map`, `map_eqKernelF`, `map_eqKernelAF`, `map_outerUGF`, `map_corrGF`, `map_weightedRefF`,
  `map_rcRefF`, `map_weightedCF`, `map_rcOuterF`, `map_linearTransposeF`, `map_powersF`, `map_instWeightsF`.
* `eqKernelAF_toList`, **`dot_weightedRef`** (`dot(eq(lv)[:1600], w) = weightedRefF eqZ eqL w`, `|lv| = 11`),
  **`batchWF_outer`** (`batchWF lv β = outerUGF eqZ (laneWA eqL β)`).
* **`WRep`**: claim weights as an array (`mat`) or as `T(A ⊗ ℓ)` (`tro`); `WRep.dec`, `WRep.rc`, `WRep.dot`,
  `toE2_rc`, `toE2_dot`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## Twins with a property of the fast value -/

/-- `TwinF` together with `P` on the fast value. -/
abbrev TwinP {α β : Type} (P : β → Prop) (d : β → α) (p : VerifierProgram α) (fp : VF β) : Prop :=
  Twin (fun _ b a => d b = a ∧ P b) p fp

theorem tw_bindG {α β α' β' : Type} {d : β → α} {R' : ByteArray → β' → α' → Prop} {p : VerifierProgram α}
    {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'} (hp : TwinF d p fp)
    (hf : ∀ b, Twin R' (f (d b)) (fg b)) : Twin R' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp fun π b a h tr => by subst h; exact hf b π tr

theorem twP_bind {α β α' β' : Type} {P : β → Prop} {d : β → α} {R' : ByteArray → β' → α' → Prop}
    {p : VerifierProgram α} {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'} (hp : TwinP P d p fp)
    (hf : ∀ b, P b → Twin R' (f (d b)) (fg b)) : Twin R' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp fun π b a h tr => by obtain ⟨rfl, hb⟩ := h; exact hf b hb π tr

theorem twP_pure {α β : Type} {P : β → Prop} {d : β → α} {a : α} {b : β} (h : d b = a) (hb : P b) :
    TwinP P d (pure a) (VF.pure b) :=
  twin_ret _ (b := fun _ => b) fun _ => ⟨h, hb⟩

/-- The plain sumcheck, with the number of its challenges. -/
theorem tw_sumcheckL (g count : ℕ) : ∀ (modes : List (Option FE2)) (claim : FE2),
    TwinP (fun r => r.1.length = modes.length) scD
      (sumcheckE2 g (FE2.toE2 claim) count (modes.map (Option.map FE2.toE2))) (fSumcheck g claim count modes)
  | [], _ => twP_pure rfl rfl
  | mode :: modes, claim =>
    tw_bindG (f := fun msg => e2Sample g >>= fun c => sumcheckE2 g (polyEvalF msg c) count
        (modes.map (Option.map FE2.toE2)) >>= fun res => pure (c :: res.1, res.2))
      (tw_roundPoly count claim mode) fun msg =>
      tw_bindG (f := fun c => sumcheckE2 g (polyEvalF (msg.map FE2.toE2) c) count
          (modes.map (Option.map FE2.toE2)) >>= fun res => pure (c :: res.1, res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact twP_bind (tw_sumcheckL g count modes _) fun res hres => twP_pure rfl (by simp [hres])

theorem tw_sumcheckPlainL (g count n : ℕ) (claim : FE2) :
    TwinP (fun r => r.1.length = n) scD (sumcheckE2 g (FE2.toE2 claim) count (List.replicate n none))
      (fSumcheck g claim count (List.replicate n none)) := by
  have h := tw_sumcheckL g count (List.replicate n none) claim
  rw [List.map_replicate, List.length_replicate] at h
  exact h

/-! ## Ring maps -/

section Map

variable {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')

theorem arr_getD_map (a : Array F) (i : ℕ) : (a.map φ).getD i 0 = φ (a.getD i 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp

theorem map_getD_arrMap {α : Type} (a : Array α) (f : α → F) (i : ℕ) :
    φ ((a.map f).getD i 0) = (a.map fun x => φ (f x)).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp

theorem arr_getD_toList (a : Array F) (i : ℕ) : a.getD i 0 = a.toList.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem map_optGetD (o : Option F) : φ (o.getD 0) = (o.map φ).getD 0 := by
  cases o <;> simp

theorem map_foldl {α : Type} (L : List α) (f : F → α → F) (g : F' → α → F') (h : ∀ acc x, φ (f acc x) = g (φ acc) x) :
    ∀ (a : F) (b : F'), φ a = b → φ (L.foldl f a) = L.foldl g b := by
  induction L with
  | nil => intro a b hab; exact hab
  | cons x L ih => intro a b hab; exact ih _ _ (by rw [h, hab])

theorem map_eqKernelF (p : List F) : (eqKernelF p).map φ = eqKernelF (p.map φ) := by
  unfold eqKernelF
  suffices h : ∀ init : List F, (p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).map φ =
      (p.map φ).foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) (init.map φ) by
    rw [h]; simp
  induction p with
  | nil => intro init; rfl
  | cons r p ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    simp [List.map_append, List.map_map, Function.comp_def, map_mul, map_add, map_one]

theorem map_eqKernelAF (p : List F) : (eqKernelAF p).map φ = eqKernelAF (p.map φ) := by
  unfold eqKernelAF
  suffices h : ∀ init : Array F,
      (p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).map φ =
      (p.map φ).foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) (init.map φ) by
    rw [h]; simp
  induction p with
  | nil => intro init; rfl
  | cons r p ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    simp [Array.map_append, Array.map_map, Function.comp_def, map_mul, map_add, map_one]

theorem map_outerUGF (A ℓ : Array F) : (outerUGF A ℓ).map φ = outerUGF (A.map φ) (ℓ.map φ) := by
  simp only [outerUGF, List.map_map, Function.comp_def, map_mul, arr_getD_map]

theorem map_corrGF (A B : Array F) (r : ℕ) : φ (corrGF A B r) = corrGF (A.map φ) (B.map φ) r := by
  simp only [corrGF, map_sumF, List.map_map, Function.comp_def, map_mul, arr_getD_map]

theorem map_weightedRefF (eqZ eqL : Array F) (w : List F) :
    φ (weightedRefF eqZ eqL w) = weightedRefF (eqZ.map φ) (eqL.map φ) (w.map φ) := by
  simp only [weightedRefF, map_sumF, List.map_map, Function.comp_def, map_mul, arr_getD_map,
    array_getD_toArrayF, map_getD]

theorem map_rcRefF (w : List F) (rc : UInt64) : φ (rcRefF w rc) = rcRefF (w.map φ) rc := by
  simp only [rcRefF, map_sumF, List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun z _ => ?_
  split_ifs <;> simp [map_getD, map_optGetD]

theorem map_weightedCF (corr : ℕ → F) (eqL ℓ : Array F) :
    φ (weightedCF corr eqL ℓ) = weightedCF (fun r => φ (corr r)) (eqL.map φ) (ℓ.map φ) := by
  simp only [weightedCF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind]
  refine map_foldl φ _ _ _ (fun acc l => ?_) _ _ (map_zero φ)
  simp only [map_add, map_mul, arr_getD_map, map_getD_arrMap]

theorem map_rcOuterF (A ℓ : Array F) (rc : UInt64) :
    φ (rcOuterF A ℓ rc) = rcOuterF (A.map φ) (ℓ.map φ) rc := by
  simp only [rcOuterF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind]
  refine map_foldl φ _ _ _ (fun acc y => ?_) _ _ ?_
  · simp only [map_add, map_mul, arr_getD_map, map_sumF, List.map_map, Function.comp_def]
  · simp only [map_mul, arr_getD_map, map_sumF, List.map_map, Function.comp_def]

theorem map_linearTransposeF (w : List F) : (linearTransposeF w).map φ = linearTransposeF (w.map φ) := by
  refine List.ext_getElem (by simp [linearTransposeF_length]) fun p h1 h2 => ?_
  have hp : p < 1600 := by simpa [linearTransposeF_length] using h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, ← map_getD, linearTransposeF_getD w hp,
    linearTransposeF_getD _ hp]
  simp only [thetaTF, colLF, gOfF, map_add, map_sum, map_getD]

theorem map_powersFromF (acc base : F) : ∀ n, (powersFromF acc base n).map φ = powersFromF (φ acc) (φ base) n
  | 0 => rfl
  | n + 1 => by simp only [powersFromF, List.map_cons, map_powersFromF _ _ n, map_mul]

theorem map_powersF (base : F) (n : ℕ) : (powersF base n).map φ = powersF (φ base) n := by
  unfold powersF; rw [map_powersFromF, map_one]

theorem map_instWeightsF (s : F) : (instWeightsF s).map φ = instWeightsF (φ s) := by
  simp only [instWeightsF, List.map_map, Function.comp_def, map_sumF, List.map_filterMap]
  refine List.map_congr_left fun e _ => ?_
  congr 1
  refine List.filterMap_congr fun b _ => ?_
  split_ifs <;> simp [map_getD, map_optGetD, ← map_powersF]

theorem map_dotF (a b : List F) : φ (dotF a b) = dotF (a.map φ) (b.map φ) := by
  unfold dotF
  rw [map_foldl_add, map_zero, List.map_zipWith, List.zipWith_map]
  simp only [map_mul]

end Map

/-! ## The tail's dot product and the batched weights -/

section Gen

variable {F : Type} [Field F] [Algebra K F]

theorem eqKernelAF_toList (p : List F) : (eqKernelAF p).toList = eqKernelF p := by
  unfold eqKernelAF eqKernelF
  suffices h : ∀ init : Array F,
      (p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).toList =
      p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init.toList by
    exact h _
  induction p with
  | nil => intro init; rfl
  | cons r p ih => intro init; simp only [List.foldl_cons]; rw [ih]; simp

theorem eqKernelAF_getD (p : List F) (i : ℕ) :
    (eqKernelAF p).getD i 0 = if i < 2 ^ p.length then eqAtF p i else 0 := by
  rw [arr_getD_toList, eqKernelAF_toList, eqKernelF_getD]

/-- `dotF` against any list: the sum over the first list's indices. -/
theorem dotF_getD : ∀ (a b : List F), dotF a b = ∑ j ∈ range a.length, a.getD j 0 * b.getD j 0
  | [], _ => by simp [dotF]
  | x :: a, [] => by simp [dotF]
  | x :: a, y :: b => by
    have h := dotF_getD a b
    unfold dotF at h ⊢
    rw [← sumF, sumF_eq_sum] at h ⊢
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', h]
    simp [add_comm]

theorem eqAtF_split (lv : List F) (hl : lv.length = 11) {l z : ℕ} (hz : z < 64) :
    eqAtF lv (64 * l + z) = eqAtF (lv.take 6) z * eqAtF (lv.drop 6) l := by
  conv_lhs => rw [← List.take_append_drop 6 lv]
  have h6 : (lv.take 6).length = 6 := by simp [hl]
  rw [eqAtF_append, h6, eqAtF_mod (lv.take 6), h6, show (2:ℕ) ^ 6 = 64 from rfl]
  congr 2 <;> omega

theorem getD_take (l : List F) (n i : ℕ) : (l.take n).getD i 0 = if i < n then l.getD i 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp [List.getD_eq_getElem?_getD]

/-- **The tail's dot product** is `weightedRefF` of the two equality kernels (`|lv| = 11`). -/
theorem dot_weightedRef (lv w : List F) (hl : lv.length = 11) :
    dotF ((eqKernelF lv).take 1600) w = weightedRefF (eqKernelAF (lv.take 6)) (eqKernelAF (lv.drop 6)) w := by
  rw [dotF_getD, List.length_take, eqKernelF_length, hl, show min 1600 (2 ^ 11) = 25 * 64 from rfl,
    sum_range_mulB]
  simp only [weightedRefF, sumF_map_range, array_getD_toArrayF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl' => Finset.sum_congr rfl fun z hz => ?_
  have hl' := Finset.mem_range.1 hl'
  have hz := Finset.mem_range.1 hz
  have h6 : (lv.take 6).length = 6 := by simp [hl]
  have h5 : (lv.drop 6).length = 5 := by simp [hl]
  rw [getD_take, eqKernelF_getD, eqKernelAF_getD, eqKernelAF_getD, hl, h6, h5]
  simp only [show (2:ℕ) ^ 11 = 2048 from rfl, show (2:ℕ) ^ 6 = 64 from rfl, show (2:ℕ) ^ 5 = 32 from rfl]
  split_ifs <;> first | omega | (rw [eqAtF_split lv hl hz]; ring)

/-- The lane weights of the batched claim: `eqL[l] + β·(eqL[along l 4] + β·eqL[along l 3])`. -/
def laneWA (eqL : Array F) (beta : F) : Array F :=
  (Array.range 25).map fun l => eqL.getD l 0 + beta * (eqL.getD ((l % 5 + 4) % 5 + 5 * (l / 5)) 0 +
    beta * eqL.getD ((l % 5 + 3) % 5 + 5 * (l / 5)) 0)

theorem laneWA_getD (eqL : Array F) (beta : F) {l : ℕ} (hl : l < 25) :
    (laneWA eqL beta).getD l 0 = eqL.getD l 0 + beta * (eqL.getD ((l % 5 + 4) % 5 + 5 * (l / 5)) 0 +
      beta * eqL.getD ((l % 5 + 3) % 5 + 5 * (l / 5)) 0) := by
  simp [laneWA, Array.getD_eq_getD_getElem?, hl]

/-- **The batched weights are an outer product** (`|lv| = 11`). -/
theorem batchWF_outer (lv : List F) (hl : lv.length = 11) (beta : F) :
    batchWF lv beta = outerUGF (eqKernelAF (lv.take 6)) (laneWA (eqKernelAF (lv.drop 6)) beta) := by
  unfold batchWF outerUGF
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by simpa [keccakBits] using hj
  try dsimp only
  rw [laneWA_getD _ _ (by omega)]
  have h6 : (lv.take 6).length = 6 := by simp [hl]
  have h5 : (lv.drop 6).length = 5 := by simp [hl]
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hA : ∀ k, Lvm.keccakAlong j k = 64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64 :=
    fun k => rfl
  have hj' : eqAtF lv j = eqAtF (lv.take 6) (j % 64) * eqAtF (lv.drop 6) (j / 64) := by
    have := eqAtF_split lv hl (l := j / 64) hz
    rwa [Nat.div_add_mod] at this
  rw [hA 4, hA 3]
  simp only [eqKernelF_getD, eqKernelAF_getD, hl, h6, h5, show (2:ℕ) ^ 11 = 2048 from rfl,
    show (2:ℕ) ^ 6 = 64 from rfl, show (2:ℕ) ^ 5 = 32 from rfl]
  rw [eqAtF_split lv hl hz, eqAtF_split lv hl hz, hj']
  split_ifs <;> first | omega | ring

end Gen

/-! ## Claim weights in symbolic form -/

/-- `K → FE2` through the words. -/
instance instAlgKFE2 : Algebra K FE2 := (FE2.ofKRingHom.comp FK.ringEquivBF64.symm.toRingHom).toAlgebra

/-- The weights of a fast claim: an array, or `T(A ⊗ ℓ)` with `A = eq(pA)`, `|pA| = 6` (after a layer). -/
inductive WRep where
  | mat (w : Array FE2)
  | tro (pA : List FE2) (A ℓ : Array FE2) (hp : pA.length = 6) (hA : A = eqKernelAF pA)

/-- Their value in `E2`. -/
def WRep.dec : WRep → List E2
  | .mat w => w.toList.map FE2.toE2
  | .tro _ A ℓ _ _ => linearTransposeF (outerUGF (A.map FE2.toE2) (ℓ.map FE2.toE2))

/-- `rcRefF` of the weights. -/
def WRep.rc : WRep → UInt64 → FE2
  | .mat w, rc => rcRefF w.toList rc
  | .tro _ A ℓ _ _, rc => rcOuterF A ℓ rc

/-- `weightedRefF eqZ eqL` of the weights, `eqZ = eq(q)`: the correlations by season 1's automaton. -/
def WRep.dot : WRep → List FE2 → Array FE2 → Array FE2 → FE2
  | .mat w, _, eqZ, eqL => weightedRefF eqZ eqL w.toList
  | .tro pA _ ℓ _ _, q, _, eqL => weightedCF (corrAF (corrTabF q pA)) eqL ℓ

theorem toE2_rc (W : WRep) (rc : UInt64) : FE2.toE2 (W.rc rc) = rcRefF W.dec rc := by
  cases W with
  | mat w => exact map_rcRefF tE w.toList rc
  | tro pA A ℓ hp hA =>
    show tE (rcOuterF A ℓ rc) = _
    rw [map_rcOuterF, rcOuterF_eq]
    rfl

theorem toE2_dot (W : WRep) (q : List FE2) (hq : q.length = 6) (eqL : Array FE2) :
    FE2.toE2 (W.dot q (eqKernelAF q) eqL) =
      weightedRefF ((eqKernelAF q).map FE2.toE2) (eqL.map FE2.toE2) W.dec := by
  cases W with
  | mat w => exact map_weightedRefF tE _ eqL w.toList
  | tro pA A ℓ hp hA =>
    have e : weightedCF (corrAF (corrTabF q pA)) eqL ℓ = weightedCF (corrGF A (eqKernelAF q)) eqL ℓ := by
      rw [hA]
      congr 1
      funext r
      exact corrAF_eq q pA hq hp r
    show tE (weightedCF (corrAF (corrTabF q pA)) eqL ℓ) = _
    rw [e, map_weightedCF]
    simp only [map_corrGF]
    exact weightedCF_eq _ _ _ _

/-- The first six coordinates, padded with zeros (always six). -/
def z6 (l : List FE2) : List FE2 := (l ++ List.replicate 6 0).take 6

theorem z6_length (l : List FE2) : (z6 l).length = 6 := by simp [z6]

theorem z6_eq {l : List FE2} (h : 6 ≤ l.length) : z6 l = l.take 6 := List.take_append_of_le_length h

end Lvm6.V

end ScopeLvm6VTwA

section ScopeLvm6FLA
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
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] <;> rfl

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
  simp only [chA_getD] <;> rfl

/-- `wordCB` on `slotWordA`. -/
def wordCA (A : AC) (C : SC) (F : FL) (b : ℕ) (τ : Ty) (n s jf m : ℕ) : ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => slotWordA A C F b τ s jf m

theorem wordCA_eq (C : SC) (F : FL) (b : ℕ) (τ : Ty) (n s jf m : ℕ) :
    wordCA (AC.of F) C F b τ n s jf m = wordCB C F b τ n s jf m := by
  unfold wordCA wordCB
  simp only [slotWordA_eq] <;> rfl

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
  simp only [wordCA_eq] <;> rfl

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
  simp only [wordCA_eq, wordKFA_eq] <;> rfl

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
  simp only [wordKFA_eq, wordE3A_eq] <;> rfl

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
  simp only [cellEntsFA_eq, slotRA_eq] <;> rfl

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
  simp only [cellEntsFA_eq, rowEntsA_eq, slotRA_eq] <;> rfl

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
  simp only [cellEntsFA_eq, auxA_getD, slotRA_eq] <;> rfl

end Lvm.Typed.K

end ScopeLvm6FLA

section ScopeLvm6KMultiLayer
-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B. Purely Shape-B-local twin of `Lvm6KLayer` for `ClaimShapeB` (`point.length = h + 3`),
-- 3 layers, and zero RMFE packing.

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

/-- Unpacked normalized multi-segment layer tail: `t`, the final check (`κ = 1`), `β`, next claim. -/
def layerTailB (claim : KClaim E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    linearTransposeF (batchWF lv.1 beta)⟩

/-- One unpacked normalized multi-segment (`D = 3, S = 8`, `packBits = 0`) layer at `h` instance bits. -/
def layer6Multi (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailB claim vp.2 lv

/-- The multi-segment layers `steps`, in order. -/
def layers6Multi (h : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6Multi h step claim >>= fun c ↦ layers6Multi h steps c

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

end Lvm6.KB

end ScopeLvm6KMultiLayer
