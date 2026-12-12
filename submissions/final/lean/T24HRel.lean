/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the Hotwire lookup's
  relation and its algebra at T24 (`Lvm6.PhBTab.T24H`, a substitution twin of PR #78's `Lvm6PhBHotLay` entries part
  and `Lvm6PhBHotRel`).

  What changes at T24 (everything else is PR #78's, reused by name resolution from `Lvm6.PhBTab`):
  * the seed blocks: `seedBlocks24` (101 blocks, as the parent's count; different blocks);
  * the read words: cap read `k`'s address and value words are the T24 instance's own table words, relocated to copy
    `t` (`relW24`) and aligned down to the read's height (`addrK Ti t k`, `valK Ti t k`); the R11 fast verifier reads
    the same words (`hotReadsVA24 Ti`);
  * the read tables' heights and placement are the parent's (`capTaus24_eq`, `hotReads24_eq`).

  Model-assisted (claude-opus-5-5); human-directed. Every proof below is PR #78's, with the T24 names substituted,
  except `PtrB`'s statement and `ptrB_of_cells`' bound lines (the aligned-down words' bound `addrK_le'`).
-/
import T24BFollow
import G3PSchedule

set_option autoImplicit false

namespace Lvm6.PhBTab.T24H

open Lvm LeanVM.Parameters Lvm.E2V Lvm6.Node.Mb Lvm6.NodeB Finset
open LeanVM.Protocol (Column)
open LeanVM.Protocol.Hotwire
open Lvm6.Ty (TInst6)
open Lvm6.Node.T24 (seedBlocks24 capTaus24 checkedPlan24)
open Lvm6.V.T24B (relW24 capAV24 hotReads24 readsOf24 placeReads24 readOrder24 vB24)

/-! ## T24's tables against the parent's -/

/-- T24's cap reads have the parent's heights (R11: same opens' chunking). -/
theorem capTaus24_eq : capTaus24 = capTaus6 := by
  exact checkedPlan24.2.2.1.2

theorem placeReads24_eq (t : ℕ) : ∀ (ks : List ℕ) (u : ℕ), placeReads24 t ks u = placeReads t ks u
  | [], _ => rfl
  | k :: ks, u => by
    simp only [placeReads24, placeReads, capTaus24_eq, placeReads24_eq t ks]

/-- **T24's read tables are the parent's** (same heights, same placement). -/
theorem hotReads24_eq : hotReads24 = hotReads := by
  have ho : readOrder24 = readOrder := by unfold readOrder24 readOrder; rw [capTaus24_eq]
  unfold hotReads24 hotReads readsOf24 readsOf
  rw [ho, placeReads24_eq, placeReads24_eq]

theorem seedBlocks24_length : seedBlocks24.length = 101 := by
  exact checkedPlan24.2.2.1.1

theorem seedBlocks24_lt : ∀ b ∈ seedBlocks24, b < 2 ^ 14 := by
  exact fun b hb => of_decide_eq_true (List.all_eq_true.mp checkedPlan24.2.2.2.2.2.1 b hb)

theorem hotRead_τ_eq {r : HotRead} (hr : r ∈ hotReads) : r.τ = capTaus6.getD r.k 0 := by
  have h : hotReads.all (fun r ↦ r.τ == capTaus6.getD r.k 0) = true := by decide +kernel
  simpa using List.all_eq_true.mp h r hr

attribute [local irreducible] seedBlocks24 capTaus6 capRegs6

/-! ## The T24 read words -/

theorem relW24_lt {t y : ℕ} (ht : t < 2) : relW24 t y < 2 ^ 23 := by
  unfold relW24
  cases h : vB24 t y with
  | none => simp
  | some i => exact Lvm6.NodeB.R11F.vB24_lt ht h

/-- An aligned-down word and its block stay below `2^23`. -/
theorem blk_add_le {τ w : ℕ} (hτ : τ ≤ 23) (hw : w < 2 ^ 23) : 2 ^ τ * (w / 2 ^ τ) + 2 ^ τ ≤ 2 ^ 23 := by
  obtain ⟨m, hm⟩ : 2 ^ τ ∣ 2 ^ 23 := Nat.pow_dvd_pow 2 hτ
  have hpos : 0 < 2 ^ τ := by positivity
  have h1 : w / 2 ^ τ < m := by
    rw [Nat.div_lt_iff_lt_mul hpos]; rw [hm] at hw; linarith [mul_comm (2 ^ τ) m]
  calc 2 ^ τ * (w / 2 ^ τ) + 2 ^ τ = 2 ^ τ * (w / 2 ^ τ + 1) := by ring
    _ ≤ 2 ^ τ * m := Nat.mul_le_mul_left _ h1
    _ = 2 ^ 23 := hm.symm

/-- **Cap read `k`'s address block of copy `t` at T24**: the instance's address word, relocated, aligned down. -/
def addrK (Ti : TInst6) (t k : ℕ) : ℕ := 2 ^ capTaus6.getD k 0 * (relW24 t (capAV24 Ti k).1 / 2 ^ capTaus6.getD k 0)

/-- **Cap read `k`'s value block of copy `t` at T24.** -/
def valK (Ti : TInst6) (t k : ℕ) : ℕ := 2 ^ capTaus6.getD k 0 * (relW24 t (capAV24 Ti k).2 / 2 ^ capTaus6.getD k 0)

theorem addrK_le' (Ti : TInst6) {t k : ℕ} (ht : t < 2) (hk : k < capTaus6.length) :
    addrK Ti t k + 2 ^ capTaus6[k] ≤ 2 ^ 23 := by
  have hgk : capTaus6.getD k 0 = capTaus6[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hτ6 : capTaus6[k] ≤ 6 := mbStatic6.τle _ (List.getElem_mem hk)
  unfold addrK; rw [hgk]; exact blk_add_le (by omega) (relW24_lt ht)

theorem valK_le' (Ti : TInst6) {t k : ℕ} (ht : t < 2) (hk : k < capTaus6.length) :
    valK Ti t k + 2 ^ capTaus6[k] ≤ 2 ^ 23 := by
  have hgk : capTaus6.getD k 0 = capTaus6[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hτ6 : capTaus6[k] ≤ 6 := mbStatic6.τle _ (List.getElem_mem hk)
  unfold valK; rw [hgk]; exact blk_add_le (by omega) (relW24_lt ht)

/-! ## The entries at T24 (PR #78 `Lvm6PhBHotLay`'s, `seedBlocks24`) -/

/-- Entry `j`'s value word on the B stack when `j = t·2^11 + 16·blk + x` is a seeded entry (`t < 2`,
`blk < 101`): copy `t`'s stream cell `16·seedBlocks24[blk] + x`; `none` otherwise. -/
def entryWord (j : ℕ) : Option ℕ :=
  let t := j / 2 ^ copyLog; let blk := j % 2 ^ copyLog / 2 ^ mbBlk6; let x := j % 2 ^ mbBlk6
  if t < 2 ∧ blk < seedBlocks24.length then some (soB t + 2 ^ mbBlk6 * seedBlocks24.getD blk 0 + x) else none

/-- Entry `j`'s fixed address: `g^(sb + 16·seedBlocks24[blk] + x)` on a seeded entry (the seed table's fixed column,
`InArr.tab` at `seedArr6 P6`), `0` otherwise. -/
def idxOf (j : ℕ) : FK :=
  if (entryWord j).isSome then
    FK.x ^ (Lvm6.Node.Dep.sbC + 2 ^ mbBlk6 * seedBlocks24.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 + j % 2 ^ mbBlk6)
  else 0

/-- Entry `j`'s separator: its copy's on a seeded entry, `0` otherwise. -/
def sepE (j : ℕ) : FK := if (entryWord j).isSome then sepOf (j / 2 ^ copyLog) else 0

/-- **The seeded entries**: in each copy's half, the first `16·101 = 1,616` entries (`2·1,616 = 3,232` in all). -/
theorem entryWord_isSome {j : ℕ} (hj : j < 2 ^ hotW) :
    (entryWord j).isSome ↔ j % 2 ^ copyLog < 2 ^ mbBlk6 * seedBlocks24.length := by
  have ht : j / 2 ^ copyLog < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [hotW, copyLog] using hj
  unfold entryWord
  generalize seedBlocks24 = seeds
  rw [mul_comm (2 ^ mbBlk6), ← Nat.div_lt_iff_lt_mul (by positivity)]
  simp [ht]

/-- The entry padding rows point at is not seeded (so its triple is `(0, 0, 0)`). -/
theorem entryWord_jPad : entryWord jPad = none :=
  Option.not_isSome_iff_eq_none.mp <| (entryWord_isSome (by decide)).not.mpr <| by
    rw [seedBlocks24_length]; decide


/-! ## The relation at T24 (PR #78 `Lvm6PhBHotRel`) -/

/-- **`PtrB` at T24: copy `t`'s read rows read copy `t`'s seeded cells.** As PR #78's, with the T24 instance's read
words (`addrK`, `valK`) and seed blocks. -/
def PtrB (Ti : TInst6) (q : Column 23 × Column 18) : Prop :=
  ∀ t < 2, ∀ k (hk : k < capTaus6.length), ∀ x < 2 ^ capTaus6[k],
    ∃ i, ∃ _ : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
      Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false (addrK Ti t k + x) =
          FK.toBF64 (FK.x ^ (Lvm6.Node.Dep.sbC + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
        Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false (valK Ti t k + x) =
          Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false (soB t + 2 ^ mbBlk6 * seedBlocks24[i] + x')

/-- A row's `(v, a, s)`: the value and address cells of the read table holding row `u` (its first one in
`hotReads`), as field values, and the table's separator; `(0, 0, 0)` on a row of no table (padding). -/
def rowVAS (Ti : TInst6) (q : Lvm6.Stack) (u : ℕ) : E2 × E2 × E2 :=
  match hotReads.find? (fun r ↦ decide (r.u0 ≤ u ∧ u < r.u0 + 2 ^ r.τ)) with
  | some r => (algebraMap K E2 (q ((valK Ti r.t r.k) + (u - r.u0))), algebraMap K E2 (q ((addrK Ti r.t r.k) + (u - r.u0))),
      Lvm6.Mb.kG r.sep)
  | none => (0, 0, 0)

/-- An entry's `(M, idx, sep)`: on a seeded entry, its stream cell as a field value, its address `g^cell` and its
copy's separator; `(0, 0, 0)` past the seeds. -/
def entMIS (q : Lvm6.Stack) (j : ℕ) : E2 × E2 × E2 :=
  match entryWord j with
  | some w => (algebraMap K E2 (q w), Lvm6.Mb.kG (idxOf j), Lvm6.Mb.kG (sepE j))
  | none => (0, 0, 0)

/-- **The lookup relation**: every row `u < 2^12` (padding included) has its four chunks one-hot at the chunks of
some entry `j < 2^12`, and its triple `(v, a, s)` is that entry's `(M, idx, sep)`. -/
def LookupRelB (Ti : TInst6) (q : Lvm6.Stack) : Prop :=
  ∀ u < 2 ^ hotM, ∃ j < 2 ^ hotW,
    (∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u i v = if v = chunkOf j i then 1 else 0) ∧ rowVAS Ti q u = entMIS q j

/-- **A read table's row reads its table's cells** (the tables are disjoint, so the first table holding the row is
this one). -/
theorem rowVAS_read (Ti : TInst6) (q : Lvm6.Stack) {r : HotRead} (hr : r ∈ hotReads) {x : ℕ} (hx : x < 2 ^ r.τ) :
    rowVAS Ti q (r.u0 + x) =
      (algebraMap K E2 (q ((valK Ti r.t r.k) + x)), algebraMap K E2 (q ((addrK Ti r.t r.k) + x)), Lvm6.Mb.kG r.sep) := by
  have hf : hotReads.find? (fun r' ↦ decide (r'.u0 ≤ r.u0 + x ∧ r.u0 + x < r'.u0 + 2 ^ r'.τ)) = some r := by
    refine find?_eq_of_pairwise (R := fun a b ↦ a.u0 + 2 ^ a.τ ≤ b.u0) (fun a b hab ha hb ↦ ?_)
      hotReads_placed.2 hr (by simp only [decide_eq_true_eq]; omega)
    simp only [decide_eq_true_eq] at ha hb
    omega
  rw [rowVAS, hf]; dsimp only; rw [Nat.add_sub_cancel_left]

/-- **The rows' sum by read tables**: a weighted sum of a function of the rows' triples over the row space is the sum
over the read tables of their rows' terms (the tables are disjoint, and rows of no table have the triple
`(0, 0, 0)`, where `g` vanishes). -/
theorem sum_rowVAS (Ti : TInst6) (q : Lvm6.Stack) (f : ℕ → E2) (g : E2 × E2 × E2 → E2) (hg : g (0, 0, 0) = 0) :
    ∑ u ∈ range (2 ^ hotM), f u * g (rowVAS Ti q u) =
      (hotReads.map fun r ↦ ∑ x ∈ range (2 ^ r.τ), f (r.u0 + x) *
        g (algebraMap K E2 (q ((valK Ti r.t r.k) + x)), algebraMap K E2 (q ((addrK Ti r.t r.k) + x)), Lvm6.Mb.kG r.sep)).sum := by
  set G : HotRead → ℕ → E2 := fun r x ↦ f (r.u0 + x) *
    g (algebraMap K E2 (q ((valK Ti r.t r.k) + x)), algebraMap K E2 (q ((addrK Ti r.t r.k) + x)), Lvm6.Mb.kG r.sep) with hG
  have hrow : ∀ u, f u * g (rowVAS Ti q u) = (hotReads.map fun r ↦
      if decide (r.u0 ≤ u ∧ u < r.u0 + 2 ^ r.τ) = true then G r (u - r.u0) else 0).sum := fun u ↦ by
    rw [sum_ite_eq_find? (R := fun a b ↦ a.u0 + 2 ^ a.τ ≤ b.u0) (fun r ↦ G r (u - r.u0))
      (fun a b hab ha hb ↦ by simp only [decide_eq_true_eq] at ha hb; omega) hotReads_placed.2]
    rw [rowVAS]
    split
    · rename_i r hf
      rw [hf, Option.elim_some]
      have hI := List.find?_some hf
      simp only [decide_eq_true_eq] at hI
      rw [hG]; dsimp only; rw [Nat.add_sub_cancel' hI.1]
    · rename_i hf
      rw [hf, Option.elim_none, hg, mul_zero]
  rw [sum_congr rfl fun u _ ↦ hrow u, sum_list_map_comm]
  exact congrArg List.sum (List.map_congr_left fun r hr ↦ sum_rows_table hr (hotRead_t_lt hr) (G r))

/-- **`LookupRelB Ti ⇒ PtrB Ti`**, for any pair whose `C_main` is the stack below `2^23`. A copy-`t` read row's
separator `sepOf t` is nonzero, so its entry is seeded, and of copy `t` (`g³ ≠ g⁵`); the entry's address and value
are then the seed cell's. -/
theorem ptrB_of_cells (Ti : TInst6) (Q : Lvm6.Stack) (p : Column 23 × Column 18)
    (hp : ∀ w < 2 ^ 23, Lvm6.Mb.comCellG ⟨23, 18⟩ p.1 p.2 false w = Q w) (h : LookupRelB Ti Q) : PtrB Ti p := by
  intro t ht k hk x hx
  obtain ⟨r, hr, hrk, hrt, hrτ⟩ := exists_hotRead ht hk
  have hxr : x < 2 ^ r.τ := hrτ ▸ hx
  obtain ⟨j, hj, -, hvas⟩ := h _ (hotRead_lt hr (hrt ▸ ht) hxr)
  rw [rowVAS_read Ti Q hr hxr] at hvas
  have hal1 : addrK Ti t k + 2 ^ capTaus6[k] ≤ 2 ^ 23 := addrK_le' Ti ht hk
  have hal2 : valK Ti t k + 2 ^ capTaus6[k] ≤ 2 ^ 23 := valK_le' Ti ht hk
  have hadd : (addrK Ti r.t r.k) = addrK Ti t k := by rw [hrt, hrk]
  have hval : (valK Ti r.t r.k) = valK Ti t k := by rw [hrt, hrk]
  have hsep : r.sep = sepOf t := by rw [HotRead.sep, hrt]
  rw [hadd, hval, hsep] at hvas
  unfold entMIS at hvas
  have hc : j / 2 ^ copyLog < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [hotW, copyLog] using hj
  cases hw : entryWord j with
  | none =>
    rw [hw] at hvas
    exact absurd (kG_injective ((Prod.mk.inj (Prod.mk.inj hvas).2).2.trans Lvm6.Ty.kG_zero.symm)) (sepOf_ne_zero t)
  | some w =>
    rw [hw] at hvas
    simp only [Prod.mk.injEq] at hvas
    obtain ⟨hv, ha, hs⟩ := hvas
    have hsome : (entryWord j).isSome := by rw [hw]; rfl
    rw [sepE, ite_eq_left hsome] at hs
    have htj : t = j / 2 ^ copyLog := sepOf_inj ht hc (kG_injective hs)
    have hblk : j % 2 ^ copyLog / 2 ^ mbBlk6 < seedBlocks24.length :=
      Nat.div_lt_of_lt_mul ((entryWord_isSome hj).mp hsome)
    have hwv : w = soB t + 2 ^ mbBlk6 * seedBlocks24[j % 2 ^ copyLog / 2 ^ mbBlk6] + j % 2 ^ mbBlk6 := by
      simp only [entryWord] at hw; rw [ite_eq_left ⟨hc, hblk⟩] at hw
      rw [← Option.some.inj hw, htj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblk, Option.getD_some]
    rw [idxOf, ite_eq_left hsome] at ha
    refine ⟨j % 2 ^ copyLog / 2 ^ mbBlk6, hblk, j % 2 ^ mbBlk6, Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [hp _ (by omega), one_mul]
      rw [Lvm6.Mb.kG_eq] at ha
      rw [(algebraMap K E2).injective ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblk, Option.getD_some]
    · have hq := seedBlocks24_lt _ (List.getElem_mem hblk)
      have hx' := Nat.mod_lt j (show 0 < 2 ^ mbBlk6 by positivity)
      rw [hp _ (by omega), hp _ (by have := soB_le t; simp only [mbBlk6] at hx' hq ⊢; omega),
        (algebraMap K E2).injective hv, hwv]

/-- **`LookupRelB Ti ⇒ PtrB Ti`** on a B stack's pair (`toPairB q`). -/
theorem ptrB_of_lookup (Ti : TInst6) (q : Lvm6.Stack) (h : LookupRelB Ti q) : PtrB Ti (Ty.colOf 23 q, Ty.colOf 18 fun _ ↦ 0) :=
  ptrB_of_cells Ti q _ (fun _ hw ↦ comCellG_pair q hw) h

/-- An entry's batched triple `M + γ_h·idx + γ₂·sep`. -/
def entGamma (q : Lvm6.Stack) (γh γ2 : E2) (j : ℕ) : E2 :=
  (entMIS q j).1 + γh * (entMIS q j).2.1 + γ2 * (entMIS q j).2.2

/-- A row's batched triple `v + γ_h·a + γ₂·s`. -/
def rowGamma (Ti : TInst6) (q : Lvm6.Stack) (γh γ2 : E2) (u : ℕ) : E2 :=
  (rowVAS Ti q u).1 + γh * (rowVAS Ti q u).2.1 + γ2 * (rowVAS Ti q u).2.2

/-- `M_γ(X) = M(X) + γ_h·idx(X) + γ₂·sep(X)` of a candidate: the entries' batched triples at an index point. -/
def mGamma (q : Lvm6.Stack) (γh γ2 : E2) (X : List E2) : E2 :=
  ∑ j ∈ range (2 ^ hotW), eqAtF X j * entGamma q γh γ2 j

/-- **The hot term of the wiring summand** at a wiring point `y` (22 coordinates):
`ρ·sel(y)·acc_q(τ, y_lo)·M_γ(y_lo)`, `y_lo` the first 12. -/
def hotTerm (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) (y : List E2) : E2 :=
  ρ * selHi y * hotAcc q τ (y.take hotW) * mGamma q γh γ2 (y.take hotW)

/-- **The read-sum deficit**: `Σ_u eq(τ, u)·(v + γ_h a + γ₂ s)(u) + Σ_j acc_q(τ, j)·M_γ(j)` (`+` is `−`): the read
sum minus the index side's sum over the entries' cube. `0` under `LookupRelB Ti` (`readSum_true Ti`). -/
def readSumDef (Ti : TInst6) (q : Lvm6.Stack) (τ : List E2) (γh γ2 : E2) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF τ u * rowGamma Ti q γh γ2 u +
    ∑ j ∈ range (2 ^ hotW), hotAcc q τ (bitsF j hotW) * mGamma q γh γ2 (bitsF j hotW)

/-- `M_γ` at a cube point is the entry's batched triple. -/
theorem mGamma_bitsF (q : Lvm6.Stack) (γh γ2 : E2) {j : ℕ} (hj : j < 2 ^ hotW) :
    mGamma q γh γ2 (bitsF j hotW) = entGamma q γh γ2 j :=
  sum_eqAtF_bitsF hj _

/-- **The read-sum deficit row by row**: `Σ_u eq(τ, u)·(row_γ(u) + Σ_j [u's pointer read at j]·M_γ(j))`. -/
theorem readSumDef_eq (Ti : TInst6) (q : Lvm6.Stack) (τ : List E2) (γh γ2 : E2) :
    readSumDef Ti q τ γh γ2 = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * (rowGamma Ti q γh γ2 u +
      ∑ j ∈ range (2 ^ hotW), (∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i)) * entGamma q γh γ2 j) := by
  have e : ∑ j ∈ range (2 ^ hotW), hotAcc q τ (bitsF j hotW) * mGamma q γh γ2 (bitsF j hotW) =
      ∑ u ∈ range (2 ^ hotM), eqAtF τ u *
        ∑ j ∈ range (2 ^ hotW), (∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i)) * entGamma q γh γ2 j := by
    rw [sum_congr rfl fun j hj ↦ by rw [mGamma_bitsF q γh γ2 (mem_range.mp hj)]]
    simp only [hotAcc, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [readSumDef, e, ← sum_add_distrib]
  simp only [mul_add]

/-- **Completeness of the read sum**: under `LookupRelB Ti` the read-sum deficit is `0` at every point. -/
theorem readSum_true (Ti : TInst6) (q : Lvm6.Stack) (h : LookupRelB Ti q) (τ : List E2) (γh γ2 : E2) :
    readSumDef Ti q τ γh γ2 = 0 := by
  rw [readSumDef_eq Ti]
  refine sum_eq_zero fun u hu ↦ ?_
  obtain ⟨j0, hj0, hoh, hvas⟩ := h u (mem_range.mp hu)
  rw [sum_prod_chunkE_oneHot q hj0 hoh, show rowGamma Ti q γh γ2 u = entGamma q γh γ2 j0 by rw [rowGamma, entGamma, hvas],
    CharTwo.add_self_eq_zero, mul_zero]

/-- The hot term at a cube point of the 22 wiring variables: the index side's term at `y_lo` when `y_hi = 0`,
`0` otherwise. -/
theorem hotTerm_bitsF (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) {u : ℕ} (hu : u < 2 ^ (Lvm.Typed.yVars + 1)) :
    hotTerm q τ γh γ2 ρ (bitsF u (Lvm.Typed.yVars + 1)) =
      if u < 2 ^ hotW then ρ * (hotAcc q τ (bitsF u hotW) * mGamma q γh γ2 (bitsF u hotW)) else 0 := by
  rw [hotTerm, selHi, Lvm6.Mb.bitsF_take u _ hotW (by decide), Lvm6.Mb.bitsF_drop u _ hotW (by decide),
    prod_one_add_bitsF]
  have e : u / 2 ^ hotW % 2 ^ (Lvm.Typed.yVars + 1 - hotW) = 0 ↔ u < 2 ^ hotW := by
    simp only [hotW, Lvm.Typed.yVars] at hu ⊢; omega
  by_cases h : u < 2 ^ hotW
  · rw [ite_eq_left (e.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (mt e.mp h), ite_eq_right h]; ring

/-- **The hot term's cube sum** over the 22 wiring variables is `ρ·Σ_j acc_q(τ, j)·M_γ(j)`: the selector keeps the
points with `y_hi = 0`. -/
theorem hot_nil (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) :
    Lvm.E2T.tCubeSumF (Lvm.Typed.yVars + 1) (hotTerm q τ γh γ2 ρ) [] =
      ρ * ∑ j ∈ range (2 ^ hotW), hotAcc q τ (bitsF j hotW) * mGamma q γh γ2 (bitsF j hotW) := by
  rw [Lvm.E2T.tCubeSumF_nil, sum_congr rfl fun u hu ↦ hotTerm_bitsF q τ γh γ2 ρ (mem_range.mp hu),
    show 2 ^ (Lvm.Typed.yVars + 1) = 2 ^ hotW + (2 ^ (Lvm.Typed.yVars + 1) - 2 ^ hotW) by decide, sum_range_add,
    mul_sum]
  simp only [show ∀ x : ℕ, ¬ (2 ^ hotW + x < 2 ^ hotW) from fun x ↦ by omega, ↓reduceIte, sum_const_zero,
    add_zero]
  exact sum_congr rfl fun j hj ↦ ite_eq_left (mem_range.mp hj)

/-- **Case (b), one-hot rows with a wrong triple**: the read-sum deficit is the evaluation of a polynomial of degree
`≤ 13` in `(τ, γ_h, γ₂)` (`Σ_u eq(τ, u)·(a₁(u) + γ_h·a₂(u) + γ₂·a₃(u))`), nonzero when row `u0` is one-hot at `j0` and
its triple is not `j0`'s (then `a(u0)` is the triples' difference). -/
theorem link_poly_read (Ti : TInst6) (q : Lvm6.Stack) {u0 j0 : ℕ} (hu0 : u0 < 2 ^ hotM) (hj0 : j0 < 2 ^ hotW)
    (hoh : ∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u0 i v = if v = chunkOf j0 i then 1 else 0)
    (hne : rowVAS Ti q u0 ≠ entMIS q j0) :
    ∃ P : MvPolynomial (Fin (hotM + 2)) E2, P ≠ 0 ∧ P.totalDegree ≤ hotM + 1 ∧
      ∀ y : Fin (hotM + 2) → E2, MvPolynomial.eval y P =
        readSumDef Ti q ((List.ofFn y).take hotM) (y ⟨hotM, by omega⟩) (y ⟨hotM + 1, by omega⟩) := by
  classical
  set pj : ℕ → ℕ → E2 := fun u j ↦ ∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i) with hpj
  set a1 : ℕ → E2 := fun u ↦ (rowVAS Ti q u).1 + ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).1 with ha1
  set a2 : ℕ → E2 := fun u ↦ (rowVAS Ti q u).2.1 + ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.1 with ha2
  set a3 : ℕ → E2 := fun u ↦ (rowVAS Ti q u).2.2 + ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.2 with ha3
  set P : MvPolynomial (Fin (hotM + 2)) E2 := ∑ u ∈ range (2 ^ hotM), eqAt τVars u *
    (MvPolynomial.C (a1 u) + MvPolynomial.X ⟨hotM, by omega⟩ * MvPolynomial.C (a2 u) +
      MvPolynomial.X ⟨hotM + 1, by omega⟩ * MvPolynomial.C (a3 u)) with hPdef
  have heval : ∀ y : Fin (hotM + 2) → E2, MvPolynomial.eval y P = ∑ u ∈ range (2 ^ hotM),
      eqAtF ((List.ofFn y).take hotM) u * (a1 u + y ⟨hotM, by omega⟩ * a2 u + y ⟨hotM + 1, by omega⟩ * a3 u) :=
    fun y ↦ by
      simp only [hPdef, map_sum, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_eqAt_τVars]
  have hsum : ∀ (u : ℕ) (γh γ2 : E2), ∑ j ∈ range (2 ^ hotW), pj u j * entGamma q γh γ2 j =
      ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).1 + γh * ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.1 +
        γ2 * ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.2 := fun u γh γ2 ↦ by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [entGamma]; ring
  have hcol : ∀ f : E2 × E2 × E2 → E2, ∑ j ∈ range (2 ^ hotW), pj u0 j * f (entMIS q j) = f (entMIS q j0) :=
    fun f ↦ sum_prod_chunkE_oneHot q hj0 hoh fun j ↦ f (entMIS q j)
  have hpt : ∀ a b : E2, MvPolynomial.eval (linkPt (bitsF u0 hotM) a b) P = a1 u0 + a * a2 u0 + b * a3 u0 := by
    intro a b
    rw [heval, linkPt_take (bitsF_length u0 hotM), sum_eqAtF_bitsF hu0]
    simp [linkPt]
  refine ⟨P, fun h0 ↦ hne ?_, ?_, fun y ↦ ?_⟩
  · have hz : ∀ a b : E2, a1 u0 + a * a2 u0 + b * a3 u0 = 0 := fun a b ↦ by rw [← hpt, h0, map_zero]
    have e1 := hz 0 0
    have e2 := hz 1 0
    have e3 := hz 0 1
    simp only [zero_mul, add_zero, one_mul] at e1 e2 e3
    rw [e1, zero_add] at e2 e3
    have f1 := CharTwo.add_eq_zero.mp (show a1 u0 = 0 from e1)
    have f2 := CharTwo.add_eq_zero.mp e2
    have f3 := CharTwo.add_eq_zero.mp e3
    rw [hcol (·.1)] at f1
    rw [hcol (·.2.1)] at f2
    rw [hcol (·.2.2)] at f3
    exact Prod.ext f1 (Prod.ext f2 f3)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (totalDegree_eqAt_τVars u) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) ?_)) ?_) <;>
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
  · rw [heval, readSumDef_eq Ti]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [hsum, rowGamma]
    ring

/-- **The link group's one polynomial per failing candidate** (max, not sum): a candidate that fails `LookupRelB Ti`
has a nonzero polynomial of total degree `≤ 13` in the link group's draws `(τ, γ_h, γ₂)` that vanishes wherever its
frame `RmB q τ []` holds and its read-sum deficit is `0`. A row with a chunk that is not one-hot gives the mirror
deficit at a point (degree `12` in `τ`); a one-hot row with a wrong triple gives the read-sum deficit (degree
`13`). -/
theorem hot_link_poly (Ti : TInst6) (q : Lvm6.Stack) (h : ¬ LookupRelB Ti q) :
    ∃ P : MvPolynomial (Fin (hotM + 2)) E2, P ≠ 0 ∧ P.totalDegree ≤ hotM + 1 ∧
      ∀ y : Fin (hotM + 2) → E2, RmB q ((List.ofFn y).take hotM) [] →
        readSumDef Ti q ((List.ofFn y).take hotM) (y ⟨hotM, by omega⟩) (y ⟨hotM + 1, by omega⟩) = 0 →
          MvPolynomial.eval y P = 0 := by
  obtain ⟨u0, hu0, hbad⟩ : ∃ u0 < 2 ^ hotM, ¬ ∃ j < 2 ^ hotW,
      (∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u0 i v = if v = chunkOf j i then 1 else 0) ∧
        rowVAS Ti q u0 = entMIS q j := by
    by_contra hc
    exact h fun u hu ↦ by_contra fun hn ↦ hc ⟨u, hu, hn⟩
  by_cases hoh : ∀ i < hotD, ∃ σ < 2 ^ hotChunk, OneHot hotChunk (chunk q u0 i) σ
  · obtain ⟨j0, hj0, hoh'⟩ := exists_ptr_of_oneHot (chunk q u0) hoh
    obtain ⟨P, hP, hd, he⟩ := link_poly_read Ti q hu0 hj0 hoh' fun e ↦ hbad ⟨j0, hj0, hoh', e⟩
    exact ⟨P, hP, hd, fun y _ hy ↦ (he y).trans hy⟩
  · obtain ⟨i0, hi0, hbad'⟩ : ∃ i < hotD, ¬ ∃ σ < 2 ^ hotChunk, OneHot hotChunk (chunk q u0 i) σ := by
      by_contra hc
      exact hoh fun i hi ↦ by_contra fun hn ↦ hc ⟨i, hi, hn⟩
    obtain ⟨P, hP, hd, he⟩ := link_poly_mirror q hu0 hi0 hbad'
    exact ⟨P, hP, hd.trans (Nat.le_succ _), fun y hy _ ↦ he y hy⟩

open Classical in
/-- **The count of the link group's escapes** (the B adapter of Hotwire's lookup count): for a candidate that fails
`LookupRelB Ti`, at most `13·|E2|^13` of the `|E2|^14` draws `(τ, γ_h, γ₂)` make both its frame `RmB q τ []` true and
its read-sum deficit `0` (Schwartz-Zippel on `hot_link_poly Ti`'s polynomial). -/
theorem card_hot_link_le (Ti : TInst6) (q : Lvm6.Stack) (h : ¬ LookupRelB Ti q) :
    #{y : Fin (hotM + 2) → E2 | RmB q ((List.ofFn y).take hotM) [] ∧
      readSumDef Ti q ((List.ofFn y).take hotM) (y ⟨hotM, by omega⟩) (y ⟨hotM + 1, by omega⟩) = 0} ≤
      (hotM + 1) * Fintype.card E2 ^ (hotM + 1) := by
  obtain ⟨P, hP, hd, hz⟩ := hot_link_poly Ti q h
  refine (card_le_card fun y hy ↦ ?_).trans (card_zeros_le_of_totalDegree_le_fin P hP hd)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact hz y hy.1 hy.2

/-- **The frame's completeness**: under `LookupRelB Ti` every row's chunks are one-hot, so every mirror deficit is `0`
(Hotwire's `mirrorCert_eq_zero_of_oneHot`) and the frame holds at every prefix, for a row point of 12 coordinates. -/
theorem rmB_of_lookup (Ti : TInst6) (q : Lvm6.Stack) (h : LookupRelB Ti q) {τ : List E2} (hτ : τ.length = hotM) (acc : List E2) :
    RmB q τ acc := by
  intro rest hlen i hi
  have hX : (rChunk (acc ++ rest) i).length = hotChunk := by
    simp only [rChunk, List.length_take, List.length_drop, hlen]
    simp only [hotChunk, hotD, Lvm.Typed.yVars] at hi ⊢; omega
  rw [mirrorDef_eq_sum q hτ hX]
  refine sum_eq_zero fun u hu ↦ ?_
  obtain ⟨j, -, hoh, -⟩ := h u (mem_range.mp hu)
  rw [mirrorCert_eq_zero_of_oneHot CharTwo.two_eq_zero _ _ (chunkOf j i) (by rw [hX]; exact hoh i hi)
    (by rw [hX]; exact chunkOf_lt j i), mul_zero]

/-- Negative control: the all-zero stack fails `LookupRelB Ti` (no pointer chunk of it is one-hot), so the hypothesis of
`hot_link_poly Ti` and `card_hot_link_le Ti` is met by some candidate. -/
theorem not_lookupRelB_zero (Ti : TInst6) : ¬ LookupRelB Ti (fun _ ↦ 0) := by
  intro h
  obtain ⟨j, -, hoh, -⟩ := h 0 (by decide)
  have e := hoh 0 (by decide) (chunkOf j 0) (chunkOf_lt j 0)
  simp [chunk, bitE_zero] at e

end Lvm6.PhBTab.T24H
