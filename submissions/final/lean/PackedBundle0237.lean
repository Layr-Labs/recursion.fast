import Lvm6XBExp
import PackedBundle0224
import PackedBundle0202
import PackedBundle0172Part2
import PackedBundle0237Part1
import LvmQSigPre
import PackedBundle0212
import PackedBundle0204
import PackedBundle0181
import PackedBundle0154

section ScopeLvm6XDescTr0
-- lvm6 DP6 (X9 §3 item 1): level 0's transition `tr0IR = expIR ; trIR` (the K→E2 expansion of the committed rows,
-- then the fold chain and the round tables) as one part within `trCap`, its semantics from the committed rows, and
-- the transitions' size caps (`LevelSz.tr`). New.

/-!
# Level 0's transition as one part

* **`tr0IR h base bf ch tb tS`** `= expIR h base (bf 0) ; trIR h 0 6 bf ch tb tS`: buffer `0` is the expansion of the
  rows at `base` (46 `K` words a position), then six folds and the tables.
* **`tr0IR_part`** (`h ≤ 21`): `PartOk … trCap` (`37 + 1955·2^21 + 6·(43 + 152·2^27) + 279 ≈ 2^36.85 < 2^38`).
* **`sizeIR_trIR_le`** / **`sizeIR_tr0IR_le`**: `≤ trSz = 2^13` for `j ≤ 6` (`LevelSz.tr` at every level).
* **`tr0IR_sem`**: from the committed rows (W1's `wordE true 0 6 h cs`), the chain's words, the tables, `Inv`, the
  output and the heap outside the buffers and tables (X9's `trIR_sem` with `expIR_holds_wordE` for its `hW`).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

/-! ## Sizes -/

theorem sizeIR_foldsIR (h : ℕ) : ∀ m j (bf ch : ℕ → ℕ), sizeIR (foldsIR h m j bf ch) = 1 + 197 * j
  | _, 0, _, _ => by simp [foldsIR, sizeIR, blkSteps]
  | m, j + 1, bf, ch => by
    simp only [foldsIR, sizeIR, sizeIR_foldIR, sizeIR_foldsIR h m j]
    ring

theorem sizeIR_wrsIR : ∀ l : List (ℕ × ℕ), sizeIR (wrsIR l) = 1 + 12 * l.length
  | [] => by simp [wrsIR, sizeIR, blkSteps]
  | (a, v) :: l => by
    simp only [wrsIR, wrIR, sizeIR, sizeIR_sIR, sSize, sizeIR_wrsIR l, List.length_cons]
    ring

theorem sizeIR_tabsIR (j m tb tS : ℕ) (bf : ℕ → ℕ) : ∀ n, sizeIR (tabsIR j m tb tS bf n) = 1 + 50 * n
  | 0 => by simp [tabsIR, sizeIR, blkSteps]
  | n + 1 => by
    simp only [tabsIR, sizeIR, sizeIR_tabsIR j m tb tS bf n, sizeIR_wrsIR, tabL, List.length_cons,
      List.length_nil]
    ring

end Lvm6.X

end ScopeLvm6XDescTr0

section ScopeLvm6XDescLv
-- lvm6 DP6 (X9 §3 item 2): a level's invariant `QL` and the `GroupSem`/`GroupsSem` instances from X9's parts (the
-- builder `sbIR`, the loader `ldF`): the level's columns follow the recursion `colsL` (round `r + 1`'s columns are
-- FD1 on round `r`'s list `sbList` and the loader's lanes `ysF`); `levelX_cols` runs a whole level. New.

/-!
# A level's rounds on the machine, by X9's parts

* **`sbList M₀ N ℓ d tS r C`**: the builder's list for columns `C` (first `d + 3` positions where every column's
  encoding equals round `r`'s folded word, table `tS` of `M₀`); **`sbSpec_eq_sbList`**: `sbSpec` of any heap that
  holds the columns `C` and agrees with `M₀` on the table and the word.
* **`colsL`**: the columns round by round (`colsL 0 = C₀`, `colsL (r+1) q = fd1 N ℓ (sbList … (colsL r)) (ysF … r q)`).
* **`QL`**: round `r`'s invariant: the heap holds `colsL r` (`nc r` columns of `d + 1` coefficients) and agrees with
  `M₀` below `B`.
* **`groupSem_L`** / **`groupsSem_L`**: X8a's `GroupSem` / `GroupsSem` for groups with `sb = sbIR …`, `ld = ldF …`,
  `m = d + 3`, from the layout facts of each round (`GrpOK`; the only non-layout fact is that round `r`'s list has
  `d + 3` positions: the agreement fact the opening backwards supplies).
* **`levelX_cols`**: a level run from any transition: the columns at the end are `colsL (Σ nr)` from the columns
  after the transition.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

open Classical in
/-- **The builder's list for columns `C`**: the first `d + 3` positions where every column's encoding is round
`r`'s folded word (table `tS` of `M₀`). -/
noncomputable def sbList (M₀ : Mem) (N ℓ d tS r : ℕ) (C : ℕ → ℕ → BF64) : List ℕ :=
  ((List.range (2 ^ ℓ)).filter fun j ↦ decide (∀ q < tbOcc M₀ tS r,
    fwdRun ptK N ℓ (fun x ↦ if x < d + 1 then C q x else 0) j =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))).take (d + 3)

/-- **The level's columns** round by round. -/
noncomputable def colsL (M₀ : Mem) (N ℓ d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) : ℕ → ℕ → ℕ → BF64
  | 0 => C₀
  | r + 1 => fun q x ↦ fd1 N ℓ (sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r)) (ysF M₀ tb r q) x

/-- The heap holds `nc` columns of `d + 1` coefficients. -/
def ColsAt (M : Mem) (colB str d nc : ℕ) (C : ℕ → ℕ → BF64) : Prop :=
  ∀ q < nc, ∀ x < d + 1, rdK M (colB + str * q + x) = C q x

/-- **Round `r`'s invariant**: the columns `colsL r`, the heap below `B` is `M₀`'s. -/
def QL (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (r : ℕ) (s : St) : Prop :=
  ColsAt s.M colB str d (nc r) (colsL M₀ N ℓ d tb tS C₀ r) ∧ ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x

theorem heapPred_QL (M₀ : Mem) {N ℓ B colB str d tb tS : ℕ} (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    (hc : regs ≤ colB) (r : ℕ) : HeapPred (QL M₀ N ℓ B colB str d tb tS C₀ nc r) := by
  intro s s' _ _ he ⟨h1, h2⟩
  refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (he x hx).trans (h2 x hx hxB)⟩
  rw [← h1 q hq x hx]
  simp only [rdK]
  rw [he _ (le_trans hc (by omega))]

/-- **`sbSpec` is `sbList`** on a heap holding the columns, agreeing with `M₀` on the table entry and the word. -/
theorem sbSpec_eq_sbList {M M₀ : Mem} {N ℓ colB str d tS r : ℕ} {C : ℕ → ℕ → BF64}
    (hb : tbBase M tS r = tbBase M₀ tS r) (ho : tbOcc M tS r = tbOcc M₀ tS r)
    (hw : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, rdK M (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))
    (hc : ColsAt M colB str d (tbOcc M₀ tS r) C) :
    sbSpec M N ℓ colB str d tS r = sbList M₀ N ℓ d tS r C := by
  rw [sbSpec_eq, sbList]
  refine congrArg (List.take (d + 3)) (List.filter_congr fun j hj ↦ decide_eq_decide.2 ?_)
  have hj' : j < 2 ^ ℓ := List.mem_range.1 hj
  simp only [GoodB, encRow, hb, ho]
  refine forall₂_congr fun q hq ↦ ?_
  rw [hw q hq j hj']
  have e : (fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0) =
      (fun x ↦ if x < d + 1 then C q x else 0) := by
    funext x
    split_ifs with h
    · exact hc q hq x h
    · rfl
  rw [e]

/-- **A group's layout facts** at its first level round `r` (`sb = sbIR … K`, `ld = ldF`, `m = d + 3`); the last
conjunct (round `r + j`'s list has `d + 3` positions) is the agreement fact. -/
def GrpOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) (g : GroupX)
    (r : ℕ) : Prop :=
  ∃ K, g.sb = sbIR N ℓ B colB str d tS K ∧ g.ld = ldF tb B ℓ ∧ g.m = d + 3 ∧ K < 2 ^ 64 ∧
    colB + str * g.n < 2 ^ 64 ∧ colB + str * g.n ≤ sz ∧ r + g.nr < 2 ^ 64 ∧
    ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ tbOcc M₀ tS (r + j) ≤ K ∧
      tbOcc M₀ tS (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧
      tbOcc M₀ tb (r + j) ≤ 4096 ∧
      (∀ q < tbOcc M₀ tS (r + j), ∀ p < 2 ^ ℓ, regs ≤ tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p ∧
        tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p < B) ∧
      (∀ q < g.n, regs ≤ tbBase M₀ tb (r + j) + q ∧
        ∀ p < 2 ^ ℓ, tbBase M₀ tb (r + j) + q + tbOcc M₀ tb (r + j) * p < B) ∧
      (sbList M₀ N ℓ d tS (r + j) (colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3

/-- **X8a's `GroupSem` from X9's parts.** -/
theorem groupSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (g : GroupX) (r : ℕ) (hN : N ≤ 64) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (hg : GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r) :
    GroupSem I N ℓ B colB str M₀ (fun r ↦ sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r))
      (fun r ↦ ysF M₀ tb r) (QL M₀ N ℓ B colB str d tb tS C₀ nc) sz g r := by
  obtain ⟨K, hsb, hld, hgm, hK, h64, hsz, hr64, hR⟩ := hg
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  refine ⟨h64, hsz, hr64, fun j hj ↦ by rw [hgm]; exact (hR j hj).2.2.2.2.2.2.2.2.2, by omega,
    fun j _ x hx ↦ List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1,
    by rw [hsb]; exact wf_sbIR .., by rw [hsb]; exact allBelow_sbIR .., by rw [hld]; exact wf_ldF ..,
    by rw [hld]; exact allBelow_ldF .., ?_, ?_, ?_⟩
  · -- the builder
    rintro j hj s ⟨⟨hC, h0⟩, hRd⟩ hM hsz'
    obtain ⟨t1, -, hK', hnc, hncn, -, -, hWd, -, -⟩ := hR j hj
    rw [hsb]
    have hb : tbBase s.M tS (r + j) = tbBase M₀ tS (r + j) := by
      simp only [tbBase]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have ho : tbOcc s.M tS (r + j) = tbOcc M₀ tS (r + j) := by
      simp only [tbOcc]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have hok := sbIR_okW I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str) (d := d) (tS := tS) (K := K)
      (r := r + j) s.M hN hN1 hℓN hB hE hNN hd hK (by rw [ho]; exact hK')
      ⟨le_trans htS (by omega), Or.inl (by omega)⟩ ⟨le_trans htS (by omega), Or.inl (by omega)⟩ (by omega)
      (fun q hq p hp ↦ by
        rw [ho] at hq
        rw [hb, ho]
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        exact ⟨⟨a1, Or.inl (by omega)⟩, by omega⟩)
      (fun q hq ↦ by
        rw [ho] at hq
        have hm : str * (q + 1) ≤ str * g.n := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hm
        exact ⟨fun x hx ↦ ⟨le_trans hB (by omega), Or.inr (by omega)⟩, by omega⟩)
    have e := sbSpec_eq_sbList (N := N) (colB := colB) (str := str) (d := d)
      (C := colsL M₀ N ℓ d tb tS C₀ (r + j)) hb ho
      (fun q hq p hp ↦ by
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        simp only [rdK]; rw [h0 _ a1 a2])
      (fun q hq x hx ↦ hC q (by omega) x hx)
    rw [e] at hok
    exact hok s ⟨hRd, fun _ _ _ ↦ rfl⟩ hM hsz'
  · -- the loader
    intro j hj q hq
    obtain ⟨-, t2, -, -, -, -, hocc, -, hL, -⟩ := hR j hj
    obtain ⟨a1, a2⟩ := hL q hq
    rw [hld]
    exact ldF_ok I M₀ htb t2 hocc a1 a2 hE
  · -- the round step
    rintro j hj s s' ⟨_, h0⟩ ⟨-, -, -, hcols, hfr⟩
    obtain ⟨-, -, -, -, -, hn1, -⟩ := hR j hj
    refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (hfr x hx (Or.inl hxB)).trans (h0 x hx hxB)⟩
    rw [hcols q (by omega) x (by omega)]
    rfl

/-- **Every group's layout facts**, group `k` from the rounds of the groups before it. -/
def GrpsOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) :
    List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r ∧ GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs (r + g.nr)

/-- **X8a's `GroupsSem` from X9's parts.** -/
theorem groupsSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (hN : N ≤ 64) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS) :
    ∀ (gs : List GroupX) (r : ℕ), GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs r →
      GroupsSem I N ℓ B colB str M₀ (fun r ↦ sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r))
        (fun r ↦ ysF M₀ tb r) (QL M₀ N ℓ B colB str d tb tS C₀ nc) sz gs r
  | [], _, _ => trivial
  | g :: gs, r, ⟨h1, h2⟩ =>
    ⟨groupSem_L I M₀ C₀ nc g r hN hN1 hℓN hB hE hNN hd hcol hstr htb htS h1,
      groupsSem_L I M₀ C₀ nc hN hN1 hℓN hB hE hNN hd hcol hstr htb htS gs (r + g.nr) h2⟩

end Lvm6.X

end ScopeLvm6XDescLv

section ScopeLvm6NodeDeploy
-- New for lvm6 (WP NODE3, item 7). The deployed node circuit's definition in Lean: the cell bases, `Q_link`'s
-- and `Q_sig`'s layouts, CC's generator at `P18` (`ccG`, with LAY5's aligned position-bit blocks `bOf`) and the
-- five families in program order (`famQ6`). Until now these lived only in LAY's exporter (`exportN.tpl`).

/-!
# The deployed node circuit (`famQ6`, WP NODE3)

The text is the exporter's (`/home/devops/scratch-lvm6/LAY5/probe/exportN.tpl`, LAY5, the blob `q6-lay5.blob`),
with the tracing (`CT`, instance marks, classes) left out: the exporter should import this module instead of
carrying its own copy, so the program it exports is `toProgramF nK 0 (famQ6 lay)`.

* **`bOf B j = B + [0, 4096, 5120, 6144, 6656][j]`** (LAY5, W3 lever 1): level `j`'s position-bit block inside
  `ccbC`'s `2^13` cells. It was an exporter-side constant only; here it is the argument `posGen (bOf B j)` of the
  circuit's definition (`levCall`, `ccGI`), so the circuit and the blob fix the same values. `bOf_blocks`: the
  five blocks (`128·(kq+1)` cells each) are disjoint and inside the region.
* **CC's inputs** (NODE3 phase 2): `famQ6` runs CC on `node6E`'s output cells (`ccGo`, `inpReal`, `ccPre`;
  ORD's order); the stream lanes (`z₀`, `y₀`, ring and level lanes) are derived from `sched6 P17` (`lanesD`).
  `ccG` (representative `mkInp`) is kept for comparison only.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

section Consts

open Lvm.Typed

def sbC : ℕ := 0
def pbC : ℕ := 2 ^ 19
def sgC : ℕ := 2 ^ 19 + 2 ^ 11
def ksC : ℕ := 2 ^ 20
def xsC : ℕ := ksC
def ysC : ℕ := ksC + 2 ^ 15
def mdC : ℕ := ksC + 2 ^ 15 + 2 ^ 13
def zC : ℕ := 2 ^ 20 + 2 ^ 18
def X0 : ℕ := 2 ^ 20 + 2 ^ 18 + 2 ^ 16
def qtC : ℕ := X0
def bbC : ℕ := X0 + 2 ^ 13
def obC : ℕ := X0 + 2 * 2 ^ 13
def hdC : ℕ := X0 + 4 * 2 ^ 13 + 2 ^ 11
/-- CC's `posGen` bit cells (`128` per draw, levels 0–4: `128·38` cells), its own committed region. -/
def ccbC : ℕ := X0 + 5 * 2 ^ 13
def nK : ℕ := X0 + 6 * 2 ^ 13

/-! ### The `KS` alias parameters (WP KSA, RV4 B2; `Lvm6KSParams`, guarded by `Lvm6NodeKS.ksAliasB`) -/

/-- **The deployed `C_main` targets** (`place17`, `M = 22`): `Y` at `2^21 + 224·2^12` (`2^12` words a lane), `X` at
`2^21 + 200·2^12` (`2^10` a lane); `ys` from row 3072, `ysl` from row 3584, `md` at row 2953 (`B - 1`). -/
def ksT : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 224 * 2 ^ 12, 2 ^ 21 + 200 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 3072, 3584, 2953⟩
/-- **The deployed alias cells**: `xs` 17 lanes × 912 rows (`2^10` a lane), `ys` 4 × 449 (`2^10`), `ysl` 4 × 400
(`2^9`, from `ysC + 4·2^10`), `md` 4 single words. -/
def ksCD : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 10, mdC, 17, 912, 10, 4, 449, 10, 400, 9⟩
/-- **The deployed `KS` alias parameters.** -/
def ksP : Lvm6.KSP.KSParams := ksT.params ksCD

/-- **The deployed `KS` word map.** -/
def ksWOf (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP lay

/-- **The region-affine word map**: a word in a region `r` of source `s` maps to `tgt r + (y - r.base)`. -/
def regW6 (tgt : YReg → ℕ) (lay : Lay) (s : YSrc) (y : ℕ) : ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC

/-! ### Inputs: derived stream lanes and representative ones (computed once, `Inp`) -/

/-- The child header's lane `l` in the stream (`HDR` from word `hdrW 0` of `S_flat`, at `sbC = 0`). -/
def hdrLaneC (l : ℕ) : Cell := kc (11 + l)

/-- **The layout's `S_flat` region base** (CC's claim 46). -/
def sflatBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0

/-- **The layout's `σ′` region base** (CC's claim 47). -/
def sigBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0

end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- `Q_sig`'s walk over `σ'` (season 1's `sigIn` offsets; `KS` rows lane-split). NODE3 F1 (N4-cells): the key
`vk = pbC + 11` and `cL = pbC + 7` are FORMAT6 §2's `PUB` lanes (season 1's order put them at `+2`, `+6`). -/
def sigI : SigIn :=
  ⟨pbC + 1, pbC + 11, pbC + 7, pbC + 18, hdC, sgC, mdC, ysC, ysC + 4 * 430, ysC + 4 * 447, ysC + 4 * 448,
    obC, obC + 18, obC + 274, obC + 284, obC + 3476, obC + 4540, obC + 4820, obC + 4796, obC + 4804, obC + 4812,
    xsC, 18⟩

/-- The PoW answers of a plan, the lanes by lookups (SU2; `powAnsOf_eq`). -/
def powAnsOf (P : List Lvm6.Q.PE6) : List (ℕ × ℕ) :=
  let A := (Lvm6.Q.offsL P 1).toArray
  let PA := P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i, g) else none
    | _ => none

def gateC : Cell := kc (pbC + 1)

/-- The deployed typed instance (WP KSA: `ksW := ksWOf lay`, the `KS` aliases' targets). -/
def tiOf (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOf lay, id, id, fun _ ↦ 0⟩

end Cells

end Lvm6.Node.Dep

end ScopeLvm6NodeDeploy
