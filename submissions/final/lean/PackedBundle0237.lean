import PackedBundle0232
import PackedBundle0224
import PackedBundle0202
import PackedBundle0171
import PackedBundle0237Part1
import PackedBundle0105
import PackedBundle0212
import PackedBundle0204
import PackedBundle0181
import PackedBundle0154
import PackedBundle0154Part3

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

/-- **Level 0's transition**: the expansion into buffer `0`, then `trIR` with `m = 0`, `j = 5`. -/
def tr0IR (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIR h base (bf 0)) (trIR h 0 5 bf ch tb tS)

theorem noLoopT_expIR (h base buf : ℕ) : NoLoopT (expIR h base buf) :=
  ⟨noLoopT_zeroIR .., noLoopT_sIR _, by simp [expOut, expIn, NoLoopT, noLoopT_sIR]⟩

theorem outs_expIR (h base buf t : ℕ) : outs (expIR h base buf) t = 0 := by
  simp [expIR, expOut, expIn, outs, outs_sIR, outs_zeroIR]

/-- **Level 0's transition within `trCap`.** -/
theorem tr0IR_part (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hh : h ≤ 21) :
    PartOk (tr0IR h base bf ch tb tS) trCap where
  wf := ⟨wf_expIR .., (trIR_part h 0 5 bf ch tb tS (by omega) (by decide)).wf⟩
  noLoopT := ⟨noLoopT_expIR .., (trIR_part h 0 5 bf ch tb tS (by omega) (by decide)).noLoopT⟩
  outs t := by
    simp only [tr0IR, outs, outs_expIR, (trIR_part h 0 5 bf ch tb tS (by omega) (by decide)).outs t, Nat.add_zero]
  cost t := by
    have hp : 2 ^ h ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hh
    have hp' : 2 ^ (h + (0 + 5)) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 := cost_expIR h base (bf 0) t (by
      have : (64 : ℕ) * 2 ^ 21 < 2 ^ 64 := by norm_num
      omega)
    have c1 := cost_foldsIR_le h t 0 5 bf ch (by omega)
    have c2 := (part_tabsIR 5 0 tb tS bf t 5).2.2.2
    simp only [tr0IR, trIR, cost, trCap]
    have e : (2 : ℕ) ^ 38 = 274877906944 := by norm_num
    have e' : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    have e'' : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    rw [e]; rw [e'] at hp'; rw [e''] at hp
    omega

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

/-- **A transition's size** (`LevelSz.tr` for `trIR`, `j ≤ 6`). -/
theorem sizeIR_trIR_le (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hj : j ≤ 6) :
    sizeIR (trIR h m j bf ch tb tS) ≤ trSz := by
  simp only [trIR, sizeIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  have : (2 : ℕ) ^ 13 = 8192 := by norm_num
  omega

theorem sizeIR_expIR (h base buf : ℕ) : sizeIR (expIR h base buf) = 86 := rfl

/-- **Level 0's transition's size** (`LevelSz.tr`). -/
theorem sizeIR_tr0IR_le (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : sizeIR (tr0IR h base bf ch tb tS) ≤ trSz := by
  simp only [tr0IR, sizeIR, sizeIR_expIR h base (bf 0), trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  have : (2 : ℕ) ^ 13 = 8192 := by norm_num
  omega

/-! ## Semantics -/

/-- **Level 0's transition on the machine**: from the committed rows (word `t` of row `p` at `base + 46p + t`, W1's
`wordE true 0 6 h cs` when commitment `0` has height `h` and padded rows), the chain's words from buffer `0`, the
tables, `Inv`, no output, the size, and the heap outside buffers `0..6` and the tables. -/
theorem tr0IR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {base : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (s : St) (hM : Inv s.M)
    (hb : regs ≤ base) (hb2 : base + 32 * 2 ^ h < 2 ^ 64)
    (hdis0 : base + 32 * 2 ^ h ≤ bf 0 ∨ bf 0 + 64 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 0 0 ++ row p)
    (hB : ∀ k ≤ 5, regs ≤ bf k ∧ bf k + bsz h 0 5 k < 2 ^ 64 ∧ bf k + bsz h 0 5 k ≤ s.M.size)
    (hC : ∀ k < 5, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ 5, ∀ k' ≤ 5, k ≠ k' → bf k + bsz h 0 5 k ≤ bf k' ∨ bf k' + bsz h 0 5 k' ≤ bf k)
    (hDC : ∀ k < 5, ∀ k' ≤ 5, ch k + 4 ≤ bf k' ∨ bf k' + bsz h 0 5 k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * 5 ≤ tS ∨ tS + 2 * 5 ≤ tb) (h64 : tb + 2 * 5 < 2 ^ 64)
    (h64' : tS + 2 * 5 < 2 ^ 64) (hs1 : tb + 2 * 5 ≤ s.M.size) (hs2 : tS + 2 * 5 ≤ s.M.size)
    (hDT : ∀ k ≤ 5, (tb + 2 * 5 ≤ bf k ∨ bf k + bsz h 0 5 k ≤ tb) ∧ (tS + 2 * 5 ≤ bf k ∨ bf k + bsz h 0 5 k ≤ tS))
    (hch : ∀ k < 5, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (tr0IR h base bf ch tb tS) s
    ChainW s'.M h hh 0 5 bf l (Lvm6.Whir.wordE true 0 (0 + 5) h cs) ∧ TabW s'.M 5 0 tb tS bf 5 ∧ Inv s'.M ∧
      s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k ≤ 5, x < bf k ∨ bf k + bsz h 0 5 k ≤ x) →
        (x < tb ∨ tb + 2 * 5 ≤ x) → (x < tS ∨ tS + 2 * 5 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have e0 : bsz h 0 5 0 = 64 * 2 ^ h := by
    rw [bsz, show h + (0 + 5 - 0) = h + 5 by omega, pow_add]; ring
  obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
  rw [e0] at b0' b0s
  obtain ⟨x1, x2, x3, x4⟩ := expIR_sem I s hM hb hb2 b0 b0' b0s hdis0
  have hW := expIR_holds_wordE I s hM hb hb2 b0 b0' b0s hdis0 row hrow hc hc1 hcr
  have z1 := size_sem I (expIR h base (bf 0)) s
  simp only [s', tr0IR, semXIR_seq]
  generalize semXIR I (expIR h base (bf 0)) s = s1 at x1 x2 x3 x4 hW z1
  have hch1 : ∀ k < 5, rdE2 s1.M (ch k) = (l.getD k (0, 0)).1 ∧
      rdE2 s1.M (ch k + 2) = (l.getD k (0, 0)).2 := by
    intro k hk
    obtain ⟨c0, -⟩ := hC k hk
    have hd0 := hDC k hk 0 (by omega)
    rw [e0] at hd0
    simp only [regs] at c0
    have fr : ∀ i < 4, rd s1.M (ch k + i) = rd s.M (ch k + i) := fun i hi ↦
      x4 _ (by simp only [regs]; omega) (by omega)
    obtain ⟨e1, e2⟩ := hch k hk
    refine ⟨(rdE2_of_frame (by simpa using fr 0 (by omega)) (fr 1 (by omega))).trans e1, ?_⟩
    exact (rdE2_of_frame (fr 2 (by omega)) (by rw [Nat.add_assoc]; exact fr 3 (by omega))).trans e2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := trIR_sem I hh (m := 0) (j := 5) (bf := bf) (ch := ch) l
    (Lvm6.Whir.wordE true 0 (0 + 5) h cs) s1 x1 (by omega)
    (fun k hk ↦ by obtain ⟨y1, y2, y3⟩ := hB k hk; exact ⟨y1, y2, by rw [z1]; exact y3⟩) hC hD
    (fun k hk k' _ hk' ↦ hDC k hk k' hk') htb htS hd h64 h64' (by rw [z1]; exact hs1) (by rw [z1]; exact hs2)
    hDT hW hch1
  refine ⟨a1, a2, a3, a4.trans x2, a5.trans z1, fun x hx hk h1 h2 ↦ ?_⟩
  rw [a6 x hx (fun k hk1 hk2 ↦ hk k hk2) h1 h2]
  have := hk 0 (by omega)
  rw [e0] at this
  exact x4 x hx this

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

/-- **A level on the machine, by X9's parts**: from any transition (`M₀` the heap after it), the level ends with
the columns `colsL (Σ nr)` from the columns after the transition, `Inv`, the transition's output, and the heap
below `B` of `M₀`. -/
theorem levelX_cols (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {d tb tS : ℕ} (nc : ℕ → ℕ)
    (hN64 : ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (ht6 i) < 2 ^ 64)
    (hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i) (hd : d + 3 ≤ 2 ^ ht6 i) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hgs : GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0) :
    let M₀ := (semXIR I L.tr s).M
    QL M₀ (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc
        (L.gs.map GroupX.nr).sum (semXIR I (levelX i L) s) ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd M₀ x := by
  intro M₀
  have hc : regs ≤ L.colB := le_trans hB (le_trans (by simp only [fdEnd]; omega) hcol)
  exact levelX_sem I i L M₀ _ _ (QL M₀ (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc) hN64 hB hcol hstr
    (fun j ↦ heapPred_QL M₀ _ nc hc j) s
    ⟨htr, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩
    (groupsSem_L I M₀ _ nc (by omega) (by omega) (by omega) hB hE hNN hd hcol hstr htb htS L.gs 0 hgs)

/-! ## A machine round is the backward chain's round -/

open Polynomial Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner in
/-- **FD1 on a loader's lane is the near tuple's coefficient** (the bridge from `colsL` to W1's backward chain):
if `S` lists `d + 3` positions of a set `A` on which `T` is a near tuple of the unfolded word `Q` (`NearT`, as W1's
`ClaimBack` gives on the agreement set of the decoded folded tuple), and the lane `y` reads component `i` of lane
`v` of `Q` (`ysF_coord`), then FD1 returns component `i` of `T v`'s coefficients. -/
theorem fd1_near {N ℓ d m : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) {dom : Fin (2 ^ ℓ) ↪ E2}
    (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j)) {Q : Wd E2 (2 ^ ℓ) (m + 1)} {A : Finset (Fin (2 ^ ℓ))}
    {S : List ℕ} (hnd : S.Nodup) (hlen : S.length = d + 3)
    (hS : ∀ j ∈ S, ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ A)
    {T : Tup E2 (m + 1)} (hT : NearT dom Q d A T) (v : Fin (m + 1) → Bool) {c : Fin (d + 1) → E2}
    (hc : T v = ∑ x : Fin (d + 1), C (c x) * novM ptK x) (i : Fin 2) {y : ℕ → BF64}
    (hy : ∀ j (h : j < 2 ^ ℓ), y j = basisE2.coord i (Q v ⟨j, h⟩)) :
    ∀ x < 2 ^ ℓ, fd1 N ℓ S y x = if hx : x < d + 1 then basisE2.coord i (c ⟨x, hx⟩) else 0 := by
  classical
  have he : ∃ e, ∀ j ∈ S, j ≠ e → wAtN (Q v) j = encN ptK c j := by
    obtain ⟨-, hl⟩ := hT
    have tail : ∀ j (h : j < 2 ^ ℓ), (∀ v', (T v').eval (dom ⟨j, h⟩) = Q v' ⟨j, h⟩) →
        wAtN (Q v) j = encN ptK c j := by
      intro j h hv
      rw [wAtN, dif_pos h, ← hv v, hc, eval_dom hdom]
    by_cases hne : ∃ x0 ∈ A, ∃ v', (T v').eval (dom x0) ≠ Q v' x0
    · obtain ⟨x0, hx0A, v0, hv0⟩ := hne
      refine ⟨x0.val, fun j hj hje ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      refine tail j h fun v' ↦ ?_
      by_contra hne'
      exact hje (congrArg Fin.val (Finset.card_le_one.1 hl ⟨j, h⟩
        (by simp only [Finset.mem_filter]; exact ⟨hA, v', hne'⟩) x0
        (by simp only [Finset.mem_filter]; exact ⟨hx0A, v0, hv0⟩)))
    · refine ⟨0, fun j hj _ ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h fun v' ↦ by
        by_contra hne'
        exact hne ⟨_, hA, v', hne'⟩
  obtain ⟨a1, a2, a3, e, a5⟩ := oneErr_coord basisE2 i hnd (show S.length = (d + 1) + 2 by omega)
    (fun j hj ↦ (hS j hj).1) he
  refine fd1_correct (y := y) (c := fun x ↦ basisE2.coord i (c x)) hN hN64 ⟨a1, a2, a3, e, fun j hj hje ↦ ?_⟩
  obtain ⟨h, -⟩ := hS j hj
  rw [hy j h]
  have := a5 j hj hje
  simp only [wAtN, h, ↓reduceDIte] at this
  exact this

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
def olC : ℕ := X0 + 3 * 2 ^ 13
def dstC : ℕ := X0 + 4 * 2 ^ 13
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
def ksXs : Lvm6.KSP.KSFam := ksT.xFam ksCD
def ksYs : Lvm6.KSP.KSFam := ksT.yFam ksCD
def ksYsl : Lvm6.KSP.KSFam := ksT.ylFam ksCD
def ksMd : Lvm6.KSP.KSFam := ksT.mdFam ksCD
/-- **The deployed `KS` alias parameters.** -/
def ksP : Lvm6.KSP.KSParams := ksT.params ksCD

/-- **The instance meets the interface** (lanes, rows, aligned targets, disjoint windows). -/
theorem ksP_ok : ksP.Ok := by decide

/-- **The deployed `KS` word map.** -/
def ksWOf (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP lay

/-- **A `KS` region's target base** (claim 49's `regTgt`, the blob's `TYPED` offset). -/
def ksTgt (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksP lay r

/-- **A region's `C_main`/`C_rec` target base** (the blob's `TYPED` offset; CC's claims 48, 49): `com` words at
`3·2^20 + y` (half-slots 24–31), `σ′` at `QD.sB = 31·2^11`, `KS` per KSA's `ksTgt` (one target base per lane region). -/
def regTgt (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgt lay r
  | _ => 0

/-- **The region-affine word map**: a word in a region `r` of source `s` maps to `tgt r + (y - r.base)`. -/
def regW6 (tgt : YReg → ℕ) (lay : Lay) (s : YSrc) (y : ℕ) : ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC

/-! ## Stream lanes of `sched6 P18` (NODE's `laneWalk`, recording the lane at every item) -/

/-- The lane `a` at every item (as `Lvm6.Node.laneWalk`: resynchronised after each opening). -/
def walkA (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ => walkA L its lens (layEnd [it] a) off
      | .K _ => walkA L its lens (layEnd [it] a) off
      | .cap _ => walkA L its lens (layEnd [it] a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkA L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := V.queriesI L it
        walkA L its (lens.drop n) (layEnd [it] a) (off + Lvm.QLink.slenS (lens.take n)))

/-- The stream lanes of `sched6 P17` (the node's shape; the name is kept until C1's rename). -/
def lanesD : Array ℕ :=
  (walkA P17.levs (sched6 P17) ((Lvm6.Q.lens6 (Lvm6.Q.planOf P17)).drop 2)
    (Lvm6.Q.bOff6 (Lvm6.Q.planOf P17) 2 / 8 + 5) (Lvm6.Q.bOff6 (Lvm6.Q.planOf P17) 2)).toArray


/-- The schedule's items and their lanes, computed once and passed around. -/
structure Geo where
  ln : Array ℕ
  it : Array V.Item

def laneAt (G : Geo) (i : ℕ) : ℕ := G.ln.getD i 0
def itAt (G : Geo) (i : ℕ) : V.Item := G.it.getD i default

/-- The answer cells of the draws of item `i` (`layItems`' geometry). -/
def drawsAt (G : Geo) (i : ℕ) : List C2 :=
  let a := laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

/-- The scalar cells of item `i` (`E n`). -/
def scalarsAt (G : Geo) (i : ℕ) : List C2 :=
  match itAt G i with
  | .E n => (List.range n).map fun j ↦ ld2 (laneAt G i + 2 * j)
  | _ => []

def drawsIn (G : Geo) (lo hi : ℕ) : List C2 := (List.range (hi - lo)).flatMap fun d ↦ drawsAt G (lo + d)
def scalarsIn (G : Geo) (lo hi : ℕ) : List C2 :=
  (List.range (hi - lo)).flatMap fun d ↦ scalarsAt G (lo + d)

/-! ### Item indices of the parts of `sched6 P17` -/

def iT : ℕ := P17.commitPart.length
def iS : ℕ := iT + P17.treePart.length
def iSc : ℕ := iS + P17.subT.spCaller.length
def iSl : ℕ := iSc + P17.spongeCore.length
def iTy : ℕ := iS + P17.spongePart.length
def iBus : ℕ := iTy + P17.subT.typed.length
def iR : ℕ := iBus + P17.subT.bus.length
def iO : ℕ := iR + P17.ringPart.length
def iLev (j : ℕ) : ℕ := iO + ((List.range j).map fun i ↦ (P17.levelPart i).length).sum

/-! ### The level parameters of `P17` (W1's `lad`; P17-freeze §3.3) -/

structure LP where
  ko : ℕ
  ℓ : ℕ
  h : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ

/-- Levels 0–1 (`midE i ko ℓ h … kq t c`), level 2 = the final level (`h = 17, ℓ = 5, kq = 3, t = 26, c = 7`). -/
def lp : ℕ → LP
  | 0 => ⟨16, 5, 21, 9, 56, 6⟩
  | 1 => ⟨12, 4, 19, 6, 38, 6⟩
  | _ => ⟨8, 5, 17, 3, 26, 7⟩

/-- Level `j`'s position-bit region: aligned blocks of `128·(kq + 1)` cells (1664, 896, 512) inside `ccbC`'s `2^13`. -/
def bOf (B j : ℕ) : ℕ := B + [0, 4096, 5120].getD j 0

/-! ### Inputs: derived stream lanes and representative ones (computed once, `Inp`) -/

def sigBg : ℕ := 2 ^ 19 + 2 ^ 11

structure Inp where
  aRing : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  svT : List C2
  svS : List C2
  treeX : List C2
  /-- The tree's `ρ` (claims 2–9's point `ρ ‖ 0 ‖ bits(m, 4)`). -/
  tRho : List C2
  spX : List C2
  rS : List C2
  rhoM : List C2
  rhoP : List C2
  lamL : List C2
  rY : List C2
  vs : List C2
  /-- Claim 46's `S_flat` region base (`sflatBgOf`). -/
  sflatB : ℕ
  /-- Claim 47's `σ` region base (`sigBgOf`). -/
  sigB : ℕ
  /-- Claims 48 and 49's regions `(log, base, target)` (B1: the layout's `com` and `ks` regions, `regsOf`). -/
  comQs : List (ℕ × ℕ × ℕ)
  ksQs : List (ℕ × ℕ × ℕ)

/-- Representative inputs from the stream lanes of `sched6 P17` (`inpD`; `inpReal` overwrites all real cells). -/
def mkInp (G : Geo) : Inp :=
  let tyD := drawsIn G iTy iBus
  let spc := drawsIn G iSc iSl
  let lk := drawsIn G iSl iTy
  let y0 := scalarsAt G 4
  { aRing := laneAt G iR
    aLev := (List.range 3).map fun j ↦ laneAt G (iLev j)
    z0 := drawsIn G 2 4
    y0 := y0
    svT := scalarsAt G (iS - 1)
    svS := scalarsAt G (iSl - 1)
    treeX := (drawsIn G iT iS).reverse.take 22 |>.reverse
    tRho := ((drawsIn G iT iS).reverse.take 22 |>.reverse).take 17
    spX := spc.reverse.take 22 |>.reverse
    rS := drawsIn G iS (iS + 12)
    rhoM := (spc.drop (spc.length - 20)).take 8
    rhoP := lk.take 12
    lamL := (lk.drop 12).take 5
    rY := (tyD.drop 41).take 21
    sflatB := 0
    sigB := sigBg
    comQs := [(19, 0, 3 * 2 ^ 20)]
    ksQs := [(18, 2 ^ 20, 2 ^ 21 + 224 * 2 ^ 12)]
    vs := y0 ++ (scalarsAt G (iT + 5)).take 12 ++ scalarsAt G (iS + 12) ++ scalarsAt G (iTy - 1) ++
      scalarsAt G (iTy + 104) ++ scalarsAt G (iTy + 105) }

def geoD : Geo := ⟨lanesD, (sched6 P17).toArray⟩
def inpD : Inp := mkInp geoD

def Inp.aL (I : Inp) (j : ℕ) : ℕ := I.aLev.getD j 0

/-- `levelGenW` at level `j`, the generator. -/
def levCall (I : Inp) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenW q.ℓ q.ko q.t (posGen (bOf B j) q.h q.c q.kq q.t) (valsGenW (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate

/-- **Tree claims 2–13** (`K.treeColsS`, zero-midstate `D = 24, S = 1`, slots `0..7`): `ρ ‖ 0 ‖ bits(m, 4)`
for `m < 8` (tail `bits(2 * m, 5)`); `bits(0, 18) ‖ bits(4 + m, 4) = bits((4 + m)·2^18, 22)` for `m < 4`. -/
def treeClaimGs (I : Inp) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 5) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 22

/-- **The level-0 claims' weight gadgets** in ORD's order (`placeRing`): 0, ring 1, 2–13, ring 14, 15–48 (49
gadgets; claim `cM` is CLG's `cMG λ ρ'`; the last four are the four region claims). -/
def claimGs (I : Inp) (rp : RingPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, ringClaimG 22 I.treeX rp.ft rp.gt] ++
  treeClaimGs I ++
  [ringClaimG 22 I.spX rp.fs rp.gs, eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (736 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 736 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2848 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]


/-- The recursive check runs the ring phase and the three opening levels. -/
def ccGI (I : Inp) (B : ℕ) (gate : Cell) : BM Unit := do
  let rp ← ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate
  let (r0, c0, p0) ← levCall I B 0 gate
  let (r1, c1, p1) ← levCall I B 1 gate
  let s1 ← claimGlueG rp.val r0 c0
  let s2 ← claimGlueG s1 r1 c1
  let w0 := wBatchG (claimGs I rp) rp.lam
  let w1 := glueGW w0 r0 c0 p0
  let w2 := glueGW w1 r1 c1 p1
  let lev := P17.lvl 2
  let _ ← finGen P17.finalLen lev.nOpen (posGen (bOf B 2) lev.ht 7 3 lev.nOpen)
    (fvGen lev.ht lev.fold P17.tail) fpGenHorner9 w2
    lev.gFold 2 P17.tail lev.fold lev 64 (I.aL 2) s2 gate
  pure ()

/-- **`ccG`** at the stream lanes of `P17` (`inpD`: representative claim data; superseded by `ccGo`). -/
def ccG (B : ℕ) (gate : Cell) : BM Unit := ccGI inpD B gate

/-- The child header's lane `l` in the stream (`HDR` from word `hdrW 0` of `S_flat`, at `sbC = 0`). -/
def hdrLaneC (l : ℕ) : Cell := kc (11 + l)

/-- **CC's computed inputs** from the node's outputs: a zero and a one, and tree claims 3–6's values
`D⁰_m + eq(ρ, 0)·δ_m` (`K.treeColsS`). -/
def ccPre (o : Lvm6.Node.NodeOutE) : BM (C2 × C2 × List C2) :=
  g2Zero o.tree.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.tree.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.tree.δ.getD m z.re, z.re⟩ (o.tree.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

/-- **The layout's regions of a source** with their targets (CC's claims 48, 49: `RegAff`'s list). -/
def regsOf (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt lay r)

/-- **The layout's `S_flat` region base** (CC's claim 46). -/
def sflatBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0

/-- **The layout's `σ′` region base** (CC's claim 47). -/
def sigBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0

/-- **CC's real inputs** (NODE3 phase 2), in ORD's order, from the cells of `node6E`'s outputs:
* slices: the tree's `en` (`pt`, `s`), the sponge core's (`pt ‖ bits(0, 4)`, `s`) (`K.toS`, `SP.spS`);
* tree claims 2–14 (`treeClaimGs`) with values `c_out`, `D⁰_m + eq(ρ, 0)·δ_m` (`ccPre`), `D¹_m`, and the child
  header's root lanes `h_m` (`HDR` bytes 24–55, lanes 3–6) as `K` cells;
* sponge claims: `r`, `ϱm`, `v` (caller), `ρ'` = the link's `shift`, `λ` = `kchal` past 12, the link's values;
* typed: `r_y` (wiring), the four region values `rv[1]` (`S_flat`), `rv[2]` (`σ`), `rv[0]` (`com`), `rv[3]` (`KS`).
`z₀`, `y₀`, the ring and level lanes are the stream's (`mkInp`, derived). -/
def inpReal (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) : Inp :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpD with
    sflatB := sflatBgOf lay
    sigB := sigBgOf lay
    comQs := regQs (regsOf lay .com)
    ksQs := regQs (regsOf lay .ks)
    svT := o.tree.s
    svS := o.sp.s
    treeX := o.tree.pt
    tRho := o.tree.ρ
    spX := o.sp.pt ++ bitC z one 2 2
    rS := o.sp.r
    rhoM := o.sp.ϱm
    rhoP := o.link.shift
    lamL := o.link.kchal.drop 12
    rY := o.ty.wire.ry
    vs := inpD.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] }

/-- **The deployed CC part**: `ccPre`, then `ccGI` on the real inputs. -/
def ccGo (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre o >>= fun pr ↦ ccGI (inpReal o lay pr.1 pr.2.1 pr.2.2) B gate
end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- `Q_link`'s layout (`m = 16`: the stream's `2^16` cells at `P17` Strike 2B; CD's `K = 6`, `aQ = 11`; `cp` = the child's statement cells, `Q_sig`'s `I.cL`). -/
def lay6 : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 11, pbC + 7⟩

/-- `Q_sig`'s walk over `σ'` (season 1's `sigIn` offsets; `KS` rows lane-split). NODE3 F1 (N4-cells): the key
`vk = pbC + 11` and `cL = pbC + 7` are FORMAT6 §2's `PUB` lanes (season 1's order put them at `+2`, `+6`). -/
def sigI : SigIn :=
  ⟨pbC + 1, pbC + 11, pbC + 7, pbC + 18, hdC, sgC, mdC, ysC, ysC + 4 * 430, ysC + 4 * 447, ysC + 4 * 448,
    obC, obC + 18, obC + 274, obC + 284, obC + 3476, obC + 4540, obC + 4820, obC + 4796, obC + 4804, obC + 4812,
    xsC, 18⟩

/-- The leaf walk over `σ_leaf` (variant C's offsets, `sigInLC`; its own `KS` rows and `BITS` region). -/
def sigIl : SigIn :=
  { sigI with
    sg := dstC
    ys := ysC + 4 * 2 ^ 10
    yc := ysC + 4 * 2 ^ 10 + 4 * (nStepRowsC + 31)
    yls := ysC + 4 * 2 ^ 10 + 4 * 447
    yns := ysC + 4 * 2 ^ 10 + 4 * 448
    bi := olC
    bd := olC + 18
    bc := olC + 274
    bx := olC + 18
    be := olC + 18 + gBxC 3
    bp := olC + 18 + gBxC 3 + 1064
    xs := xsC + 17 * 2 ^ 9 }

/-- The PoW answers of a plan, the lanes by lookups (SU2; `powAnsOf_eq`). -/
def powAnsOf (P : List Lvm6.Q.PE6) : List (ℕ × ℕ) :=
  let A := (Lvm6.Q.offsL P 1).toArray
  let PA := P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i, g) else none
    | _ => none

theorem powAnsOf_eq (P : List Lvm6.Q.PE6) : powAnsOf P =
    (List.range P.length).filterMap fun i ↦ match (P.getD i default).k with
      | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P i, g) else none
      | _ => none := by
  simp only [powAnsOf, Lvm6.Q.ansLaneF_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]

/-- The PoW answers `(stream cell of the answer, g)`: every chain entry `fs st g` with `g ≥ 1` (`PowOK6`;
`powAns_eq`). -/
def powAns : List (ℕ × ℕ) := powAnsOf P6

theorem powAns_eq : powAns = (List.range P6.length).filterMap fun i ↦ match (P6.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P6 i, g) else none
    | _ => none := powAnsOf_eq P6

def hdrW (k : ℕ) : ℕ := 11 + k

theorem hdrLaneC_eq (l : ℕ) : hdrLaneC l = kc (sbC + hdrW l) := by
  simp [hdrLaneC, sbC, hdrW]
def ainC : List C2 := (List.range 43).map fun i ↦ ld2 (sbC + hdrW (15 + 2 * i))
def yInC : C2 := ld2 (sbC + hdrW (15 + 86))
def ownC : List C2 := (List.range 43).map fun i ↦ ld2 (pbC + 15 + 2 * i)
def ownYC : C2 := ld2 (pbC + 15 + 86)
def gateC : Cell := kc (pbC + 1)

/-- The deployed typed instance (WP KSA: `ksW := ksWOf lay`, the `KS` aliases' targets). -/
def tiOf (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOf lay, id, id, fun _ ↦ 0⟩

def pubCOf (lay : Lay) (y : ℕ) : Cell :=
  let l := y - pubBase (tiOf lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC
/-- The child stream groups its Merkle queries by depth. -/
def layerLink : BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlan opensP17 lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy** (the exporter's `famM lay 3` after `node6E`). -/
def famR : BM Unit :=
  layerLink >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

/-- **The deployed node circuit**: `node6E` (tree, sponge caller and link, typed), then `famR`, then CC on
`node6E`'s output cells (`ccGo`). -/
def famQ6 (lay : Lay) : BM Unit :=
  node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦ famR >>= fun _ ↦
    ccGo o lay ccbC gateC

/-- **The deployed program** on the layout `lay`. -/
def progQ6 (lay : Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6 lay)

/-- **The node's static Booleans over `opensP17` and the plan**: every opening's `0 < per` (`Asm.opens_per`) and
every plan grind `≤ 64` (`Dep.powG64B_P17`). -/
def nodeStaticB : Bool :=
  opensP17.all (fun o ↦ decide (0 < o.per)) &&
    Lvm6.Node.P6.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

def nodeStaticG (P : List Lvm6.Q.PE6) (O : List Lvm6.Q.Open6Q) : Bool :=
  O.all (fun o ↦ decide (0 < o.per)) &&
    P.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

theorem nodeStaticG_lit : nodeStaticG Lvm6.planP17 Lvm6.opensTabP17 = true := by decide +kernel

theorem nodeStaticB_true : nodeStaticB = true := by
  have hp : Lvm6.Node.P6 = Lvm6.planP17 := Lvm6.planOf_P17_eq
  have ho : opensP17 = Lvm6.opensTabP17 := Lvm6.Q.opensP17_eq
  have h := nodeStaticG_lit
  unfold nodeStaticG at h
  simpa only [nodeStaticB, hp, ho] using h

end Cells

/-- **LAY5's position-bit blocks** lie in `ccbC`'s `2^13` cells, in order and disjoint: level `j`'s block has
`128·(kq_j + 1)` cells (`kq` = 12, 6, 3 at `P17`). -/
theorem bOf_blocks : ∀ j < 3, bOf 0 j + 128 * ((lp j).kq + 1) ≤ (if j + 1 < 3 then bOf 0 (j + 1) else 2 ^ 13) := by
  decide

theorem bOf_add (B j : ℕ) : bOf B j = B + bOf 0 j := by
  simp [bOf]

end Lvm6.Node.Dep

end ScopeLvm6NodeDeploy
