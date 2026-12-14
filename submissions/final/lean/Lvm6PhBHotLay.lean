-- New for C12 (H+, shape B's one-hot lookup in place of the mini-bus): the lookup's static layout, the prover's
-- `r3mb::hot::HotLayout::of (tables_b …)` (`proto/b-hotwire` 620d261): where each copy's 24 read tables put their
-- rows (`2^12` row space) and its 115 seed blocks their entries (`2^12` index space), and the B-stack words they
-- read, and the copies' stack words (`soB`, `relW`, `parB`) with the deployed `P6`/`wa6`/`wv6`.
import Lvm6VTwBTabs
import Lvm6NodeTiQ

/-!
# The lookup's layout on the B stack

* The copies' stack words: `parB`, **`soB t`** (copy `t`'s stream window, `2^18·streamSlotB t`, slot 15 or 16;
  l35: its signature prefix is at `stB t`, lane 39), **`relW t y`** (P17 word `y` relocated to copy `t`), `waB`, `vB_stream`, `vB_cnt`, `vB_r0`–`vB_r6`, `relW_lt`,
  `relW_dvd`, `relW_align` (C29: `5 ≤ τ` on a block of `hotBlocksB`, `hot_of_read`), `relW_fit`, `alignW_parB`, the
  deployed `P6`, `wa6`, `wv6`, `base6_mbT`.
* The lookup's shape (`fs6::params`): `hotM = hotW = 12` row and index variables, `hotD = 4` chunks of
  `hotChunk = 3` bits, `copyLog = 11` (each copy owns half of each space), `ptrBase = 225·2^14` (the pointer
  column, `r3core::layout::b::PTR_BASE = counts_base(0)`, in copy A's count words), its grinds `gHotL = 4`,
  `gHotA = 1`, `gHotR = 3`.
* **`readsOf t`**, **`hotReads`**: the read tables `HotRead` (rows `u0 … u0 + 2^τ − 1`, cap read `k`, copy `t`;
  address `relW t (alignW P6 τ (wa6 k))`, value `relW t (alignW P6 τ (wv6 k))`, separator `sepOf t`), placed by
  decreasing height (a stable sort) from row `t·2^11`.
* **`entryWord j`**, **`idxOf j`**, **`sepE j`**: entry `j = t·2^11 + 16·blk + x` of seed block `blk < 115` has
  value word `stB t (16·seedBlocks6[blk] + x)` (l34; `soB t + …` below `2^17`), address `g^(sb + 16·seedBlocks6[blk] + x)` and separator `sepOf t`;
  every other entry (padding rows' `jPad = 2^12 − 1` among them) is `0`.
* Facts (by `decide` on the small lists): 24 read tables and 1,024 rows per copy, aligned and disjoint inside the
  copy's half; 115 seed blocks, so the seeded entries are each half's first 1,216 (`entryWord_isSome`) and `jPad`
  is not one; `ptrBase` is block `900`, at copy A's count words.
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm Lvm.M3 Lvm6.Node.Mb Lvm6.NodeB

/-! ## The copies' stack words -/

/-- Copy `t`'s mini-bus parameters on the B stack. -/
def parB (P : MbPar) (t : ℕ) : MbPar := { P with nu := 23, cnt0 := 225 * 2 ^ 14 + 8192 * t }

/-- Copy `t`'s stream window (`STREAM t` = slot `SPB.streamSlotB t`). -/
def soB (t : ℕ) : ℕ := 2 ^ 18 * SPB.streamSlotB t

/-- Every copy's stream window lies below slot `25`. -/
theorem soB_le (t : ℕ) : soB t ≤ 24 * 2 ^ 18 := by
  simp only [soB, SPB.streamSlotB]; split <;> omega

/-- The relocated word (`0` when unmapped). -/
def relW (t y : ℕ) : ℕ := (vB t y).getD 0

/-- Copy `t`'s read words: the clamped P17 word, relocated. -/
def waB (P : MbPar) (wa : ℕ → ℕ) (t k : ℕ) : ℕ := relW t (alignW P (capTaus6.getD k 0) (wa k))

set_option linter.deprecated false

theorem vB_stream (t : ℕ) {n : ℕ} (hn : n < 69632 ∨ (2 ^ 17 ≤ n ∧ n < 2 ^ 17 + 2 ^ 16)) :
    vB t (QD.streamIdx n) = some (stB t n) := by
  rw [show QD.streamIdx n = 33 * 2 ^ 18 + n by simp only [QD.streamIdx, QD.recSlot]; omega, vB_rec t hn]

theorem vB_cnt (t : ℕ) {n : ℕ} (hn : n < 8192) :
    vB t (41 * 2 ^ 18 + n) = some (225 * 2 ^ 14 + 8192 * t + n) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  exact congrArg some (by omega)

theorem vB_r1 {t y : ℕ} (h : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18) :
    vB t y = if y - 33 * 2 ^ 18 < 69632 ∨ (2 ^ 17 ≤ y - 33 * 2 ^ 18 ∧ y - 33 * 2 ^ 18 < 2 ^ 17 + 2 ^ 16) then
      some (stB t (y - 33 * 2 ^ 18)) else none := by
  unfold vB; rw [if_pos h]
theorem vB_r2 {t y : ℕ} (h : 17 * 2 ^ 19 ≤ y ∧ y < 18 * 2 ^ 19) :
    vB t y = some ((y - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t +
      2 ^ 14 * (let s := (y - 17 * 2 ^ 19) / 2 ^ 13; if s < 25 then s else 75 + s)) := by
  unfold vB; rw [if_neg (by omega), if_pos h]
theorem vB_r3 {t y : ℕ} (h : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20) :
    vB t y = if (y - 9 * 2 ^ 20) / 2 ^ 16 = 15 then none else if comDead t (y - 9 * 2 ^ 20) = true then none
      else some (comB t (y - 9 * 2 ^ 20)) := by
  unfold vB; rw [if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r4 {t y : ℕ} (h : 40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18) :
    vB t y = some ((y - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (200 + (y - 40 * 2 ^ 18) / 2 ^ 13)) := by
  unfold vB; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r5 {t y : ℕ} (h : 41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192) :
    vB t y = some (y - 41 * 2 ^ 18 + (225 * 2 ^ 14 + 8192 * t)) := by
  unfold vB; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r6 {t y : ℕ} (h : 42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18) :
    vB t y = some ((y - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (1824 + (y - 42 * 2 ^ 18) / 2 ^ 10)) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r0 {t y : ℕ} (h1 : ¬ (33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18)) (h2 : ¬ (17 * 2 ^ 19 ≤ y ∧ y < 18 * 2 ^ 19))
    (h3 : ¬ (9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20)) (h4 : ¬ (40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18))
    (h5 : ¬ (41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192)) (h6 : ¬ (42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18)) :
    vB t y = none := by
  unfold vB; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

theorem relW_lt {t y : ℕ} (ht : t < 2) : (vB t y).getD 0 < 2 ^ 23 := by
  by_cases h1 : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18
  · rw [vB_r1 h1]; split_ifs with h
    · rw [Option.getD_some]; unfold stB SPB.streamSlotB; split_ifs <;> omega
    · rw [Option.getD_none]; norm_num
  by_cases h2 : 17 * 2 ^ 19 ≤ y ∧ y < 18 * 2 ^ 19
  · rw [vB_r2 h2, Option.getD_some]
    dsimp only
    have a := Nat.mod_lt (y - 17 * 2 ^ 19) (show 0 < 2 ^ 13 by norm_num)
    have b : (y - 17 * 2 ^ 19) / 2 ^ 13 < 2 ^ 6 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    generalize (y - 17 * 2 ^ 19) % 2 ^ 13 = r at *
    generalize (y - 17 * 2 ^ 19) / 2 ^ 13 = s at *
    split_ifs <;> omega
  by_cases h3 : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20
  · rw [vB_r3 h3]; split_ifs with h hdead
    · rw [Option.getD_none]; norm_num
    · rw [Option.getD_none]; norm_num
    · rw [Option.getD_some]; unfold comB; split_ifs <;> omega
  by_cases h4 : 40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18
  · rw [vB_r4 h4, Option.getD_some]
    have a := Nat.mod_lt (y - 40 * 2 ^ 18) (show 0 < 2 ^ 13 by norm_num)
    have b : (y - 40 * 2 ^ 18) / 2 ^ 13 < 2 ^ 5 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    generalize (y - 40 * 2 ^ 18) % 2 ^ 13 = r at *
    generalize (y - 40 * 2 ^ 18) / 2 ^ 13 = s at *
    omega
  by_cases h5 : 41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192
  · rw [vB_r5 h5, Option.getD_some]; omega
  by_cases h6 : 42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18
  · rw [vB_r6 h6, Option.getD_some]
    have a := Nat.mod_lt (y - 42 * 2 ^ 18) (show 0 < 2 ^ 10 by norm_num)
    have b : (y - 42 * 2 ^ 18) / 2 ^ 10 < 2 ^ 8 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    generalize (y - 42 * 2 ^ 18) % 2 ^ 10 = r at *
    generalize (y - 42 * 2 ^ 18) / 2 ^ 10 = s at *
    omega
  rw [vB_r0 h1 h2 h3 h4 h5 h6, Option.getD_none]; norm_num

/-- C29: every relocated word leaves room for a block of `2^6` words below `2^23` (no alignment needed). -/
theorem relW_lt6 {t y : ℕ} (ht : t < 2) : (vB t y).getD 0 + 2 ^ 6 ≤ 2 ^ 23 := by
  by_cases h1 : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18
  · rw [vB_r1 h1]; split_ifs with h
    · rw [Option.getD_some]; unfold stB SPB.streamSlotB; split_ifs <;> omega
    · rw [Option.getD_none]; norm_num
  by_cases h2 : 17 * 2 ^ 19 ≤ y ∧ y < 18 * 2 ^ 19
  · rw [vB_r2 h2, Option.getD_some]
    dsimp only
    have a := Nat.mod_lt (y - 17 * 2 ^ 19) (show 0 < 2 ^ 13 by norm_num)
    have b : (y - 17 * 2 ^ 19) / 2 ^ 13 < 2 ^ 6 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    generalize (y - 17 * 2 ^ 19) % 2 ^ 13 = r at *
    generalize (y - 17 * 2 ^ 19) / 2 ^ 13 = s at *
    split_ifs <;> omega
  by_cases h3 : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20
  · rw [vB_r3 h3]; split_ifs with h hdead
    · rw [Option.getD_none]; norm_num
    · rw [Option.getD_none]; norm_num
    · rw [Option.getD_some]; unfold comB; split_ifs <;> omega
  by_cases h4 : 40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18
  · rw [vB_r4 h4, Option.getD_some]
    have a := Nat.mod_lt (y - 40 * 2 ^ 18) (show 0 < 2 ^ 13 by norm_num)
    have b : (y - 40 * 2 ^ 18) / 2 ^ 13 < 2 ^ 5 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    generalize (y - 40 * 2 ^ 18) % 2 ^ 13 = r at *
    generalize (y - 40 * 2 ^ 18) / 2 ^ 13 = s at *
    omega
  by_cases h5 : 41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192
  · rw [vB_r5 h5, Option.getD_some]; omega
  by_cases h6 : 42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18
  · rw [vB_r6 h6, Option.getD_some]
    have a := Nat.mod_lt (y - 42 * 2 ^ 18) (show 0 < 2 ^ 10 by norm_num)
    have b : (y - 42 * 2 ^ 18) / 2 ^ 10 < 2 ^ 8 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    generalize (y - 42 * 2 ^ 18) % 2 ^ 10 = r at *
    generalize (y - 42 * 2 ^ 18) / 2 ^ 10 = s at *
    omega
  rw [vB_r0 h1 h2 h3 h4 h5 h6, Option.getD_none]; norm_num

/-- C29: `vB` keeps `d ∣ 64`-alignment outside the `com` pages; on a `com` word it needs `d ∣ 16` or a block of
`hotBlocksB` (16-word pages). -/
theorem relW_dvd (t : ℕ) {y d : ℕ} (hd : d ∣ 64) (hy : d ∣ y)
    (hh : d ∣ 16 ∨ (y - 9 * 2 ^ 20) / 2 ^ 6 ∈ hotBlocksB) : d ∣ (vB t y).getD 0 := by
  have p : ∀ k, 6 ≤ k → d ∣ 2 ^ k := fun k hk ↦
    hd.trans (by simpa using (Nat.pow_dvd_pow 2 hk : 2 ^ 6 ∣ 2 ^ k))
  have m : ∀ c k, 6 ≤ k → d ∣ c * 2 ^ k := fun c k hk ↦ Dvd.dvd.mul_left (p k hk) c
  have m' : ∀ c k, 6 ≤ k → d ∣ 2 ^ k * c := fun c k hk ↦ Dvd.dvd.mul_right (p k hk) c
  by_cases h1 : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18
  · rw [vB_r1 h1]; split_ifs with h
    · rw [Option.getD_some]; unfold stB; split_ifs
      · exact Nat.dvd_add (Nat.dvd_sub hy (m _ _ (by norm_num))) (m' _ _ (by norm_num))
      · exact Nat.dvd_add (Nat.dvd_add (m _ _ (by norm_num)) (m' _ _ (by norm_num)))
          (Nat.dvd_sub (Nat.dvd_sub hy (m _ _ (by norm_num))) (p 17 (by norm_num)))
    · rw [Option.getD_none]; exact dvd_zero d
  by_cases h2 : 17 * 2 ^ 19 ≤ y ∧ y < 18 * 2 ^ 19
  · rw [vB_r2 h2, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff (p 13 (by norm_num))).mpr
      (Nat.dvd_sub hy (m _ _ (by norm_num)))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))
  by_cases h3 : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20
  · rw [vB_r3 h3]; split_ifs with h hdead
    · rw [Option.getD_none]; exact dvd_zero d
    · rw [Option.getD_none]; exact dvd_zero d
    · rw [Option.getD_some]
      have hy' : d ∣ y - 9 * 2 ^ 20 := Nat.dvd_sub hy (m _ _ (by norm_num))
      unfold comB
      split_ifs with hc
      · exact Nat.dvd_add (Dvd.dvd.mul_right hd _) ((Nat.dvd_mod_iff (by simpa using hd)).mpr hy')
      · have h32 : d ∣ 16 := hh.resolve_right hc
        exact Nat.dvd_add (Dvd.dvd.mul_right (by simpa using h32) _) ((Nat.dvd_mod_iff (by simpa using h32)).mpr hy')
  by_cases h4 : 40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18
  · rw [vB_r4 h4, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff (p 13 (by norm_num))).mpr
      (Nat.dvd_sub hy (m _ _ (by norm_num)))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))
  by_cases h5 : 41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192
  · rw [vB_r5 h5, Option.getD_some]
    refine Nat.dvd_add (Nat.dvd_sub hy (m _ _ (by norm_num))) ?_
    exact Nat.dvd_add (m _ _ (by norm_num)) (hd.trans ⟨128 * t, by ring⟩)
  by_cases h6 : 42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18
  · rw [vB_r6 h6, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff (p 10 (by norm_num))).mpr
      (Nat.dvd_sub hy (m _ _ (by norm_num)))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))
  rw [vB_r0 h1 h2 h3 h4 h5 h6, Option.getD_none]
  exact dvd_zero d

/-- **`vB` lands a block of `2^τ ≤ 2^6` words below `2^23`.** -/
theorem relW_fit {t τ y : ℕ} (ht : t < 2) (hτ : τ ≤ 6) : relW t y + 2 ^ τ ≤ 2 ^ 23 := by
  have h := relW_lt6 (y := y) ht
  have : 2 ^ τ ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hτ
  unfold relW; omega

/-- **`vB` keeps alignment** (`τ ≤ 4`, or `5 ≤ τ` on a block of `hotBlocksB`) and lands below `2^23`. -/
theorem relW_align {t τ y : ℕ} (ht : t < 2) (hτ : τ ≤ 6) (hy : 2 ^ τ ∣ y)
    (hh : τ ≤ 4 ∨ (y - 9 * 2 ^ 20) / 2 ^ 6 ∈ hotBlocksB) :
    2 ^ τ ∣ relW t y ∧ relW t y + 2 ^ τ ≤ 2 ^ 23 := by
  have hd : 2 ^ τ ∣ 64 := by simpa using (Nat.pow_dvd_pow 2 hτ : 2 ^ τ ∣ 2 ^ 6)
  have hh' : 2 ^ τ ∣ 16 ∨ (y - 9 * 2 ^ 20) / 2 ^ 6 ∈ hotBlocksB := hh.imp_left fun h5 ↦ by
    simpa using (Nat.pow_dvd_pow 2 h5 : 2 ^ τ ∣ 2 ^ 4)
  exact ⟨relW_dvd t hd hy hh', relW_fit ht hτ⟩

theorem alignW_parB (P : MbPar) (t : ℕ) {τ w : ℕ} (h : 2 ^ τ ∣ w ∧ w + 2 ^ τ ≤ 2 ^ 23) :
    alignW (parB P t) τ w = w := by
  unfold alignW; rw [if_pos (by simpa [parB] using h)]

/-! ## The deployed tables -/

/-- The deployed mini-bus parameters (`mbPar6` at the deployed layout `layQ6`). -/
abbrev P6 : MbPar := Lvm6.Node.Dep.mbPar6 Lvm6.Node.LayQ.layQ6
/-- Cap read `k`'s address word on the P17 stack (`capWords6`' first component). -/
abbrev wa6 (k : ℕ) : ℕ := ((capWords6 P6 (Lvm6.Node.Dep.progR Lvm6.Node.LayQ.layQ6) Lvm6.Node.LayQ.layQ6).getD k (0, 0)).1
/-- Cap read `k`'s value word on the P17 stack (`capWords6`' second component). -/
abbrev wv6 (k : ℕ) : ℕ := ((capWords6 P6 (Lvm6.Node.Dep.progR Lvm6.Node.LayQ.layQ6) Lvm6.Node.LayQ.layQ6).getD k (0, 0)).2

/-- The deployed instance's P17 tables are `mbTOf6` at the deployed parameters and cap words. -/
theorem base6_mbT : V.base6.Ti.mbT = mbTOf6 P6 wa6 wv6 := by
  have e : V.base6.Ti = Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 := Lvm6.Node.Ti.tiOfLM_eq _ rfl
  rw [e, Lvm6.Node.Ti.tiOfL_mbT]

/-- C29: a height-5 or height-6 cap read's address and value blocks are blocks of `hotBlocksB`. -/
theorem hot_of_read {k : ℕ} (hk : k < capTaus6.length) (h6 : 5 ≤ capTaus6[k]) :
    (alignW P6 capTaus6[k] (wa6 k) - 9 * 2 ^ 20) / 2 ^ 6 ∈ hotBlocksB ∧
      (alignW P6 capTaus6[k] (wv6 k) - 9 * 2 ^ 20) / 2 ^ 6 ∈ hotBlocksB := by
  have hg := mbTOf6_get_read P6 wa6 wv6 hk
  rw [← base6_mbT] at hg
  have hm := List.mem_of_getElem? hg
  constructor <;> refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩ <;> simp [QTyped.readTab, h6]

/-! ## The lookup's shape (`fs6::params::HOT_*`, `r3core::layout::b::PTR_BASE`) -/

/-- The lookup's row variables: `2^12` read rows (`HOT_M`). -/
abbrev hotM : ℕ := 12

/-- The lookup's index variables: `2^12` entries (`HOT_W`). -/
abbrev hotW : ℕ := 12

/-- The number of one-hot chunks of a pointer word (`HOT_D`). -/
abbrev hotD : ℕ := 4

/-- The bits of an entry index per chunk (`HOT_CHUNK`): chunk `i` is one-hot over `2^3` bits. -/
abbrev hotChunk : ℕ := 3

/-- Each copy's half of the row space and of the index space: `2^11` (`r3mb::hot::COPY_LOG`). -/
abbrev copyLog : ℕ := 11

/-- The entry padding rows point at (`J_PAD`), past copy B's seeds. -/
abbrev jPad : ℕ := 2 ^ hotW - 1

/-- The pointer column's first word on the B stack (`PTR_BASE = counts_base(0)`). -/
abbrev ptrBase : ℕ := 225 * 2 ^ 14

/-- The pointer column as a block of `2^hotM` words: block `900`. -/
abbrev ptrBlk : ℕ := ptrBase / 2 ^ hotM

/-- The link group's grind (`G_HOT_LINK`; `c = hotM + 1 = 13`). -/
abbrev gHotL : ℕ := 4

/-- The one-hot coefficients' grind (`G_HOT_ALPHA`; `c = 1`). -/
abbrev gHotA : ℕ := 1

/-- The row rounds' grind (`G_HOT_ROW`; `c = hotD + 1 = 5`). -/
abbrev gHotR : ℕ := 3

/-- The shape's consistency (`fs6::params` and `r3mb::hot` asserts): the chunks cover the index bits, each copy
owns half of each space, the pointer column is `2^hotM`-aligned and lies in copy A's `8192` count words. -/
theorem hotShape_ok : hotD * hotChunk = hotW ∧ copyLog + 1 = hotM ∧ copyLog + 1 = hotW ∧
    ptrBase % 2 ^ hotM = 0 ∧ ptrBlk = 900 ∧ ptrBase = (parB P6 0).cnt0 ∧ 2 ^ hotM ≤ 8192 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- The grinds are the least that admit their groups (`8 c ≤ 7·2^g`, `fs6::params::grind_for`). -/
theorem hotGrinds_least :
    8 * (hotM + 1) ≤ 7 * 2 ^ gHotL ∧ ¬ 8 * (hotM + 1) ≤ 7 * 2 ^ (gHotL - 1) ∧
    8 * 1 ≤ 7 * 2 ^ gHotA ∧ ¬ 8 * 1 ≤ 7 * 2 ^ (gHotA - 1) ∧
    8 * (hotD + 1) ≤ 7 * 2 ^ gHotR ∧ ¬ 8 * (hotD + 1) ≤ 7 * 2 ^ (gHotR - 1) := by
  decide

/-! ## The read tables (`HotLayout::of`'s `reads`) -/

/-- Copy `t`'s separator: `g^3` for copy A, `g^5` for copy B (the relocated `K` separator, `sepOf_eq`). -/
def sepOf (t : ℕ) : FK := if t = 0 then FK.x ^ 3 else FK.x ^ 5

/-- `sepOf` is copy `t`'s relocated separator `V.sepMapB t g^3` (what `V.tabsB`'s keys carry). -/
theorem sepOf_eq {t : ℕ} (ht : t < 2) : sepOf t = V.sepMapB t (FK.x ^ 3) := by
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [sepOf, V.sepMapB]

/-- A read table of the lookup: rows `u0 … u0 + 2^τ − 1` of the row space hold copy `t`'s cap read `k`. -/
structure HotRead where
  /-- The first row. -/
  u0 : ℕ
  /-- The log-height. -/
  τ : ℕ
  /-- The cap read (`capTaus6`' index). -/
  k : ℕ
  /-- The copy. -/
  t : ℕ
deriving DecidableEq, Repr

/-- A read table's address column on the B stack: copy `t`'s relocated, clamped word of cap read `k`. -/
def HotRead.addr (r : HotRead) : ℕ := relW r.t (alignW P6 r.τ (wa6 r.k))

/-- A read table's value column on the B stack. -/
def HotRead.val (r : HotRead) : ℕ := relW r.t (alignW P6 r.τ (wv6 r.k))

/-- A read table's separator. -/
def HotRead.sep (r : HotRead) : FK := sepOf r.t

/-- The cap reads by decreasing height, ties in cap order: the stable insertion sort, as Rust's stable
`sort_by_key(Reverse(τ))` (`readOrder_perm`, `readOrder_sorted`). -/
def readOrder : List ℕ :=
  (List.range capTaus6.length).insertionSort fun a b ↦ capTaus6.getD b 0 ≤ capTaus6.getD a 0

/-- Copy `t`'s read tables in the order `ks`, from row offset `u` of the copy's half (`HotLayout::of`'s loop). -/
def placeReads (t : ℕ) : List ℕ → ℕ → List HotRead
  | [], _ => []
  | k :: ks, u => ⟨t * 2 ^ copyLog + u, capTaus6.getD k 0, k, t⟩ :: placeReads t ks (u + 2 ^ capTaus6.getD k 0)

/-- **Copy `t`'s read tables**, placed by decreasing height from row `t·2^11`. -/
def readsOf (t : ℕ) : List HotRead := placeReads t readOrder 0

/-- **The lookup's read tables**: copy A's, then copy B's. -/
def hotReads : List HotRead := readsOf 0 ++ readsOf 1

/-! ## The entries (`HotLayout::of`'s `seeds`) -/

/-- Entry `j`'s value word on the B stack when `j = t·2^11 + 16·blk + x` is a seeded entry (`t < 2`,
`blk < 115`): copy `t`'s stream cell `16·seedBlocks6[blk] + x` (at `stB t`); `none` otherwise. -/
def entryWord (j : ℕ) : Option ℕ :=
  let t := j / 2 ^ copyLog; let blk := j % 2 ^ copyLog / 2 ^ mbBlk6; let x := j % 2 ^ mbBlk6
  if t < 2 ∧ blk < seedBlocks6.length then some (stB t (2 ^ mbBlk6 * seedBlocks6.getD blk 0 + x)) else none

/-- Entry `j`'s fixed address: `g^(sb + 16·seedBlocks6[blk] + x)` on a seeded entry (the seed table's fixed column,
`InArr.tab` at `seedArr6 P6`), `0` otherwise. -/
def idxOf (j : ℕ) : FK :=
  if (entryWord j).isSome then
    FK.x ^ (P6.sb + 2 ^ mbBlk6 * seedBlocks6.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 + j % 2 ^ mbBlk6)
  else 0

/-- Entry `j`'s separator: its copy's on a seeded entry, `0` otherwise. -/
def sepE (j : ℕ) : FK := if (entryWord j).isSome then sepOf (j / 2 ^ copyLog) else 0

/-! ## Layout facts -/

/-- The cap reads (`capTaus6`): 32 of them. -/
theorem capTaus6_length : capTaus6.length = 24 := mbStatic6.nReads

/-- The seed blocks (`seedBlocks6`): 115 of them. -/
theorem seedBlocks6_length : seedBlocks6.length = 115 := mbStatic6.nSeeds

/-- The read order holds every cap read once. -/
theorem readOrder_perm : readOrder.Perm (List.range capTaus6.length) := List.perm_insertionSort _ _

/-- The read order is by decreasing height, ties in cap order: with `readOrder_perm`, this determines it as the
stable sort of `0 … 39` by decreasing `τ` (the strict order below is total on distinct indices). -/
theorem readOrder_sorted : readOrder.Pairwise fun a b ↦
    capTaus6.getD b 0 < capTaus6.getD a 0 ∨ (capTaus6.getD a 0 = capTaus6.getD b 0 ∧ a < b) := by
  decide +kernel

/-- The heights of placed tables are their cap reads' heights, whatever the copy and the start. -/
theorem placeReads_τ (t : ℕ) : ∀ (ks : List ℕ) (u : ℕ),
    (placeReads t ks u).map HotRead.τ = ks.map (capTaus6.getD · 0)
  | [], _ => rfl
  | k :: ks, u => by simp only [placeReads, List.map_cons, placeReads_τ t ks]

/-- Each copy has 24 read tables over 1,024 rows, which fit its half (`2^11` rows). -/
theorem readsOf_rows (t : ℕ) : (readsOf t).length = 24 ∧ ((readsOf t).map fun r ↦ 2 ^ r.τ).sum = 1024 ∧
    1024 ≤ 2 ^ copyLog := by
  have h : (readsOf t).map HotRead.τ = readOrder.map (capTaus6.getD · 0) := placeReads_τ t readOrder 0
  have hs : ((readsOf t).map fun r ↦ 2 ^ r.τ) = ((readsOf t).map HotRead.τ).map (2 ^ ·) := (List.map_map ..).symm
  rw [← List.length_map HotRead.τ, hs, h]
  decide +kernel

/-- The read tables: each starts at a multiple of its height, ends inside its copy's half, and they are disjoint and
in row order. -/
theorem hotReads_placed :
    hotReads.all (fun r ↦ r.u0 % 2 ^ r.τ == 0 && decide (r.u0 + 2 ^ r.τ ≤ (r.t + 1) * 2 ^ copyLog)) = true ∧
    hotReads.Pairwise (fun a b ↦ a.u0 + 2 ^ a.τ ≤ b.u0) := by
  decide +kernel

/-- **The seeded entries**: in each copy's half, the first `16·115 = 1,216` entries (`2·1,216 = 2,432` in all). -/
theorem entryWord_isSome {j : ℕ} (hj : j < 2 ^ hotW) :
    (entryWord j).isSome ↔ j % 2 ^ copyLog < 2 ^ mbBlk6 * seedBlocks6.length := by
  have ht : j / 2 ^ copyLog < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [hotW, copyLog] using hj
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul (by positivity)]
  simp [entryWord, ht]

/-- The entry padding rows point at is not seeded (so its triple is `(0, 0, 0)`). -/
theorem entryWord_jPad : entryWord jPad = none :=
  Option.not_isSome_iff_eq_none.mp <| (entryWord_isSome (by decide)).not.mpr <| by
    rw [seedBlocks6_length]; decide

end Lvm6.PhBTab
