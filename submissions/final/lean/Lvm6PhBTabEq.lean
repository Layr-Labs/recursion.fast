-- New for H6 (shape B, helper L1d): L3's doubled tables `V.tabsB` (the prover's `r3mb::tables_b`: every committed
-- column relocated by `vB t`, copy B's separators `g^3 → g^5`) are L1b's parameter form `mbTBOf` at the copies'
-- placements, so `mbRead_seededBA/BB` apply to them (risk (b) of L1c's round-9 handoff).
import Lvm6NodeBGood
import Lvm6PhBMbSplit

/-!
# `V.tabsB = mbTBOf …`

* `parB P t` (`C_main` of `2^23` words, counts at `cnt0B + 8192 t = 2^21 + 2^16 + 8192 t`),
  `soB t = 2^18 (14 + t)` (STREAM t),
  `relW t y = (vB t y).getD 0`, `waB P wa t k = relW t (alignW P τ_k (wa k))`.
* `vB_stream`, `vB_cnt`, **`relW_align`** (`vB t` keeps `2^τ`-alignment, `τ ≤ 6`, and lands below `2^23`).
* `reloc_seed`, `reloc_read`, **`map_reloc`**: copy `t`'s relocated tables are `mbTOfS (parB P t) (soB t) …` with
  separator `sepMapB t g^3`.
* **`tabsB_eq : V.tabsB = mbTBOf PA PB (soB 0) (soB 1) waA wvA waB wvB`** at the deployed `mbPar6 layQ6`.
* Risk (a): every deployed key has separator `g^3` (`K` memory only), so `sepMapB`'s `g^4 → g^6` branch is unused.
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm Lvm.M3 Lvm6.Node.Mb Lvm6.MbB Lvm6.NodeB

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-- Copy `t`'s mini-bus parameters on the B stack. -/
def parB (P : MbPar) (t : ℕ) : MbPar := { P with nu := 23, cnt0 := 2 ^ 21 + 2 ^ 16 + 8192 * t }

/-- Copy `t`'s stream window (`STREAM t` = slot `14 + t`). -/
def soB (t : ℕ) : ℕ := 2 ^ 18 * (14 + t)

/-- The relocated word (`0` when unmapped). -/
def relW (t y : ℕ) : ℕ := (vB t y).getD 0

/-- Copy `t`'s read words: the clamped P17 word, relocated. -/
def waB (P : MbPar) (wa : ℕ → ℕ) (t k : ℕ) : ℕ := relW t (alignW P (capTaus6.getD k 0) (wa k))

set_option linter.deprecated false

theorem vB_stream (t : ℕ) {n : ℕ} (hn : n < 2 ^ 18) :
    vB t (QD.streamIdx n) = some (soB t + n) := by
  rw [show QD.streamIdx n = 33 * 2 ^ 18 + n by simp only [QD.streamIdx, QD.recSlot]; omega, vB_rec t hn, soB]
  congr 1; omega

theorem vB_cnt (t : ℕ) {n : ℕ} (hn : n < 8192) :
    vB t (41 * 2 ^ 18 + n) = some (2 ^ 21 + 2 ^ 16 + 8192 * t + n) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  exact congrArg some (by omega)


theorem vB_r1 {t y : ℕ} (h : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18) :
    vB t y = some (y - 33 * 2 ^ 18 + 2 ^ 18 * (14 + t)) := by
  unfold vB; rw [if_pos h]
theorem vB_r2 {t y : ℕ} (h : 17 * 2 ^ 19 ≤ y ∧ y < 17 * 2 ^ 19 + 50 * 2 ^ 13) :
    vB t y = some ((y - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * spSlotB ((y - 17 * 2 ^ 19) / 2 ^ 13) +
      2 ^ 21 * 2) := by
  unfold vB; rw [if_neg (by omega), if_pos h]
theorem vB_r3 {t y : ℕ} (h : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20) :
    vB t y = some (y - 9 * 2 ^ 20 + 2 ^ 20 * t) := by
  unfold vB; rw [if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r4 {t y : ℕ} (h : 40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18) :
    vB t y = some ((y - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (192 + (y - 40 * 2 ^ 18) / 2 ^ 13)) := by
  unfold vB; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r5 {t y : ℕ} (h : 41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192) :
    vB t y = some (y - 41 * 2 ^ 18 + (2 ^ 21 + 2 ^ 16 + 8192 * t)) := by
  unfold vB; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r6 {t y : ℕ} (h : 42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18) :
    vB t y = some ((y - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (2 ^ 10 + (y - 42 * 2 ^ 18) / 2 ^ 10)) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem vB_r0 {t y : ℕ} (h1 : ¬ (33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18))
    (h2 : ¬ (17 * 2 ^ 19 ≤ y ∧ y < 17 * 2 ^ 19 + 50 * 2 ^ 13))
    (h3 : ¬ (9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20)) (h4 : ¬ (40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18))
    (h5 : ¬ (41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192)) (h6 : ¬ (42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18)) :
    vB t y = none := by
  unfold vB; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

theorem relW_lt {t y : ℕ} (ht : t < 2) : (vB t y).getD 0 < 2 ^ 23 := by
  by_cases h1 : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18
  · rw [vB_r1 h1, Option.getD_some]; omega
  by_cases h2 : 17 * 2 ^ 19 ≤ y ∧ y < 17 * 2 ^ 19 + 50 * 2 ^ 13
  · rw [vB_r2 h2, Option.getD_some]
    have a := Nat.mod_lt (y - 17 * 2 ^ 19) (show 0 < 2 ^ 13 by norm_num)
    have b : (y - 17 * 2 ^ 19) / 2 ^ 13 < 50 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    unfold spSlotB
    generalize (y - 17 * 2 ^ 19) % 2 ^ 13 = r at *
    generalize (y - 17 * 2 ^ 19) / 2 ^ 13 = s at *
    omega
  by_cases h3 : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20
  · rw [vB_r3 h3, Option.getD_some]; omega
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

theorem relW_dvd (t : ℕ) {y d : ℕ} (hd : d ∣ 64) (hy : d ∣ y) : d ∣ (vB t y).getD 0 := by
  have p : ∀ k, 6 ≤ k → d ∣ 2 ^ k := fun k hk ↦
    hd.trans (by simpa using (Nat.pow_dvd_pow 2 hk : 2 ^ 6 ∣ 2 ^ k))
  have m : ∀ c k, 6 ≤ k → d ∣ c * 2 ^ k := fun c k hk ↦ Dvd.dvd.mul_left (p k hk) c
  have m' : ∀ c k, 6 ≤ k → d ∣ 2 ^ k * c := fun c k hk ↦ Dvd.dvd.mul_right (p k hk) c
  by_cases h1 : 33 * 2 ^ 18 ≤ y ∧ y < 34 * 2 ^ 18
  · rw [vB_r1 h1, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_sub hy (m _ _ (by norm_num))) (m' _ _ (by norm_num))
  by_cases h2 : 17 * 2 ^ 19 ≤ y ∧ y < 17 * 2 ^ 19 + 50 * 2 ^ 13
  · rw [vB_r2 h2, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff (p 13 (by norm_num))).mpr
      (Nat.dvd_sub hy (m _ _ (by norm_num)))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))
  by_cases h3 : 9 * 2 ^ 20 ≤ y ∧ y < 10 * 2 ^ 20
  · rw [vB_r3 h3, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_sub hy (m _ _ (by norm_num))) (m' _ _ (by norm_num))
  by_cases h4 : 40 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18
  · rw [vB_r4 h4, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff (p 13 (by norm_num))).mpr
      (Nat.dvd_sub hy (m _ _ (by norm_num)))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))
  by_cases h5 : 41 * 2 ^ 18 ≤ y ∧ y < 41 * 2 ^ 18 + 8192
  · rw [vB_r5 h5, Option.getD_some]
    refine Nat.dvd_add (Nat.dvd_sub hy (m _ _ (by norm_num))) ?_
    exact Nat.dvd_add (Nat.dvd_add (p 21 (by norm_num)) (p 16 (by norm_num))) (hd.trans ⟨128 * t, by ring⟩)
  by_cases h6 : 42 * 2 ^ 18 ≤ y ∧ y < 43 * 2 ^ 18
  · rw [vB_r6 h6, Option.getD_some]
    exact Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff (p 10 (by norm_num))).mpr
      (Nat.dvd_sub hy (m _ _ (by norm_num)))) (m' _ _ (by norm_num))) (m' _ _ (by norm_num))
  rw [vB_r0 h1 h2 h3 h4 h5 h6, Option.getD_none]
  exact dvd_zero d

/-- **`vB` keeps alignment** (`τ ≤ 6`) and lands below `2^23`. -/
theorem relW_align {t τ y : ℕ} (ht : t < 2) (hτ : τ ≤ 6) (hy : 2 ^ τ ∣ y) :
    2 ^ τ ∣ relW t y ∧ relW t y + 2 ^ τ ≤ 2 ^ 23 := by
  have hd : 2 ^ τ ∣ 64 := by simpa using (Nat.pow_dvd_pow 2 hτ : 2 ^ τ ∣ 2 ^ 6)
  have h1 := relW_dvd t hd hy
  have h2 := relW_lt (y := y) ht
  refine ⟨h1, ?_⟩
  unfold relW
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ : 2 ^ τ ∣ 2 ^ 23 := Nat.pow_dvd_pow 2 (by omega)
  have hpos : 0 < 2 ^ τ := by positivity
  rw [hu] at h2 ⊢
  rw [hv] at h2 ⊢
  have huv : u < v := lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
  nlinarith

/-! ## Copy `t`'s relocated tables in parameter form -/

theorem tab_ext {a b : Tab} (h1 : a.τ = b.τ) (h2 : a.cols = b.cols) (h3 : a.cons = b.cons) (h4 : a.reads = b.reads)
    (h5 : a.seeds = b.seeds) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

theorem alignW_parB (P : MbPar) (t : ℕ) {τ w : ℕ} (h : 2 ^ τ ∣ w ∧ w + 2 ^ τ ≤ 2 ^ 23) :
    alignW (parB P t) τ w = w := by
  unfold alignW; rw [if_pos (by simpa [parB] using h)]

variable (P : MbPar) (t : ℕ) (s : FK) (hs : V.sepMapB t (FK.x ^ 3) = s)
include hs

/-- A relocated seed table. -/
theorem reloc_seed (hc : P.cnt0 = 41 * 2 ^ 18) {i q : ℕ} (hi : i < 101) (hq : q < 2 ^ 14) :
    V.relocTabB t (seedArr6 P i q).tab = withSep s (seedArrS (parB P t) (soB t) i q).tab := by
  have e1 : (vB t (QD.streamIdx (2 ^ mbBlk6 * q))).getD 0 = soB t + 2 ^ mbBlk6 * q := by
    rw [vB_stream t (by simp only [mbBlk6]; omega)]; rfl
  have e2 : (vB t (fin6 P i)).getD 0 = fin6 (parB P t) i := by
    rw [show fin6 P i = 41 * 2 ^ 18 + 2 ^ mbBlk6 * i by simp only [fin6, hc],
      vB_cnt t (by simp only [mbBlk6]; omega)]
    simp only [fin6, parB, Option.getD_some]
  refine tab_ext rfl ?_ rfl rfl ?_
  · simp only [V.relocTabB, withSep, InArr.tab, seedArr6, seedArrS, InArr.vcols, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, V.relocColB]
    rw [e1, e2]; rfl
  · simp only [V.relocTabB, withSep, InArr.tab, seedArr6, seedArrS, List.map_cons, List.map_nil,
      List.length_singleton]
    rw [show Lvm.Loop.sep .K = FK.x ^ 3 from rfl, hs]

/-- A relocated read table. -/
theorem reloc_read (hc : P.cnt0 = 41 * 2 ^ 18) (hν : 6 ≤ P.nu) (ht : t < 2) (wa wv : ℕ → ℕ) {τ k : ℕ} (hτ : τ ≤ 6)
    (hk : k < 40) (hτk : capTaus6.getD k 0 = τ) :
    V.relocTabB t (QTyped.readTab τ (alignW P τ (wa k)) (alignW P τ (wv k)) (cnt6 P k)) =
      withSep s (QTyped.readTab τ (alignW (parB P t) τ (waB P wa t k)) (alignW (parB P t) τ (waB P wv t k))
        (cnt6 (parB P t) k)) := by
  have hal := alignW_ok P (hτ.trans hν)
  have ea : alignW (parB P t) τ (waB P wa t k) = relW t (alignW P τ (wa k)) := by
    unfold waB; rw [hτk]; exact alignW_parB P t (relW_align ht hτ (hal _).1)
  have ev : alignW (parB P t) τ (waB P wv t k) = relW t (alignW P τ (wv k)) := by
    unfold waB; rw [hτk]; exact alignW_parB P t (relW_align ht hτ (hal _).1)
  have ec : (vB t (cnt6 P k)).getD 0 = cnt6 (parB P t) k := by
    rw [show cnt6 P k = 41 * 2 ^ 18 + (2 ^ 12 + 2 ^ mbτMax * k) by simp only [cnt6, hc]; omega,
      vB_cnt t (by simp only [mbτMax]; omega)]
    simp only [cnt6, parB, Option.getD_some]; omega
  rw [ea, ev]
  refine tab_ext rfl ?_ rfl ?_ rfl
  · simp only [V.relocTabB, withSep, QTyped.readTab, List.map_cons, List.map_nil, V.relocColB]
    rw [ec]; rfl
  · simp only [V.relocTabB, withSep, QTyped.readTab, QTyped.readKey, List.map_cons, List.map_nil]
    rw [show Lvm.Loop.sep .K = FK.x ^ 3 from rfl, hs]

/-- **Copy `t`'s relocated tables** are `mbTOfS (parB P t) (soB t) …` with separator `s`. -/
theorem map_reloc (hc : P.cnt0 = 41 * 2 ^ 18) (hν : 6 ≤ P.nu) (ht : t < 2) (wa wv : ℕ → ℕ) :
    (mbTOf6 P wa wv).map (V.relocTabB t) =
      (mbTOfS (parB P t) (soB t) (waB P wa t) (waB P wv t)).map (withSep s) := by
  unfold mbTOf6 mbTOfS seedTabs6 seedTabsS readTabs6
  simp only [List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left fun x hx => ?_
    have hi := List.snd_lt_of_mem_zipIdx hx
    rw [Nat.add_zero] at hi
    have hq := mbStatic6.seedLt _ (List.fst_mem_of_mem_zipIdx hx)
    exact reloc_seed P t s hs hc (mbStatic6.nSeeds ▸ hi) hq
  · refine List.map_congr_left fun x hx => ?_
    obtain ⟨τ, k⟩ := x
    have hk := List.snd_lt_of_mem_zipIdx hx
    rw [Nat.add_zero] at hk
    have hτ := mbStatic6.τle _ (List.fst_mem_of_mem_zipIdx hx)
    have hg : capTaus6[k]? = some τ := List.mk_mem_zipIdx_iff_getElem?.mp hx
    have hτk : capTaus6.getD k 0 = τ := by rw [List.getD_eq_getElem?_getD, hg]; rfl
    exact reloc_read P t s hs hc hν ht wa wv hτ (mbStatic6.nReads ▸ hk) hτk

omit hs

/-! ## The deployed doubled tables -/

/-- The deployed parameters and cap words. -/
abbrev P6 : MbPar := Lvm6.Node.Dep.mbPar6 Lvm6.Node.LayQ.layQ6
abbrev wa6 (k : ℕ) : ℕ := ((capWords6 P6 (Lvm6.Node.Dep.progR Lvm6.Node.LayQ.layQ6) Lvm6.Node.LayQ.layQ6).getD k (0, 0)).1
abbrev wv6 (k : ℕ) : ℕ := ((capWords6 P6 (Lvm6.Node.Dep.progR Lvm6.Node.LayQ.layQ6) Lvm6.Node.LayQ.layQ6).getD k (0, 0)).2

theorem base6_mbT : V.base6.Ti.mbT = mbTOf6 P6 wa6 wv6 := by
  have e : V.base6.Ti = Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 := Lvm6.Node.Ti.tiOfLM_eq _ rfl
  rw [e, Lvm6.Node.Ti.tiOfL_mbT]

/-- **L3's doubled tables in L1b's parameter form** (so `mbRead_seededBA/BB` apply). -/
theorem tabsB_eq : V.tabsB = mbTBOf (parB P6 0) (parB P6 1) (soB 0) (soB 1) (waB P6 wa6 0) (waB P6 wv6 0)
    (waB P6 wa6 1) (waB P6 wv6 1) := by
  unfold V.tabsB mbTBOf
  rw [base6_mbT, map_reloc P6 0 sepA (by simp [V.sepMapB]) rfl (by decide) (by norm_num),
    map_reloc P6 1 sepB (by simp [V.sepMapB]) rfl (by decide) (by norm_num)]

end Lvm6.PhBTab
