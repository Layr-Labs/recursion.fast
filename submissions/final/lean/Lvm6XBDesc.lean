-- New for H6 (L2, shape B): the shape-B descent program and its structural obligations. Levels 1–3 are `P17H`'s
-- (`XGB.LvD`, the same heights, caps, fold rounds and layout); level 0 is the fold-5 level of SPEC-B′ T0 §4 (height 23,
-- `lanesB = 23` lanes): the transition `tr0MB` (glue of level 1's columns, the `lanesB`-word expansion, five folds),
-- five decoder rounds of `4, 8, 16, 32, 32` columns, and the level-0 map copies slots 0–15 (the two stream windows are
-- slots 14 and 15) to `colB6`. The layout is `P17H`'s (`XGB.wB6`, `XGB.bfD`, `XGB.tbD`, `XGB.BD`, `XGB.colBD`): every
-- shape-B region is inside `P17H`'s region of the same name, since level 0 is no larger (`23 · 2^23 = 46 · 2^22` row
-- words, buffers `bsz 23 0 5 k ≤ bsz 22 0 6 k`).
import Lvm6XBTr0
import Lvm6FXGClose
import Lvm6FXBInd

/-!
# The shape-B descent

* `rndB`, **`dB`** (level 0: `2^18 − 1 + 5`), `grpB0`, **`gsB0`** (`4, 8, 16, 32, 32` columns), **`LvB F`**
  (level 0 `tr0MB`, levels 1–3 `XGB.LvD F`), **`finXB`** (16 slots), **`descB F`** `= XGB.descX6 (LvB F) finXB`.
* `groupOkB0`, `trPartB0`, `levelSzB`, **`sizeIR_descB`** (`≤ 2^19`), **`cost_descB_le`**, **`budgetDB`**,
  **`descOkB`** (`XGB.DescOk6`), **`descOkGB`** (`DescOkG` of `fill ; descB F` for any fill within `2^42`).
* **`layoutB0`**: level 0's layout facts at shape B (the `P17H` regions with fold 5).
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-! ## Level 0's numbers at shape B -/

/-- Level `i`'s fold rounds at shape B (level 0 folds 5). -/
def rndB : ℕ → ℕ
  | 0 => 5
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + ℓ` at shape B. -/
def dB (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndB i

theorem dB_succ (i : ℕ) : dB (i + 1) = X.dD (i + 1) := rfl

theorem dB_le : dB 0 + 3 ≤ 2 ^ XGB.ht6 0 := by decide +kernel

/-- A group of level 0 at shape B: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

/-- **Level 0's groups at shape B**: five rounds; round `r` compares `2·2^r` columns and decodes `2·2^(r+1)`, the last
round only the `32 ≥ 31` columns the level-0 map reads (slots 0–15, real parts). -/
def gsB0 : List GroupX := [grpB0 1 4 2, grpB0 1 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 32 32]

/-- **The levels at shape B**: level 0 glues level 1's columns and expands the `lanesB`-word committed rows with five
folds; levels 1–3 are `P17H`'s. -/
def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB lanesB (kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => XGB.LvD F (i + 1)

/-- **The level-0 map at shape B**: stack slot `m < 16` from level 0's column `2m` (lane `m`, real part). -/
def finXB : XIR := finIR (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 16

/-- **The shape-B descent**: levels 3 down to 0, then the level-0 map. -/
def descB (F : FrontA) : XIR := XGB.descX6 (LvB F) finXB

/-! ## Parts -/

theorem finXB_part : PartOk finXB XGB.finCap := by
  obtain ⟨a, b, c, d⟩ := finIR_part (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 16 (by norm_num)
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [stride6, XGB.finCap]; norm_num)⟩

theorem sbPartB0 (B colB str tS K n : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) B colB str (dB 0) tS K) (XGB.sbCap 0 n) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dB_le
    have e22 : XGB.ht6 0 = 23 := rfl
    have hp : (2 : ℕ) ^ XGB.ht6 0 = 8388608 := by rw [e22]; norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by rw [e22]; omega) (by rw [e22]; norm_num) (by omega) hK64]
    have h1 := XGB.sbCost_le22 (K := K) (ℓ := XGB.ht6 0) (d := dB 0) (by rw [e22]) (by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ (XGB.ht6 0 + 13)) hK
    simp only [XGB.sbCap]
    omega
  low := allBelow_sbIR ..

theorem grpOkB0 (nr n K : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) (hn : n ≤ lns 0) : XGB.GroupOk 0 (grpB0 nr n K) :=
  ⟨sbPartB0 _ _ _ _ K n hK hK64, ⟨XGB.ldF_part22 _ _ (XGB.ht6_le 0), allBelow_ldF ..⟩, dB_le, hn⟩

theorem groupOkB0 : ∀ g ∈ gsB0, XGB.GroupOk 0 g := by
  intro g hg
  simp only [gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    exact grpOkB0 _ _ _ (by norm_num) (by norm_num) (by simp [lns])

theorem groupOkB (F : FrontA) {i : ℕ} (hi : i < 4) : ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := by
  have := XGB.groupOk hi
  interval_cases i
  · exact groupOkB0
  all_goals exact this

theorem nrB (F : FrontA) {i : ℕ} (hi : i < 4) : ∀ g ∈ (LvB F i).gs, g.nr ≤ rds i := by
  rcases i with _ | i
  · intro g hg
    simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [grpB0, rds]
  · have := XGB.nrD hi
    have : i < 3 := by omega
    interval_cases i <;> assumption

theorem trPartB (F : FrontA) {i : ℕ} (hi : i < 4) : PartOk (LvB F i).tr XGB.trCap := by
  rcases i with _ | i
  · exact XGB.partOk_up (tr0MB_part23 _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by norm_num))
      XGB.trCap_up
  · have := XGB.trPart F (by omega) hi
    have : i < 3 := by omega
    interval_cases i <;> assumption

theorem levelSzB (F : FrontA) {i : ℕ} (hi : i < 4) : LevelSz i (LvB F i) := by
  rcases i with _ | i
  · have key : ∀ K, sizeIR (sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K)
        ≤ sbSz := fun K ↦ by
      have e1 : sizeIR (wtabNIR (XGB.ht6 0 + 1) (tbA' (XGB.BD 0) (XGB.ht6 0))) ≤ 8000 := by decide +kernel
      have e2 : sizeIR (fwdNIR (XGB.ht6 0 + 1) (XGB.ht6 0) (tbA' (XGB.BD 0) (XGB.ht6 0))) ≤ 7000 := by decide +kernel
      have := sizeIR_sbIR_le (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K
      simp only [sbSz]; omega
    have keyl : sizeIR (ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0)) ≤ ldSz := by
      rw [sizeIR_ldF]; simp only [ldSz]; norm_num
    refine ⟨sizeIR_tr0MB_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num), fun g hg ↦ ?_, fun g hg ↦ ?_,
      by simp [LvB, gsB0, gCap]⟩
    · simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact keyl
  · have := XGB.levelSz F hi
    have : i < 3 := by omega
    interval_cases i <;> assumption

/-- **The shape-B descent fits `2^19` statements.** -/
theorem sizeIR_descB (F : FrontA) : sizeIR (descB F) ≤ 2 ^ 19 :=
  XGB.sizeIR_descX6_le (fun i hi ↦ levelSzB F hi) (by rw [finXB, sizeIR_finIR]; simp only [finSz]; norm_num)

/-! ## Cost -/

/-- **The shape-B descent's cost**: level 0 at 5 rounds and 92 columns, levels 1–3 as at `P17H`, and `fin`. -/
theorem cost_descB_le (F : FrontA) (t : ℕ) : cost (descB F) t ≤
    XGB.lvB 0 5 92 5 + XGB.lvB 1 4 128 1 + XGB.lvB 2 4 128 1 + XGB.lvB 3 4 128 1 + XGB.finCap + 4 := by
  have hg : ∀ i < 4, ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := fun i hi ↦ groupOkB F hi
  have hn : ∀ i < 4, ∀ g ∈ (LvB F i).gs, g.nr ≤ rds i := fun i hi ↦ nrB F hi
  have lv : ∀ i (hi : i < 4) (R Ln G : ℕ), ((LvB F i).gs.map GroupX.nr).sum = R →
      ((LvB F i).gs.map fun g ↦ g.nr * g.n).sum = Ln → (LvB F i).gs.length = G →
      cost (XGB.levelX i (LvB F i)) t ≤ XGB.lvB i R Ln G := by
    intro i hi R Ln G e1 e2 e3
    have h := XGB.cost_levelX_le' (trPartB F hi) (hg i hi) (hn i hi) t
    rw [e1, e2, e3] at h
    exact h
  have c0 := lv 0 (by norm_num) 5 92 5 (by simp [LvB, gsB0, grpB0]) (by simp [LvB, gsB0, grpB0])
    (by simp [LvB, gsB0])
  have c1 := lv 1 (by norm_num) 4 128 1 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD])
  have c2 := lv 2 (by norm_num) 4 128 1 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD])
  have c3 := lv 3 (by norm_num) 4 128 1 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD])
  have cf : cost finXB t ≤ XGB.finCap := finXB_part.cost t
  rw [descB, XGB.cost_descX6]
  omega

/-- **The shape-B descent's structural obligations** (within `2^47 − 2^42`, leaving room for `frontIRB`). -/
structure DescOkGB (descB : XIR) : Prop where
  wf : WF descB
  noLoopT : NoLoopT descB
  outs : ∀ t, outs descB t = 0
  cost : ∀ t, cost descB t ≤ 2 ^ 47 - 2 ^ 42

/-- **The shape-B level budget** is within `2^47 − 2^42 − 2^41`. -/
theorem budgetDB :
    XGB.lvB 0 5 92 5 + XGB.lvB 1 4 128 1 + XGB.lvB 2 4 128 1 + XGB.lvB 3 4 128 1 + XGB.finCap + 4 ≤
      2 ^ 47 - 2 ^ 42 - 2 ^ 41 := by
  simp only [XGB.lvB, XGB.ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC,
    XGB.trCap, XGB.ldCap, XGB.finCap]
  norm_num

/-- **`DescOk6` of the shape-B descent.** -/
theorem descOkB (F : FrontA) : XGB.DescOk6 (descB F) := by
  have hg : ∀ i < 4, ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := fun i hi ↦ groupOkB F hi
  obtain ⟨w3, n3, o3⟩ := XGB.levelX_struct' (trPartB F (i := 3) (by norm_num)) (hg 3 (by norm_num))
  obtain ⟨w2, n2, o2⟩ := XGB.levelX_struct' (trPartB F (i := 2) (by norm_num)) (hg 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := XGB.levelX_struct' (trPartB F (i := 1) (by norm_num)) (hg 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := XGB.levelX_struct' (trPartB F (i := 0) (by norm_num)) (hg 0 (by norm_num))
  have hf := finXB_part
  refine ⟨⟨w3, w2, w1, w0, hf.wf⟩, ⟨n3, n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have of : outs finXB t = 0 := hf.outs t
    simp only [descB, XGB.descX6, outs, o3, o2, o1, o0, of]
  · have hb : 2 ^ 47 - 2 ^ 42 - 2 ^ 41 ≤ XGB.descCost6 + 2 ^ 46 := by
      simp only [XGB.descCost6, XGB.descLvl, XGB.ht6, rds, lns, lamCost, laneCost, treeC,
        levelC, parentC, bflyC, fwdC, wtabC]
      norm_num
    exact ((cost_descB_le F t).trans budgetDB).trans hb

/-- **`DescOkGB` of a fill followed by the shape-B descent**, for any fill part below `2^41` steps. -/
theorem descOkGB (F : FrontA) {fill : XIR} {c : ℕ} (hp : PartOk fill c) (hc : c < 2 ^ 41) :
    DescOkGB (.seq fill (descB F)) := by
  have hD := descOkB F
  refine ⟨⟨hp.wf, hD.wf⟩, ⟨hp.noLoopT, hD.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · show outs fill t + outs (descB F) t = 0
    rw [hp.outs t, hD.outs t]
  · show cost fill t + cost (descB F) t + 1 ≤ _
    have h3 := hp.cost t
    obtain ⟨b, hb1, hb2⟩ : ∃ b, cost (descB F) t ≤ b ∧ b ≤ 2 ^ 47 - 2 ^ 42 - 2 ^ 41 :=
      ⟨_, cost_descB_le F t, budgetDB⟩
    generalize cost (descB F) t = C at hb1 ⊢
    generalize cost fill t = f at h3 ⊢
    have e41 : (2 : ℕ) ^ 41 = 2199023255552 := by norm_num
    have e42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
    have e47 : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
    omega

/-! ## Level 0's layout at shape B -/

/-- **Level 0's layout facts at shape B**: the `lanesB`-word rows inside `P17H`'s rows region (`23 · 2^23` words, the
whole of it), the buffers `bsz 23 0 5 k` inside `P17H`'s (`bsz 22 0 6 k`, so the regions stay disjoint), the five
tables below the builder's, the columns and the level-0 map's 16 slots below `2^31`, and the map's slots
(`colB6 + 16·2^18`) clear of the rows, buffers and columns it reads. -/
theorem layoutB0 :
    XGB.wB6 0 + lanesB * 2 ^ 23 ≤ XGB.wB6 0 + 46 * 2 ^ 22 ∧
    (∀ k ≤ 5, bsz 23 0 5 k ≤ bsz 22 0 6 k) ∧
    XGB.tbD 0 + 2 * rndB 0 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * rndB 0 + 1 < XGB.BD 0 ∧
    XGB.colBD 0 + XGB.strD 0 * 32 ≤ 2 ^ 31 ∧
    colB6 + 16 * stride6 ≤ XGB.wB6 0 ∧
    2 ^ (4 + kapD 1) + rndB 0 ≤ XGB.strD 0 := by
  refine ⟨by norm_num [lanesB], fun k hk ↦ ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  simp only [bsz]
  have : 23 + (0 + 5 - k) ≤ 22 + (0 + 6 - k) := by omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  omega

end Lvm6.XB
