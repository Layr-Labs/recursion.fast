-- Shape B (B1, 3-level rate-jump WHIR): the shape-B descent program and its structural obligations.
-- Three levels of fold 5 (`ht = [24, 23, 22]`, `κ = [18, 13, 8]`), 2-group split on levels 1–2,
-- level-0 map copying slots 0–24 to `colB6`, total descent cost within `2^48 − 2^44`.
import Lvm6XBTr0
import Lvm6FXGClose
import Lvm6FXBInd

/-!
# The 3-level shape-B descent (`Lvm6.XB`)

* `rndB` (`5` at every level), **`dB`** (`2^κ − 1 + 5`), `grpB0`, **`gsB0`** (`4, 8, 16, 32, 50` columns),
  **`LvB F`** (level 0 `tr0MB` gluing level 1's 64 columns, levels 1–2 `XGB.LvD F`), **`finXB`** (25 slots),
  **`descB F`** `= XGB.descX6 (LvB F) finXB`.
* `groupOkB0`, `trPartB`, `levelSzB`, **`sizeIR_descB`** (`≤ 2^19`), **`cost_descB_le`**, **`budgetDB`**,
  **`descOkB`** (`XGB.DescOk6`), **`descOkGB`** (`DescOkGB` of `fill ; descB F` for any fill within `2^43`).
* **`layoutB0`**: level 0's layout facts at B1 inside `2^32`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-! ## Level 0's numbers at Shape B (B1) -/

/-- Level `i`'s fold rounds at Shape B (B1): 5 at all three levels. -/
def rndB : ℕ → ℕ
  | _ => 5

/-- Level `i`'s degree `2^κ − 1 + 5` at Shape B (B1). -/
def dB (i : ℕ) : ℕ := 2 ^ XGB.kapD i - 1 + rndB i

theorem dB_eq (i : ℕ) : dB i = XGB.dD i := rfl

theorem dB_le : dB 0 + 3 ≤ 2 ^ XGB.ht6 0 := by decide +kernel

/-- A group of level 0 at Shape B: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

/-- **Level 0's groups at Shape B**: five rounds (`4 + 8 + 16 + 32 + 50 = 110` columns). -/
def gsB0 : List GroupX := [grpB0 1 4 2, grpB0 1 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 50 32]

/-- **The 3 levels at Shape B (B1)**: level 0 glues level 1's 64 columns and expands the 26-word committed rows
with five folds; levels 1–2 are `XGB.LvD F`. -/
def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 5 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => XGB.LvD F (i + 1)

/-- **The level-0 map at Shape B**: stack slot `m < 25` from level 0's column `2m` (lane `m`, real part). -/
def finXB : XIR := finIR (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 25

/-- **The shape-B descent**: levels 2 down to 0, then the level-0 map. -/
def descB (F : FrontA) : XIR := XGB.descX6 (LvB F) finXB

/-! ## Parts -/

theorem finXB_part : PartOk finXB XGB.finCap := by
  obtain ⟨a, b, c, d⟩ := finIR_part (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 25 (by norm_num)
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [stride6, XGB.finCap]; norm_num)⟩

theorem sbPartB0 (B colB str tS K n : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) B colB str (dB 0) tS K) (XGB.sbCap 0 n) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dB_le
    have e23 : XGB.ht6 0 = 23 := rfl
    have hp : (2 : ℕ) ^ XGB.ht6 0 = 8388608 := by rw [e23]; norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by rw [e23]; omega) (by rw [e23]; norm_num) (by omega) hK64]
    have h1 := XGB.sbCost_le24 (K := K) (ℓ := XGB.ht6 0) (d := dB 0) (XGB.ht6_le 0) (by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ (XGB.ht6 0 + 13)) hK
    simp only [XGB.sbCap]
    omega
  low := allBelow_sbIR ..

theorem grpOkB0 (nr n K : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) (hn : n ≤ XGB.lns 0) : XGB.GroupOk 0 (grpB0 nr n K) :=
  ⟨sbPartB0 _ _ _ _ K n hK hK64, ⟨XGB.ldF_part24 _ _ (XGB.ht6_le 0), allBelow_ldF ..⟩, dB_le, hn⟩

theorem groupOkB0 : ∀ g ∈ gsB0, XGB.GroupOk 0 g := by
  intro g hg
  simp only [gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    exact grpOkB0 _ _ _ (by norm_num) (by norm_num) (by simp [XGB.lns])

theorem groupOkB (F : FrontA) {i : ℕ} (hi : i < 3) : ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := by
  have := XGB.groupOk hi
  interval_cases i
  · exact groupOkB0
  all_goals exact this

theorem nrB (F : FrontA) {i : ℕ} (hi : i < 3) : ∀ g ∈ (LvB F i).gs, g.nr ≤ XGB.rds i := by
  rcases i with _ | i
  · intro g hg
    simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [grpB0, XGB.rds]
  · have := XGB.nrD hi
    have : i < 2 := by omega
    interval_cases i <;> assumption

theorem trPartB (F : FrontA) {i : ℕ} (hi : i < 3) : PartOk (LvB F i).tr XGB.trCap := by
  rcases i with _ | i
  · exact XGB.partOk_up (tr0MB_part23 _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num)) XGB.trCap_up
  · have := XGB.trPart F (by omega) hi
    have : i < 2 := by omega
    interval_cases i <;> assumption

theorem levelSzB (F : FrontA) {i : ℕ} (hi : i < 3) : XGB.LevelSz i (LvB F i) := by
  rcases i with _ | i
  · have key : ∀ K, sizeIR (sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K)
        ≤ sbSz := fun K ↦ by
      have e1 : sizeIR (wtabNIR (XGB.ht6 0 + 1) (tbA' (XGB.BD 0) (XGB.ht6 0))) ≤ 8000 := by decide +kernel
      have e2 : sizeIR (fwdNIR (XGB.ht6 0 + 1) (XGB.ht6 0) (tbA' (XGB.BD 0) (XGB.ht6 0))) ≤ 7000 := by decide +kernel
      have := sizeIR_sbIR_le (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K
      simp only [sbSz]; omega
    have keyl : sizeIR (ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0)) ≤ ldSz := by
      rw [sizeIR_ldF]; simp only [ldSz]; norm_num
    refine ⟨sizeIR_tr0MB_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num), fun g hg ↦ ?_, fun g hg ↦ ?_,
      by simp [LvB, gsB0, XGB.gCap]⟩
    · simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact keyl
  · have := XGB.levelSz F hi
    have : i < 2 := by omega
    interval_cases i <;> assumption

/-- **The shape-B descent fits `2^19` statements.** -/
theorem sizeIR_descB (F : FrontA) : sizeIR (descB F) ≤ 2 ^ 19 :=
  XGB.sizeIR_descX6_le (fun i hi ↦ levelSzB F hi) (by rw [finXB, sizeIR_finIR]; simp only [finSz]; norm_num)

/-! ## Cost -/

/-- **The shape-B descent's cost**: level 0 at 5 rounds / 110 columns / 5 groups, levels 1–2 at 5 rounds / 176 columns / 2 groups, and `finXB`. -/
theorem cost_descB_le (F : FrontA) (t : ℕ) : cost (descB F) t ≤
    XGB.lvB 0 5 110 5 + XGB.lvB 1 5 176 2 + XGB.lvB 2 5 176 2 + XGB.finCap + 3 := by
  have hg : ∀ i < 3, ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := fun i hi ↦ groupOkB F hi
  have hn : ∀ i < 3, ∀ g ∈ (LvB F i).gs, g.nr ≤ XGB.rds i := fun i hi ↦ nrB F hi
  have lv : ∀ i (hi : i < 3) (R Ln G : ℕ), ((LvB F i).gs.map GroupX.nr).sum = R →
      ((LvB F i).gs.map fun g ↦ g.nr * g.n).sum = Ln → (LvB F i).gs.length = G →
      cost (XGB.levelX i (LvB F i)) t ≤ XGB.lvB i R Ln G := by
    intro i hi R Ln G e1 e2 e3
    have h := XGB.cost_levelX_le' (trPartB F hi) (hg i hi) (hn i hi) t
    rw [e1, e2, e3] at h
    exact h
  have c0 := lv 0 (by norm_num) 5 110 5 (by simp [LvB, gsB0, grpB0]) (by simp [LvB, gsB0, grpB0])
    (by simp [LvB, gsB0])
  have c1 := lv 1 (by norm_num) 5 176 2 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD])
  have c2 := lv 2 (by norm_num) 5 176 2 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD])
  have cf : cost finXB t ≤ XGB.finCap := finXB_part.cost t
  rw [descB, XGB.cost_descX6]
  omega

/-- **The shape-B descent's structural obligations** (within `2^48 − 2^44`, leaving `17.59 T` for `frontIRB`). -/
structure DescOkGB (descB : XIR) : Prop where
  wf : WF descB
  noLoopT : NoLoopT descB
  outs : ∀ t, outs descB t = 0
  cost : ∀ t, cost descB t ≤ 2 ^ 48 - 2 ^ 44

/-- **The shape-B level budget** is within `2^48 − 2^44 − 2^43` (`245.53 T ≤ 255.09 T`). -/
theorem budgetDB :
    XGB.lvB 0 5 110 5 + XGB.lvB 1 5 176 2 + XGB.lvB 2 5 176 2 + XGB.finCap + 3 ≤
      2 ^ 48 - 2 ^ 44 - 2 ^ 43 := by
  simp only [XGB.lvB, XGB.ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC,
    XGB.trCap, XGB.ldCap, XGB.finCap]
  norm_num

/-- **`DescOk6` of the shape-B descent.** -/
theorem descOkB (F : FrontA) : XGB.DescOk6 (descB F) := by
  have hg : ∀ i < 3, ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := fun i hi ↦ groupOkB F hi
  obtain ⟨w2, n2, o2⟩ := XGB.levelX_struct' (trPartB F (i := 2) (by norm_num)) (hg 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := XGB.levelX_struct' (trPartB F (i := 1) (by norm_num)) (hg 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := XGB.levelX_struct' (trPartB F (i := 0) (by norm_num)) (hg 0 (by norm_num))
  have hf := finXB_part
  refine ⟨⟨w2, w1, w0, hf.wf⟩, ⟨n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have of : outs finXB t = 0 := hf.outs t
    simp only [descB, XGB.descX6, outs, o2, o1, o0, of]
  · have hb : XGB.lvB 0 5 110 5 + XGB.lvB 1 5 176 2 + XGB.lvB 2 5 176 2 + XGB.finCap + 3 ≤
        XGB.descCost6 + 2 ^ 46 := by
      simp only [XGB.lvB, XGB.descCost6, XGB.descLvl, XGB.ht6, XGB.rds, XGB.lns, lamCost, laneCost, treeC,
        levelC, parentC, bflyC, fwdC, wtabC, XGB.trCap, XGB.ldCap, XGB.finCap]
      norm_num
    exact (cost_descB_le F t).trans hb

/-- **`DescOkGB` of a fill followed by the shape-B descent**, for any fill part below `2^43` steps. -/
theorem descOkGB (F : FrontA) {fill : XIR} {c : ℕ} (hp : PartOk fill c) (hc : c < 2 ^ 43) :
    DescOkGB (.seq fill (descB F)) := by
  have hD := descOkB F
  refine ⟨⟨hp.wf, hD.wf⟩, ⟨hp.noLoopT, hD.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · show outs fill t + outs (descB F) t = 0
    rw [hp.outs t, hD.outs t]
  · show cost fill t + cost (descB F) t + 1 ≤ _
    have h3 := hp.cost t
    obtain ⟨b, hb1, hb2⟩ : ∃ b, cost (descB F) t ≤ b ∧ b ≤ 2 ^ 48 - 2 ^ 44 - 2 ^ 43 :=
      ⟨_, cost_descB_le F t, budgetDB⟩
    generalize cost (descB F) t = C at hb1 ⊢
    generalize cost fill t = f at h3 ⊢
    have e43 : (2 : ℕ) ^ 43 = 8796093022208 := by norm_num
    have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
    have e48 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
    omega

/-! ## Level 0's layout at Shape B (B1) -/

/-- **Level 0's layout facts at Shape B (B1)**: the 26-word rows fit below `bfD 0 0`, the five tables lie below
the builder's, the 50 columns and the level-0 map's 25 slots lie below `2^32`, and the map's slots clear the rows. -/
theorem layoutB0 :
    XGB.wB6 0 + 26 * 2 ^ 23 ≤ XGB.bfD 0 0 ∧
    XGB.tbD 0 + 2 * rndB 0 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * rndB 0 + 1 < XGB.BD 0 ∧
    XGB.colBD 0 + XGB.strD 0 * 50 ≤ 2 ^ 32 ∧
    colB6 + 25 * stride6 ≤ XGB.wB6 0 ∧
    2 ^ (5 + XGB.kapD 1) + rndB 0 ≤ XGB.strD 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Lvm6.XB
