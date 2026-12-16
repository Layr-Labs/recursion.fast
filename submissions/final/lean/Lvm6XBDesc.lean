-- Shape B (`M = 22`, `CONV-CROWN-24`): the shape-B descent program and its structural obligations.
-- Three levels of fold `[6, 4, 4]` (`ht = [24, 24, 23]`, `κ = [16, 12, 8]`, `occ = [58, 32, 32]`),
-- 2-group split on levels 1–2, level-0 map copying 58 half-slots of `2^16` words to `colB6`,
-- total descent cost within `273.5 T`.
import Lvm6XBTr0
import Lvm6XNode
import Lvm6FXBInd

/-!
# The 3-level shape-B descent (`Lvm6.XB`, `CONV-CROWN-24`)

* `rndB` (`6, 4, 4`), **`dB`** (`2^κ − 1 + rndB i`), `grpB0`, **`gsB0`** (`4, 8, 16, 32, 64, 116` columns),
  **`LvB F`** (level 0 `tr0MB` gluing level 1's 32 columns, levels 1–2 `XGB.LvD F`), **`finXB`** (58 half-slots),
  **`descB F`** `= XGB.descX6 (LvB F) finXB`.
* `groupOkB0`, `trPartB`, `levelSzB`, **`sizeIR_descB`** (`≤ 2^19`), **`cost_descB_le`**, **`budgetDB`**,
  **`descOkB`** (`XGB.DescOk6`), **`descOkGB`** (`DescOkGB` of `fill ; descB F` for any fill within `500 B`).
* **`layoutB0`**: level 0's layout facts inside `2^34`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-! ## Level 0's numbers at Shape B (`CONV-CROWN-24`) -/

/-- Level `i`'s fold rounds at Shape B: `6, 4, 4`. -/
def rndB : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + rndB i` at Shape B. -/
def dB (i : ℕ) : ℕ := 2 ^ XGB.kapD i - 1 + rndB i

theorem dB_eq (i : ℕ) : dB i = XGB.dD i := by
  unfold dB XGB.dD rndB XGB.rndD
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem dB_le : dB 0 + 3 ≤ 2 ^ XGB.ht6 0 := by decide +kernel

/-- A group of level 0 at Shape B: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

/-- **Level 0's groups at Shape B**: six rounds (`4 + 8 + 16 + 32 + 64 + 116 = 240` columns). -/
def gsB0 : List GroupX := [grpB0 1 4 2, grpB0 1 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 116 64]

/-- **The 3 levels at Shape B**: level 0 glues level 1's 32 columns and expands the 58-word committed rows
with six folds; levels 1–2 are `XGB.LvD F`. -/
def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => XGB.LvD F (i + 1)

/-- Half-slot stride `2^16` (one level-0 lane at `M = 22, c = 6`). -/
def laneStrideB : ℕ := 65536

/-- **`finIRB`**: copy `k` lanes of `2^16` words from `src m` to `colB6 + m·2^16`. -/
def finIRB (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIRB src k) (mcpIR laneStrideB (src k) 1 (colB6 + k * laneStrideB))

theorem finIRB_part (src : ℕ → ℕ) : ∀ k, k ≤ 58 → PartOk (finIRB src k) (k * (17 + 13 * laneStrideB) + 1)
  | 0, _ => ⟨by simp [finIRB, WF], by simp [finIRB, NoLoopT], fun _ ↦ by simp [finIRB, outs],
      fun _ ↦ by simp [finIRB, cost, blkSteps]⟩
  | k + 1, hk => by
    have ih := finIRB_part src k (by omega)
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIRB, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIRB, cost, cost_mcpIR _ _ _ _ t (show laneStrideB < 2 ^ 64 by simp only [laneStrideB]; norm_num)]
      nlinarith

theorem sizeIR_finIRB (src : ℕ → ℕ) : ∀ k, sizeIR (finIRB src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIRB, sizeIR, sizeIR_finIRB src k]
    rw [show sizeIR (mcpIR laneStrideB (src k) 1 (colB6 + k * laneStrideB)) = 30 from rfl]
    ring

theorem finIRB_sem (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 58, regs ≤ src m ∧ src m + laneStrideB < 2 ^ 64 ∧
      (src m + laneStrideB ≤ colB6 ∨ colB6 + 58 * laneStrideB ≤ src m)) :
    ∀ k ≤ 58, ∀ s : St, Inv s.M → colB6 + 58 * laneStrideB ≤ s.M.size →
      (∀ m < k, ∀ r < laneStrideB, rd (semXIR I (finIRB src k) s).M (colB6 + m * laneStrideB + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 ∨ colB6 + k * laneStrideB ≤ x) → rd (semXIR I (finIRB src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIRB src k) s).M ∧ (semXIR I (finIRB src k) s).o = s.o
  | 0, _, s, hM, _ => by
    have e : semXIR I (finIRB src 0) s = s := by simp [finIRB, semXIR, runPrims]
    rw [e]
    exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz => by
    obtain ⟨a1, a2, a3, a4⟩ := finIRB_sem I src hsrc k (by omega) s hM hsz
    obtain ⟨r1, r2, r3⟩ := hsrc k (by omega)
    have z1 := size_sem I (finIRB src k) s
    have eS : laneStrideB = 65536 := rfl
    have eC : colB6 = 67108864 := rfl
    have hreg : regs = 256 := rfl
    have hk1 : k * laneStrideB + laneStrideB ≤ 58 * laneStrideB := by
      have := Nat.mul_le_mul_right laneStrideB hk; rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [finIRB, semXIR_seq]
    generalize semXIR I (finIRB src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := laneStrideB) (src := src k) (str := 1)
      (dst := colB6 + k * laneStrideB) (by rw [eS]; norm_num) (by omega) (by norm_num) (by omega)
      (by omega) (by omega) (fun i hi ↦ by omega) (fun i _ ↦ by omega)
    have c4 := sem_o I (mcpIR laneStrideB (src k) 1 (colB6 + k * laneStrideB)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm r hr ↦ ?_, fun x hx hxo ↦ ?_, c3, c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · have hmk : (m + 1) * laneStrideB ≤ k * laneStrideB := Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hmk
        rw [c2 _ (by omega) (Or.inl (by omega)), a1 m hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by omega) (by omega)]
    · rw [c2 x hx (hxo.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by nlinarith))),
        a2 x hx (hxo.elim Or.inl (fun h ↦ Or.inr (by nlinarith)))]

/-- **The level-0 map at Shape B**: 58 lanes of `2^16` words from level 0's column `2m` (lane `m`, real part). -/
def finXB : XIR := finIRB (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 58

/-- **The shape-B descent**: levels 2 down to 0, then the level-0 map. -/
def descB (F : FrontA) : XIR := XGB.descX6 (LvB F) finXB

/-! ## Parts -/

theorem finXB_part : PartOk finXB XGB.finCap := by
  obtain ⟨a, b, c, d⟩ := finIRB_part (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 58 (by norm_num)
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [laneStrideB, XGB.finCap]; norm_num)⟩

theorem sbPartB0 (B colB str tS K n : ℕ) (hK : K ≤ XGB.sbK 0 n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) B colB str (dB 0) tS K) (XGB.sbCap 0 (XGB.sbK 0 n)) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dB_le
    have e23 : XGB.ht6 0 = 25 := rfl
    have hp : (2 : ℕ) ^ XGB.ht6 0 = 33554432 := by rw [e23]; norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by rw [e23]; omega) (by rw [e23]; norm_num) (by omega) hK64]
    have h1 := XGB.sbCost_le24 (K := K) (ℓ := XGB.ht6 0) (d := dB 0) (XGB.ht6_le 0) (by omega)
    have h2 := Nat.mul_le_mul_right (3300 * 2 ^ XGB.ht6 0) hK
    simp only [XGB.sbCap]
    omega
  low := allBelow_sbIR ..

theorem grpOkB0 (nr n K : ℕ) (hK : K ≤ XGB.sbK 0 n) (hK64 : K < 2 ^ 64) (hn : n ≤ XGB.lns 0) : XGB.GroupOk 0 (grpB0 nr n K) :=
  ⟨sbPartB0 _ _ _ _ K n hK hK64, ⟨XGB.ldF_part24 _ _ (XGB.ht6_le 0), allBelow_ldF ..⟩, dB_le, hn⟩

theorem groupOkB0 : ∀ g ∈ gsB0, XGB.GroupOk 0 g := by
  intro g hg
  simp only [gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact grpOkB0 _ _ _ (by decide) (by norm_num) (by simp [XGB.lns])

theorem groupOkB (F : FrontA) {i : ℕ} (hi : i < 3) : ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := by
  have := XGB.groupOk hi
  interval_cases i
  · exact groupOkB0
  all_goals exact this

theorem nrB (F : FrontA) {i : ℕ} (hi : i < 3) : ∀ g ∈ (LvB F i).gs, g.nr ≤ XGB.rds i := by
  rcases i with _ | i
  · intro g hg
    simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [grpB0, XGB.rds]
  · have := XGB.nrD hi
    have : i < 2 := by omega
    interval_cases i <;> assumption

theorem trPartB (F : FrontA) {i : ℕ} (hi : i < 3) : PartOk (LvB F i).tr XGB.trCap := by
  rcases i with _ | i
  · exact tr0MB_part24 _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num)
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
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [LvB, gsB0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact keyl
  · have := XGB.levelSz F hi
    have : i < 2 := by omega
    interval_cases i <;> assumption

/-- **The shape-B descent fits `2^19` statements.** -/
theorem sizeIR_descB (F : FrontA) : sizeIR (descB F) ≤ 2 ^ 19 :=
  XGB.sizeIR_descX6_le (fun i hi ↦ levelSzB F hi) (by rw [finXB, sizeIR_finIRB]; simp only [finSz]; norm_num)

/-! ## Cost -/

/-- **The shape-B descent's cost**: level 0 at 6 rounds / 240 columns / 126 builder lanes / 6 groups,
level 1 at 4 rounds / 80 columns / 40 builder lanes / 2 groups, level 2 at 4 rounds / 80 columns /
40 builder lanes / 2 groups, and `finXB`. -/
theorem cost_descB_le (F : FrontA) (t : ℕ) : cost (descB F) t ≤
    XGB.lvB 0 6 240 126 6 + XGB.lvB 1 4 80 40 2 + XGB.lvB 2 4 80 40 2 + XGB.finCap + 3 := by
  have hg : ∀ i < 3, ∀ g ∈ (LvB F i).gs, XGB.GroupOk i g := fun i hi ↦ groupOkB F hi
  have hn : ∀ i < 3, ∀ g ∈ (LvB F i).gs, g.nr ≤ XGB.rds i := fun i hi ↦ nrB F hi
  have lv : ∀ i (hi : i < 3) (R Ln Ks G : ℕ), ((LvB F i).gs.map GroupX.nr).sum = R →
      ((LvB F i).gs.map fun g ↦ g.nr * g.n).sum = Ln →
      ((LvB F i).gs.map fun g ↦ g.nr * XGB.sbK i g.n).sum = Ks →
      (LvB F i).gs.length = G →
      cost (XGB.levelX i (LvB F i)) t ≤ XGB.lvB i R Ln Ks G := by
    intro i hi R Ln Ks G e1 e2 e3 e4
    have h := XGB.cost_levelX_le' (trPartB F hi) (hg i hi) (hn i hi) t
    rw [e1, e2, e3, e4] at h
    exact h
  have c0 := lv 0 (by norm_num) 6 240 126 6 (by simp [LvB, gsB0, grpB0]) (by simp [LvB, gsB0, grpB0])
    (by simp [LvB, gsB0, grpB0, XGB.sbK]) (by simp [LvB, gsB0])
  have c1 := lv 1 (by norm_num) 4 80 40 2 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD, XGB.sbK])
    (by simp [LvB, XGB.LvD, XGB.gsD])
  have c2 := lv 2 (by norm_num) 4 80 40 2 (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD])
    (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD]) (by simp [LvB, XGB.LvD, XGB.gsD, XGB.grpD, XGB.sbK])
    (by simp [LvB, XGB.LvD, XGB.gsD])
  have cf : cost finXB t ≤ XGB.finCap := finXB_part.cost t
  rw [descB, XGB.cost_descX6]
  omega

/-- **The shape-B descent's structural obligations** (within `274 T`, leaving `> 7.4 T` for `frontAllBC`). -/
structure DescOkGB (descB : XIR) : Prop where
  wf : WF descB
  noLoopT : NoLoopT descB
  outs : ∀ t, outs descB t = 0
  cost : ∀ t, cost descB t ≤ 265000000000000

/-- **The shape-B level budget** is within `273.5 T` (`~254.51 T ≤ 273.5 T` with heights `[24, 24, 23]`). -/
theorem budgetDB :
    XGB.lvB 0 6 240 126 6 + XGB.lvB 1 4 80 40 2 + XGB.lvB 2 4 80 40 2 + XGB.finCap + 3 ≤
      264500000000000 := by
  simp only [XGB.lvB, XGB.ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, Lvm.X.pairFee, wtabC,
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
  · have hb : XGB.lvB 0 6 240 126 6 + XGB.lvB 1 4 80 40 2 + XGB.lvB 2 4 80 40 2 + XGB.finCap + 3 ≤
        XGB.descCost6 + 2 ^ 46 := by
      simp only [XGB.lvB, XGB.descCost6, XGB.descLvl, XGB.ht6, XGB.rds, XGB.lns, lamCost, laneCost, treeC,
        levelC, parentC, bflyC, fwdC, Lvm.X.pairFee, wtabC, XGB.trCap, XGB.ldCap, XGB.finCap]
      norm_num
    exact (cost_descB_le F t).trans hb

/-- **`DescOkGB` of a fill followed by the shape-B descent**, for any fill part below `500 B` steps. -/
theorem descOkGB (F : FrontA) {fill : XIR} {c : ℕ} (hp : PartOk fill c) (hc : c < 500000000000) :
    DescOkGB (.seq fill (descB F)) := by
  have hD := descOkB F
  refine ⟨⟨hp.wf, hD.wf⟩, ⟨hp.noLoopT, hD.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · show outs fill t + outs (descB F) t = 0
    rw [hp.outs t, hD.outs t]
  · show cost fill t + cost (descB F) t + 1 ≤ _
    have h3 := hp.cost t
    obtain ⟨b, hb1, hb2⟩ : ∃ b, cost (descB F) t ≤ b ∧ b ≤ 264500000000000 :=
      ⟨_, cost_descB_le F t, budgetDB⟩
    generalize cost (descB F) t = C at hb1 ⊢
    generalize cost fill t = f at h3 ⊢
    omega

/-! ## Level 0's layout at Shape B (`CONV-CROWN-24`) -/

/-- **Level 0's layout facts**: the 58-word rows fit below `bfD 0 0`, the tables lie below
the builder's, the 116 columns and the level-0 map's 58 half-slots lie below `2^34`, and the map's
slots clear the rows. -/
theorem layoutB0 :
    XGB.wB6 0 + 58 * 2 ^ 25 ≤ XGB.bfD 0 0 ∧
    XGB.tbD 0 + 2 * rndB 0 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * rndB 0 + 1 < XGB.BD 0 ∧
    XGB.colBD 0 + XGB.strD 0 * 116 ≤ 2 ^ 34 ∧
    colB6 + 58 * laneStrideB ≤ XGB.wB6 0 ∧
    2 ^ (4 + XGB.kapD 1) + rndB 0 ≤ XGB.strD 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Lvm6.XB
