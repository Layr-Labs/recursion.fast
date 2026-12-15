-- New for P17F (LEAN stream, X): the concrete descent at the final shape `P17H` (twin of `Lvm6XLv18`, namespace
-- `Lvm6.XG`): the layout at `P17H`'s heights inside `mem6 = 2^31` (`level0G_fits`), the groups, `LvD`, `finX`, the
-- budgets, `DescOk6`, the layout facts and the levels' starts at `ladG`.
import Lvm6FXGDesc
import Lvm6FXGParts

/-!
# The descent at `P17H`

* Layout (`P17H`): rows `wB6` (`[2^27, 444,596,224)`), levels 3–1 above `bDep = 452,984,832` (buffers `bfD i k`,
  tables `tbD i`, scratch `BD i`, columns `colBD i`), level 0's buffers from `327,155,712`, its scratch, its 67 columns
  `[1,438,650,432, 1,719,668,800)`, all below `2^31`.
* `strD`, `grpD`, `gsD`, `LvD`, `finX` (as at `P17`, at `P17H`'s heights and layout); `groupOk`, `levelOk`, `levelSz`,
  `sizeIR_desc`, `budgetD`, **`descOk6`**, `layoutD`, `glueLay`, `grpsOK`; `rep_start_0 … _3` at `ladG`.
-/

set_option autoImplicit false

namespace Lvm6.XG

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X
def kapD : ℕ → ℕ
  | 0 => 18
  | 1 => 14
  | 2 => 10
  | 3 => 6
  | _ => 2

/-- Level `i`'s fold rounds. -/
def rndD : ℕ → ℕ
  | 0 => 6
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + ℓ`. -/
def dD (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndD i

/-! ## Rows and layout at `P17H` -/

/-- Level `i`'s committed rows at `P17H`: `occ6 i · 2^ht6 i` words from `wB6 i`. -/
def wB6 : ℕ → ℕ
  | 0 => 134217728
  | 1 => 327155712
  | 2 => 394264576
  | _ => 427819008

/-- Buffer `k` of level `i` at `P17H` (`bsz (ht6 i) 0 (rndD i) k` words; levels 1–4 buffer `0` is the rows). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [327155712, 864026624, 1132462080, 1266679808, 1333788672, 1367343104, 1384120320].getD k 0
  | 1, k => [327155712, 452984832, 486539264, 503316480, 511705088].getD k 0
  | 2, k => [394264576, 606081088, 622858304, 631246912, 635441216].getD k 0
  | _, k => [427819008, 682631296, 691019904, 695214208, 697311360].getD k 0

/-- The loaders' table at `P17H`. -/
def tbD : ℕ → ℕ
  | 0 => 1392508928
  | 1 => 515899392
  | 2 => 637538368
  | _ => 698359936

/-- The builder's table at `P17H`. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch at `P17H`. -/
def BD : ℕ → ℕ
  | 0 => 1392508992
  | 1 => 515899456
  | 2 => 637538432
  | _ => 698360000

/-- The columns at `P17H`. -/
def colBD : ℕ → ℕ
  | 0 => 1438650432
  | 1 => 538972224
  | 2 => 649076864
  | _ => 704131264

/-- The column stride. -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

/-- A group of level `i`: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K, ldF (tbD i) (BD i) (ht6 i), nr, n,
    dD i + 3⟩

/-- Level `i`'s groups. -/
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 1 4 2, grpD 0 1 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 67 64]
  | i + 1 => [grpD (i + 1) 4 32 16]

/-- **The levels** (`P17H`): level 0 glues level 1's columns and expands the committed rows; levels 1–2 glue the
next level's columns; level 3 (the final level, residual 6) starts from `s`. -/
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (kapD 1) 4 (colBD 1) (strD 1) (F.hi 0) (colBD 0) (strD 0) (ht6 0) (wB6 0) (bfD 0) (F.ch 0)
      (tbD 0) (tSD 0), gsD 0, BD 0, colBD 0, strD 0⟩
  | 3 => ⟨trF (kapD 3) 4 F.s (colBD 3) (strD 3) (ht6 3) (bfD 3) (F.ch 3) (tbD 3) (tSD 3), gsD 3, BD 3,
      colBD 3, strD 3⟩
  | i => ⟨trM (kapD (i + 1)) 4 4 (colBD (i + 1)) (strD (i + 1)) (F.hi i) (colBD i) (strD i) (ht6 i) (bfD i)
      (F.ch i) (tbD i) (tSD i), gsD i, BD i, colBD i, strD i⟩

/-- **The level-0 map**: stack slot `m` from level 0's column `2m` (lane `m`, real part). -/
def finX : XIR := finIR (fun m ↦ colBD 0 + strD 0 * (2 * m)) 34

/-- `dD_le` (twin at `P17H`). -/
theorem dD_le {i : ℕ} (hi : i < 4) : dD i + 3 ≤ 2 ^ ht6 i := by
  interval_cases i <;> decide +kernel

/-- `sbPart` (twin at `P17H`). -/
theorem sbPart {i : ℕ} (hi : i < 4) (B colB str tS K n : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (ht6 i + 1) (ht6 i) B colB str (dD i) tS K) (sbCap i n) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dD_le hi
    have h21 := ht6_le i
    have hp : 2 ^ ht6 i ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) h21
    have e21 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by omega) (lt_of_le_of_lt hp (by norm_num)) (by omega) hK64]
    have h1 := sbCost_le22 (K := K) h21 (show dD i + 1 ≤ 2 ^ ht6 i by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ (ht6 i + 13)) hK
    simp only [sbCap]
    omega
  low := allBelow_sbIR ..

/-- `grpOk` (twin at `P17H`). -/
theorem grpOk {i : ℕ} (hi : i < 4) (nr n K : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) (hn : n ≤ lns i) :
    GroupOk i (grpD i nr n K) :=
  ⟨sbPart hi _ _ _ _ K n hK hK64, ⟨ldF_part22 _ _ (ht6_le i), allBelow_ldF ..⟩, dD_le hi, hn⟩

/-- `groupOk` (twin at `P17H`). -/
theorem groupOk {i : ℕ} (hi : i < 4) : ∀ g ∈ gsD i, GroupOk i g := by
  intro g hg
  rcases i with _ | i
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact grpOk hi _ _ _ (by norm_num) (by norm_num) (by simp [lns])
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact grpOk hi _ _ _ (by norm_num) (by norm_num) (by simp [lns])

/-- `trPart` (twin at `P17H`). -/
theorem trPart (F : FrontA) {i : ℕ} (hi : i < 4) : PartOk (LvD F i).tr trCap := by
  interval_cases i
  · exact tr0M_part22 _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num)
  · exact trM_part _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by decide)
  · exact trM_part _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by decide)
  · exact trF_part _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by decide)

/-- **`LevelOk` at levels 1–3.** -/
theorem levelOk (F : FrontA) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 4) : LevelOk i (LvD F i) := by
  refine ⟨trPart F hi, ?_, ?_, ?_, ?_⟩
  · have := groupOk hi
    interval_cases i <;> exact this
  all_goals interval_cases i <;> simp [LvD, gsD, grpD, rds, lns]

/-- Level 0's columns: `4 + 8 + 16 + 32 + 64 + 67 = 191`. -/
theorem lanesD_0 (F : FrontA) : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 191 := by
  simp [LvD, gsD, grpD]

/-- **`LevelOk 0` fails**: X9's tables make round `r` compare `2·2^r` columns and decode `2·2^(r+1)`, so `GrpOK`
needs at least `4 + 8 + 16 + 32 + 64 + 64 = 188` columns at level 0, over `lns 0 = 130` (X2's six "window
lanes" at the last round); `descOk6` holds nonetheless. -/
theorem not_levelOk_0 (F : FrontA) : ¬ LevelOk 0 (LvD F 0) := fun h ↦ by
  have := h.lanes
  rw [lanesD_0] at this
  simp [lns] at this

/-- `levelSz` (twin at `P17H`). -/
theorem levelSz (F : FrontA) {i : ℕ} (hi : i < 4) : LevelSz i (LvD F i) := by
  have hsb : ∀ g ∈ gsD i, sizeIR g.sb ≤ sbSz := by
    intro g hg
    have e1 : sizeIR (wtabNIR (ht6 i + 1) (tbA' (BD i) (ht6 i))) ≤ 8000 := by
      interval_cases i <;> decide +kernel
    have e2 : sizeIR (fwdNIR (ht6 i + 1) (ht6 i) (tbA' (BD i) (ht6 i))) ≤ 7000 := by
      interval_cases i <;> decide +kernel
    have key : ∀ K, sizeIR (sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K) ≤ sbSz :=
      fun K ↦ by
        have := sizeIR_sbIR_le (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K
        simp only [sbSz]; omega
    rcases i with _ | i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact key _
  have hld : ∀ g ∈ gsD i, sizeIR g.ld ≤ ldSz := by
    intro g hg
    have key : sizeIR (ldF (tbD i) (BD i) (ht6 i)) ≤ ldSz := by rw [sizeIR_ldF]; simp only [ldSz]; norm_num
    rcases i with _ | i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact key
  interval_cases i
  · exact ⟨sizeIR_tr0M_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trM_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trM_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trF_le _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩

/-- **The descent fits `2^19` statements** (`P17`). -/
theorem sizeIR_desc (F : FrontA) : sizeIR (descX6 (LvD F) finX) ≤ 2 ^ 19 :=
  sizeIR_descX6_le (fun i hi ↦ levelSz F hi) (by rw [finX, sizeIR_finIR]; simp only [finSz]; norm_num)

/-- `levelX_struct'` (twin at `P17H`). -/
theorem levelX_struct' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g) :
    WF (levelX i L) ∧ NoLoopT (levelX i L) ∧ ∀ t, outs (levelX i L) t = 0 := by
  obtain ⟨a, b, c⟩ := groupsX_struct i L.B L.colB L.str L.gs hg
  exact ⟨⟨htr.wf, by simp +decide [WF], a⟩, ⟨htr.noLoopT, trivial, b⟩,
    fun t ↦ by simp only [levelX, outs, htr.outs, c, Nat.add_zero]⟩

/-- A level's cost from its actual rounds and columns (no `LevelOk` needed). -/
theorem cost_levelX_le' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g)
    (hnr : ∀ g ∈ L.gs, g.nr ≤ rds i) (t : ℕ) :
    cost (levelX i L) t ≤ trCap + 4 +
      (L.gs.map GroupX.nr).sum * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) +
        (L.gs.map fun g ↦ g.nr * g.n).sum * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 +
          13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) + 11 * L.gs.length := by
  have h1 := cost_groupsX_le i L.B L.colB L.str t L.gs fun g hg' ↦ ⟨hg g hg', hnr g hg'⟩
  have h4 := htr.cost t
  have e : cost (.blk [.const rRd 0]) t = 1 := rfl
  simp only [levelX, cost] at e ⊢
  omega

/-- A level's bound at its actual rounds `R`, columns `Ln` and groups `G` (`cost_levelX_le'`). -/
def lvB (i R Ln G : ℕ) : ℕ :=
  trCap + 4 + R * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) +
    Ln * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) + 11 * G

/-- The numbers: four levels at their actual rounds and columns, and `fin`, within `descCost6 + 2^43`. -/
theorem budgetD :
    lvB 0 6 191 6 + lvB 1 4 128 1 + lvB 2 4 128 1 + lvB 3 4 128 1 + finCap + 4 ≤
      descCost6 + 2 ^ 43 := by
  simp only [lvB, descCost6, descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC,
    trCap, ldCap, finCap]
  norm_num

/-- `nrD` (twin at `P17H`). -/
theorem nrD {i : ℕ} (hi : i < 4) : ∀ g ∈ gsD i, g.nr ≤ rds i := by
  intro g hg
  rcases i with _ | i
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; simp [grpD, rds]

/-- `cost_descX6` (twin at `P17H`). -/
theorem cost_descX6 (L : ℕ → LevelX) (fin : XIR) (t : ℕ) : cost (descX6 L fin) t =
    cost (levelX 3 (L 3)) t + (cost (levelX 2 (L 2)) t + (cost (levelX 1 (L 1)) t +
      (cost (levelX 0 (L 0)) t + cost fin t + 1) + 1) + 1) + 1 := rfl

/-- **`DescOk6` of the descent** (`P17`). -/
theorem descOk6 (F : FrontA) : DescOk6 (descX6 (LvD F) finX) := by
  have hg : ∀ i < 4, ∀ g ∈ (LvD F i).gs, GroupOk i g := fun i hi ↦ by
    have := groupOk hi; interval_cases i <;> exact this
  have hn : ∀ i < 4, ∀ g ∈ (LvD F i).gs, g.nr ≤ rds i := fun i hi ↦ by
    have := nrD hi; interval_cases i <;> exact this
  obtain ⟨w3, n3, o3⟩ := levelX_struct' (trPart F (i := 3) (by norm_num)) (hg 3 (by norm_num))
  obtain ⟨w2, n2, o2⟩ := levelX_struct' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := levelX_struct' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := levelX_struct' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num))
  have hf := finIR_part34 (fun m ↦ colBD 0 + strD 0 * (2 * m))
  refine ⟨⟨w3, w2, w1, w0, hf.wf⟩, ⟨n3, n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have of : outs finX t = 0 := hf.outs t
    simp only [descX6, outs, o3, o2, o1, o0, of]
  · have c0 : cost (levelX 0 (LvD F 0)) t ≤ lvB 0 6 191 6 := by
      have h := cost_levelX_le' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num)) (hn 0 (by norm_num)) t
      have e1 : ((LvD F 0).gs.map GroupX.nr).sum = 6 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 191 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 0).gs.length = 6 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c1 : cost (levelX 1 (LvD F 1)) t ≤ lvB 1 4 128 1 := by
      have h := cost_levelX_le' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num)) (hn 1 (by norm_num)) t
      have e1 : ((LvD F 1).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 1).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 1).gs.length = 1 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c2 : cost (levelX 2 (LvD F 2)) t ≤ lvB 2 4 128 1 := by
      have h := cost_levelX_le' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num)) (hn 2 (by norm_num)) t
      have e1 : ((LvD F 2).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 2).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 2).gs.length = 1 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c3 : cost (levelX 3 (LvD F 3)) t ≤ lvB 3 4 128 1 := by
      have h := cost_levelX_le' (trPart F (i := 3) (by norm_num)) (hg 3 (by norm_num)) (hn 3 (by norm_num)) t
      have e1 : ((LvD F 3).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 3).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 3).gs.length = 1 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have cf : cost finX t ≤ finCap := hf.cost t
    have hb := budgetD
    rw [cost_descX6]
    omega

/-- **The layout facts** `levelX_cols` and `groupSem_L` need, at every level. -/
theorem layoutD {i : ℕ} (hi : i < 4) :
    ht6 i + 1 ≤ 64 ∧ regs ≤ BD i ∧ fdEnd (BD i) (ht6 i) < 2 ^ 64 ∧
      (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i ∧ dD i + 3 ≤ 2 ^ ht6 i ∧ fdEnd (BD i) (ht6 i) ≤ colBD i ∧
      2 ^ ht6 i ≤ strD i ∧ regs ≤ tbD i ∧ regs ≤ tSD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧
      tSD i + 2 * rndD i + 1 < BD i ∧ colBD i + strD i * 67 ≤ 2 ^ 31 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–2 (from level `i + 1`'s columns): `κ_i = 4 + κ_{i+1}`, the start
columns' two rows hold `2^κ + ℓ` coefficients, the regions are disjoint and inside `2^30`. -/
theorem glueLay {i : ℕ} (hi : i < 3) :
    kapD i = 4 + kapD (i + 1) ∧ regs ≤ colBD i ∧ regs ≤ colBD (i + 1) ∧
      2 ^ (4 + kapD (i + 1)) + rndD i ≤ strD i ∧ 2 ^ kapD (i + 1) ≤ strD (i + 1) ∧
      colBD i + 3 * strD i < 2 ^ 64 ∧ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ 4) < 2 ^ 64 ∧
      colBD i + 2 * strD i ≤ 2 ^ 31 ∧
      (colBD i + 2 * strD i ≤ colBD (i + 1) ∨ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ 4) ≤ colBD i) := by
  interval_cases i <;> decide +kernel

/-- **`GrpsOK` at every level** from X9's round tables (`TabW`, as `trIR_sem` leaves them), a heap of at least
`2^30` words, and the agreement fact (each round's list has `d + 3` positions). -/
theorem grpsOK {i : ℕ} (hi : i < 4) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 31 ≤ sz)
    (hT : TabW M₀ (rndD i) 0 (tbD i) (tSD i) (bfD i) (rndD i))
    (hL : ∀ r < rndD i, (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) r
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ r)).length = dD i + 3) :
    GrpsOK M₀ (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tbD i) (tSD i) C₀ (ncD i) sz
      (gsD i) 0 := by
  have hbf : ∀ k ≤ rndD i, bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < rndD i → (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) (r + j)
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ (r + j))).length = dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel
  all_goals
    simp only [gsD, GrpsOK]
    refine ⟨grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)), trivial⟩
    simp only [grpD] at hj
    interval_cases j <;> decide +kernel

/-! ## The starts are the ladder's (`ladG`) -/

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- **Level 0 starts from `midG0`'s candidate**. -/
theorem rep_start_0 {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 14 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dD 0) (candC (kapD 0) Tc hi) (Lvm6.Whir.midG0.L.cand hi U) :=
  rep_cand (ko := 17) (ℓ := 6) (h := 22) (κ' := 14) (ℓ' := 4) (h' := 21) (kq := 10) (t := 54) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 1 starts from `midG1`'s candidate. -/
theorem rep_start_1 {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 10 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dD 1) (candC (kapD 1) Tc hi) (Lvm6.Whir.midG1.L.cand hi U) :=
  rep_cand (ko := 13) (ℓ := 4) (h := 21) (κ' := 10) (ℓ' := 4) (h' := 20) (kq := 5) (t := 31) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 2 starts from `midG2`'s candidate. -/
theorem rep_start_2 {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 6 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dD 2) (candC (kapD 2) Tc hi) (Lvm6.Whir.midG2.L.cand hi U) :=
  rep_cand (ko := 9) (ℓ := 4) (h := 20) (κ' := 6) (ℓ' := 4) (h' := 19) (kq := 3) (t := 22) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- **Level 3 starts from `finG`'s final polynomial** (residual 6): its coefficients are `s`. -/
theorem rep_start_3 (s : List E2) : RepT (dD 3) (fun _ x ↦ s.getD x 0) (Lvm6.Whir.finG.Fv.fpoly s) := by
  have e : dD 3 = 2 ^ 6 - 1 + 4 := by decide
  rw [e, Lvm6.Whir.finG_eq]
  exact rep_fpoly (κ := 6) (ℓ := 4) (by norm_num) (by norm_num) s

end W1

end Lvm6.XG
