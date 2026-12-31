-- lvm6 EXG (DP6 §2 item 3): the concrete descent (at `P17` heights since PORT17 X1). Per level a layout (buffers, tables, scratch, columns)
-- in the `2^31` words, the groups (level 0: six one-round groups of 4, 8, 16, 32, 64, 67 columns; levels 1–4: one
-- group of four rounds × 32 columns), the transitions with the level glue (`tr0M`, `trM`, `trF`) and `finX`
-- (`finIR`, the 34 stack slots from level 0's real columns). Proved: `GroupOk` of every group, `LevelOk` at levels
-- 1–4, `LevelSz`, `sizeIR ≤ 2^19`, **`DescOk6`** (directly: level 0's 191 columns exceed `lns 0 = 130`, so `LevelOk 0`
-- fails — `not_levelOk_0` — but the whole descent is within `descCost6 + 2^43`), the layout facts `levelX_cols`
-- and `glueIR_cols` need, and `GrpsOK` from X9's tables and the agreement fact (`grpsOK`). New.
import Lvm6XGlue
import Lvm6WhirProg

/-!
# The descent (at `P17`: heights `ht6 = 20 … 16`, `kapD = 18, 14, 10, 6, 2`)

* `kapD i`, `rndD i`, `dD i = 2^κ − 1 + ℓ`: W1's `ladD` levels at `P17` (PORT17, X1): `(κ, ℓ) = (18,6), (14,4), (10,4), (6,4), (2,4)`.
* Layout: `bfD i k` (buffer `k`, `bsz` words; levels 1–4 buffer `0` is the committed rows `wB6 i`), `tbD`, `tSD`,
  `BD`, `colBD`, `strD i = 2^ht6 i`. At `P18` level 0 (last in time) used `[2^28, 2^31)` and
  `[wB6 0 + 46·2^21, 2^28)`, levels 1–4 `[331350016, 470696192 + 32·2^17)`; at `P17` the bases are kept and every
  table and column block halves with its height.
* `gsD`, `ncD` (columns at round `r`: `2·2^r`; level 0 ends with 67 = lanes `0 … 33` real and imaginary, enough
  for the 34 stack slots), `FrontA` (the cells the front fills: challenge pairs, high parts, final scalars), `LvD`,
  `finX`.
* **`groupOk`**, **`levelOk`** (`1 ≤ i < 3`), **`not_levelOk_0`**, **`levelSz`**, **`sizeIR_desc`**,
  **`descOk6`**, **`grpsOK`**, `layoutD`, `glueLay`; `rep_start_0 … _4`: the starts are W1's
  `mid0 … mid3` candidates and `finD`'s final polynomial (`rep_cand`, `rep_fpoly`).
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-! ## Parameters -/

/-- Level `i`'s message variables (W1's `ladD`). -/
def kapD : ℕ → ℕ
  | 0 => 17
  | 1 => 13
  | 2 => 8
  | 3 => 6
  | _ => 2

/-- Level `i`'s fold rounds. -/
def rndD : ℕ → ℕ
  | 0 => 5
  | 2 => 5
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + ℓ`. -/
def dD (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndD i

/-! ## The layout -/

/-- Buffer `k` of level `i` (`bsz (ht6 i) 0 (rndD i) k` words). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [10200547328, 12348030976, 13421772800, 13958643712, 14227079168, 14361296896].getD k 0
  | 1, k => [4294967296, 18253611008, 18790481920, 19058917376, 19193135104].getD k 0
  | 2, k => [5368709120, 7784628224, 8321499136, 8589934592, 8724152320, 8791261184].getD k 0
  | 3, k => [5368709120, 8858370048, 8925478912, 8959033344, 8975810560].getD k 0
  | _, k => [5502926848, 9126805504, 9160359936, 9177137152, 9185525760].getD k 0

/-- The loaders' table. -/
def tbD : ℕ → ℕ
  | 0 => 14428405760
  | 1 => 19260243968
  | 2 => 8824815616
  | 3 => 8992587776
  | _ => 9193914368

/-- The builder's table. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch. -/
def BD : ℕ → ℕ
  | 0 => 14428406784
  | 1 => 19260244992
  | 2 => 8824816640
  | 3 => 8992588800
  | _ => 9193915392

/-- The columns. -/
def colBD : ℕ → ℕ
  | 0 => 14798553088
  | 1 => 19630391296
  | 2 => 9010413568
  | 3 => 9059696640
  | _ => 9227468800

/-- The column stride. -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

/-! ## The groups -/

/-- A group of level `i`: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K, ldF (tbD i) (BD i) (ht6 i), nr, n,
    dD i + 3⟩

/-- Level `i`'s groups. -/
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 1 4 2, grpD 0 1 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32]
  | 1 => [grpD 1 1 4 2, grpD 1 1 8 4, grpD 1 1 16 8, grpD 1 1 32 16]
  | 2 => [grpD 2 1 4 2, grpD 2 1 8 4, grpD 2 1 16 8, grpD 2 1 32 16, grpD 2 1 64 32]
  | i => [grpD i 4 32 16]

/-- The columns at round `r` of level `i`. -/
def ncD (_ r : ℕ) : ℕ := 2 * 2 ^ r

/-- **The cells the front fills**: the challenge pairs `ch i k` (W1's `(α, β)` of round `k` of level `i`, two `E2`),
the high parts `hi i` (`E2` scalar `k` at `hi i + 2k`), the final scalars `s`. -/
structure FrontA where
  ch : ℕ → ℕ → ℕ
  hi : ℕ → ℕ
  s : ℕ

/-- **The levels** (`P17`): level 0 glues level 1's columns and expands the committed rows; levels 1–3 glue the
next level's columns; level 4 starts from `s`. -/
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (kapD 1) 4 (colBD 1) (strD 1) (F.hi 0) (colBD 0) (strD 0) (ht6 0) (wB6 0) (bfD 0) (F.ch 0)
      (tbD 0) (tSD 0), gsD 0, BD 0, colBD 0, strD 0⟩
  | 2 => ⟨trF (kapD 2) 5 F.s (colBD 2) (strD 2) (ht6 2) (bfD 2) (F.ch 2) (tbD 2) (tSD 2), gsD 2, BD 2,
      colBD 2, strD 2⟩
  | i => ⟨trM (kapD (i + 1)) (rndD (i + 1)) 4 (colBD (i + 1)) (strD (i + 1)) (F.hi i) (colBD i) (strD i) (ht6 i) (bfD i)
      (F.ch i) (tbD i) (tSD i), gsD i, BD i, colBD i, strD i⟩

/-- **The level-0 map**: stack half-slot `m` from level 0's column `2m` (lane `m`, real part). -/
def finX : XIR := finIR (fun m ↦ colBD 0 + strD 0 * (2 * m)) 32

/-! ## Groups and levels within budget -/

theorem dD_le {i : ℕ} (hi : i < 3) : dD i + 3 ≤ 2 ^ ht6 i := by
  interval_cases i <;> decide +kernel

theorem sbPart {i : ℕ} (hi : i < 3) (B colB str tS K n : ℕ) (hK : 2 * K ≤ n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (ht6 i + 1) (ht6 i) B colB str (dD i) tS K) (sbCap i n) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dD_le hi
    have h21 := ht6_le i
    have hp : 2 ^ ht6 i ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) h21
    have e21 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by omega) (lt_of_le_of_lt hp (by norm_num)) (by omega) hK64]
    have h1 := sbCost_le (K := K) h21 (show dD i + 1 ≤ 2 ^ ht6 i by omega)
    have h2 : K * 2 ^ (ht6 i + 13) ≤ n * 2 ^ (ht6 i + 12) := by
      have hm := Nat.mul_le_mul_right (2 ^ (ht6 i + 12)) hK
      have he : K * 2 ^ (ht6 i + 13) = (2 * K) * 2 ^ (ht6 i + 12) := by rw [pow_succ]; ring
      omega
    simp only [sbCap]
    omega
  low := allBelow_sbIR ..

theorem grpOk {i : ℕ} (hi : i < 3) (nr n K : ℕ) (hK : 2 * K ≤ n) (hK64 : K < 2 ^ 64) (hn : n ≤ lns i) :
    GroupOk i (grpD i nr n K) :=
  ⟨sbPart hi _ _ _ _ K n hK hK64, ⟨ldF_part _ _ (ht6_le i), allBelow_ldF ..⟩, dD_le hi, hn⟩

theorem groupOk {i : ℕ} (hi : i < 3) : ∀ g ∈ gsD i, GroupOk i g := by
  intro g hg
  interval_cases i <;> simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
  · rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact grpOk (by decide) _ _ _ (by norm_num) (by norm_num) (by simp [lns])
  · rcases hg with rfl | rfl | rfl | rfl <;>
      exact grpOk (by decide) _ _ _ (by norm_num) (by norm_num) (by simp [lns])
  · rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact grpOk (by decide) _ _ _ (by norm_num) (by norm_num) (by simp [lns])

theorem trPart (F : FrontA) {i : ℕ} (hi : i < 3) : PartOk (LvD F i).tr trCap := by
  interval_cases i
  · exact tr0M_part _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by decide)
  · exact trM_part _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · exact trF_part _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by decide)

/-- **`LevelOk` at levels 1–4.** -/
theorem levelOk (F : FrontA) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) : LevelOk i (LvD F i) := by
  refine ⟨trPart F hi, ?_, ?_, ?_, ?_⟩
  · have := groupOk hi
    interval_cases i <;> exact this
  all_goals interval_cases i <;> simp [LvD, gsD, grpD, rds, lns]

/-- Level 0's columns: `4 + 8 + 16 + 32 + 64 = 124`. -/
theorem lanesD_0 (F : FrontA) : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 124 := by
  simp [LvD, gsD, grpD]

/-! ## Sizes -/

theorem sizeIR_finIR (src : ℕ → ℕ) : ∀ k, sizeIR (finIR src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIR, sizeIR, sizeIR_finIR src k]
    rw [show sizeIR (mcpIR stride6 (src k) 1 (colB6 + k * stride6)) = 30 from rfl]
    ring

theorem levelSz (F : FrontA) {i : ℕ} (hi : i < 3) : LevelSz i (LvD F i) := by
  have hsb : ∀ g ∈ gsD i, sizeIR g.sb ≤ sbSz := by
    intro g hg
    have e1 : sizeIR (wtabNIR (ht6 i + 1) (tbA' (BD i) (ht6 i))) ≤ 1200 := by
      interval_cases i <;> decide +kernel
    have e2 : sizeIR (fwdNIR (ht6 i + 1) (ht6 i) (tbA' (BD i) (ht6 i))) ≤ 200 := by
      interval_cases i <;> decide +kernel
    have key : ∀ K, sizeIR (sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K) ≤ sbSz :=
      fun K ↦ by
        have := sizeIR_sbIR_le (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K
        simp only [sbSz]; omega
    interval_cases i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key _
  have hld : ∀ g ∈ gsD i, sizeIR g.ld ≤ ldSz := by
    intro g hg
    have key : sizeIR (ldF (tbD i) (BD i) (ht6 i)) ≤ ldSz := by rw [sizeIR_ldF]; simp only [ldSz]; norm_num
    interval_cases i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key
  interval_cases i
  · exact ⟨sizeIR_tr0M_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trM_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trF_le _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩

/-- **The descent fits `2^19` statements** (`P17`). -/
theorem sizeIR_desc (F : FrontA) : sizeIR (descX6 (LvD F) finX) ≤ 2 ^ 19 :=
  sizeIR_descX6_le (fun i hi ↦ levelSz F hi) (by rw [finX, sizeIR_finIR]; simp only [finSz]; norm_num)

theorem sizeIR_desc_tight (F : FrontA) : sizeIR (descX6 (LvD F) finX) ≤ 460000 := by
  have h0 := sizeIR_levelX_le (levelSz F (i := 0) (by norm_num))
  have h1 := sizeIR_levelX_le (levelSz F (i := 1) (by norm_num))
  have h2 := sizeIR_levelX_le (levelSz F (i := 2) (by norm_num))
  simp only [gCap, trSz] at h0 h1 h2
  have hf : sizeIR finX ≤ 1000 := by rw [finX, sizeIR_finIR]; norm_num
  rw [descX6, sizeIR_seq, sizeIR_seq, sizeIR_seq]
  omega

/-! ## `DescOk6` -/

theorem levelX_struct' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g) :
    WF (levelX i L) ∧ NoLoopT (levelX i L) ∧ ∀ t, outs (levelX i L) t = 0 := by
  obtain ⟨a, b, c⟩ := groupsX_struct i L.B L.colB L.str L.gs hg
  exact ⟨⟨htr.wf, by simp +decide [WF], a⟩, ⟨htr.noLoopT, trivial, b⟩,
    fun t ↦ by simp only [levelX, outs, htr.outs, c, Nat.add_zero]⟩

/-- A level's cost from its actual rounds and columns (no `LevelOk` needed). -/
theorem cost_levelX_le' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g)
    (hnr : ∀ g ∈ L.gs, g.nr ≤ rds i) (t : ℕ) :
    cost (levelX i L) t ≤ trCap + 4 +
      (L.gs.map GroupX.nr).sum * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 31 + 23) +
        (L.gs.map fun g ↦ g.nr * g.n).sum * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 +
          13 * 2 ^ ht6 i + 2 ^ (ht6 i + 12)) + 11 * L.gs.length := by
  have h1 := cost_groupsX_le i L.B L.colB L.str t L.gs fun g hg' ↦ ⟨hg g hg', hnr g hg'⟩
  have h4 := htr.cost t
  have e : cost (.blk [.const rRd 0]) t = 1 := rfl
  simp only [levelX, cost] at e ⊢
  omega

/-- A level's bound at its actual rounds `R`, columns `Ln` and groups `G` (`cost_levelX_le'`). -/
def lvB (i R Ln G : ℕ) : ℕ :=
  trCap + 4 + R * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 31 + 23) +
    Ln * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 12)) + 11 * G

/-- The numbers: five levels at their actual rounds and columns, and `fin`, within `descCost6 + 2^43`. -/
theorem budgetD :
    lvB 0 5 124 5 + lvB 1 4 60 4 + lvB 2 5 124 5 + finCap + 3 ≤
      descCost6 + 38000000000000 := by
  simp only [lvB, descCost6, descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, bflyCF, fwdCF, wtabC,
    trCap, ldCap, finCap]
  norm_num

theorem nrD {i : ℕ} (hi : i < 3) : ∀ g ∈ gsD i, g.nr ≤ rds i := by
  intro g hg
  interval_cases i
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [grpD, rds]

theorem cost_descX6 (L : ℕ → LevelX) (fin : XIR) (t : ℕ) : cost (descX6 L fin) t =
    cost (levelX 2 (L 2)) t + (cost (levelX 1 (L 1)) t +
      (cost (levelX 0 (L 0)) t + cost fin t + 1) + 1) + 1 := rfl

/-- **`DescOk6` of the descent** (`P17`). -/
theorem descOk6 (F : FrontA) : DescOk6 (descX6 (LvD F) finX) := by
  have hg : ∀ i < 3, ∀ g ∈ (LvD F i).gs, GroupOk i g := fun i hi ↦ by
    have := groupOk hi; interval_cases i <;> exact this
  have hn : ∀ i < 3, ∀ g ∈ (LvD F i).gs, g.nr ≤ rds i := fun i hi ↦ by
    have := nrD hi; interval_cases i <;> exact this
  obtain ⟨w2, n2, o2⟩ := levelX_struct' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := levelX_struct' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := levelX_struct' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num))
  have hf := finIR_part32 (fun m ↦ colBD 0 + strD 0 * (2 * m))
  refine ⟨⟨w2, w1, w0, hf.wf⟩, ⟨n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have of : outs finX t = 0 := hf.outs t
    simp only [descX6, outs, o2, o1, o0, of]
  · have c0 : cost (levelX 0 (LvD F 0)) t ≤ lvB 0 5 124 5 := by
      have h := cost_levelX_le' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num)) (hn 0 (by norm_num)) t
      have e1 : ((LvD F 0).gs.map GroupX.nr).sum = 5 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 124 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 0).gs.length = 5 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c1 : cost (levelX 1 (LvD F 1)) t ≤ lvB 1 4 60 4 := by
      have h := cost_levelX_le' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num)) (hn 1 (by norm_num)) t
      have e1 : ((LvD F 1).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 1).gs.map fun g ↦ g.nr * g.n).sum = 60 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 1).gs.length = 4 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c2 : cost (levelX 2 (LvD F 2)) t ≤ lvB 2 5 124 5 := by
      have h := cost_levelX_le' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num)) (hn 2 (by norm_num)) t
      have e1 : ((LvD F 2).gs.map GroupX.nr).sum = 5 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 2).gs.map fun g ↦ g.nr * g.n).sum = 124 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 2).gs.length = 5 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have cf : cost finX t ≤ finCap := hf.cost t
    have hb := budgetD
    rw [cost_descX6]
    omega

/-! ## Layout facts -/

/-- **The layout facts** `levelX_cols` and `groupSem_L` need, at every level. -/
theorem layoutD {i : ℕ} (hi : i < 3) :
    ht6 i + 1 ≤ 64 ∧ regs ≤ BD i ∧ fdEnd (BD i) (ht6 i) < 2 ^ 64 ∧
      (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i ∧ dD i + 3 ≤ 2 ^ ht6 i ∧ fdEnd (BD i) (ht6 i) ≤ colBD i ∧
      2 ^ ht6 i ≤ strD i ∧ regs ≤ tbD i ∧ regs ≤ tSD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧
      tSD i + 2 * rndD i + 1 < BD i ∧ colBD i + strD i * 64 ≤ 2 ^ 35 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–3 (from level `i + 1`'s columns): `κ_i = 4 + κ_{i+1}`, the start
columns' two rows hold `2^κ + ℓ` coefficients, the regions are disjoint and inside `2^31`. -/
theorem glueLay {i : ℕ} (hi : i < 2) :
    kapD i = rndD (i + 1) + kapD (i + 1) ∧ regs ≤ colBD i ∧ regs ≤ colBD (i + 1) ∧
      2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i ≤ strD i ∧ 2 ^ kapD (i + 1) ≤ strD (i + 1) ∧
      colBD i + 3 * strD i < 2 ^ 64 ∧ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) < 2 ^ 64 ∧
      colBD i + 2 * strD i ≤ 2 ^ 35 ∧
      (colBD i + 2 * strD i ≤ colBD (i + 1) ∨ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) ≤ colBD i) := by
  interval_cases i <;> decide +kernel

/-! ## `GrpsOK` from X9's tables -/

/-- **A group's `GrpOK`** from the round tables (`TabW`) and per-round numeric layout facts. -/
theorem grpOK_of {M₀ : Mem} {N ℓ B colB str d tb tS J : ℕ} {bf : ℕ → ℕ} {C₀ : ℕ → ℕ → BF64} {nc : ℕ → ℕ}
    {sz : ℕ} {g : GroupX} {r K : ℕ} (hT : TabW M₀ J 0 tb tS bf J) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ : J < 63)
    (hsb : g.sb = sbIR N ℓ B colB str d tS K) (hld : g.ld = ldF tb B ℓ) (hm : g.m = d + 3) (hK : K < 2 ^ 64)
    (h64 : colB + str * g.n < 2 ^ 64) (hsz : colB + str * g.n ≤ sz) (hr : r + g.nr ≤ J)
    (hR : ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ 2 * 2 ^ (r + j) ≤ K ∧
      2 * 2 ^ (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧ 2 * 2 ^ (1 + (r + j)) ≤ 4096 ∧
      regs ≤ bf (J - (r + j)) ∧ bf (J - (r + j)) + 2 * 2 ^ (r + j) * 2 ^ ℓ ≤ B ∧
      regs ≤ bf (J - 1 - (r + j)) ∧ bf (J - 1 - (r + j)) + g.n + 2 * 2 ^ (1 + (r + j)) * (2 ^ ℓ - 1) ≤ B)
    (hL : ∀ j < g.nr, (sbList M₀ N ℓ d tS (r + j) (colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3) :
    GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r := by
  refine ⟨K, hsb, hld, hm, hK, h64, hsz, by omega, fun j hj ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := TabW.entries hT hbf (by omega) (r := r + j) (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hR j hj
  rw [a1, a2, a3, a4]
  simp only [Nat.zero_add]
  refine ⟨b1, b2, b3, b4, b5, b6, b7, fun q hq p hp ↦ ?_, fun q hq ↦ ⟨by omega, fun p hp ↦ ?_⟩, hL j hj⟩
  · have := Nat.mul_le_mul_left (2 * 2 ^ (r + j)) (show p + 1 ≤ 2 ^ ℓ by omega)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left (2 * 2 ^ (1 + (r + j))) (show p ≤ 2 ^ ℓ - 1 by omega)
    omega

/-- **`GrpsOK` at every level** from X9's round tables (`TabW`, as `trIR_sem` leaves them), a heap of at least
`2^31` words, and the agreement fact (each round's list has `d + 3` positions). -/
theorem grpsOK {i : ℕ} (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 35 ≤ sz)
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
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel
  · simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel
  · simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel

/-! ## The starts are W1's -/

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- **Level 0 starts from W1's candidate**: `candC (kapD 0)` holds `mid0`'s `cand hi U` for level 1's decoded `U`. -/
theorem rep_start_0 {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 13 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dD 0) (candC (kapD 0) Tc hi) (Lvm6.Whir.mid0.L.cand hi U) :=
  rep_cand (ko := 16) (ℓ := 5) (h := 25) (κ' := 13) (ℓ' := 4) (h' := 24) (kq := 5) (t := 27) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 1 starts from `mid1`'s candidate. -/
theorem rep_start_1 {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 8 - 1 + 5) Tc U)
    (hi : List E2) : RepT (dD 1) (candC (kapD 1) Tc hi) (Lvm6.Whir.mid1.L.cand hi U) :=
  rep_cand (ko := 12) (ℓ := 4) (h := 24) (κ' := 8) (ℓ' := 5) (h' := 24) (kq := 3) (t := 20) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 2 starts from the terminal coefficients. -/
theorem rep_start_2 (s : List E2) : RepT (dD 2) (fun _ x ↦ s.getD x 0) (Lvm6.Whir.finD.Fv.fpoly s) :=
  rep_fpoly (κ := 8) (ℓ := 5) (by norm_num) (by norm_num) s

end W1

end Lvm6.X
