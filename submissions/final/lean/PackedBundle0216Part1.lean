import Lvm6XDescIR
import Lvm6XFront
import PackedBundle0176
import PackedBundle0172Part1

section BroadLvm6XDescProg
-- lvm6 X6b/X7a (X5 §1 `DescOk6`, X4 §6 items 1–2, F-X6b-4): the descent as an XIR program whose rounds and lanes
-- are loops: per level a transition and groups of rounds, per group one `loopK` over its rounds (builder, `lamIR`,
-- one `loopK` over the lanes: loader, `laneIR`, a copy addressed by the lane register); `DescOk6` from per-part
-- budgets (`descOk6_descX6`) and the program size `≤ 2^19` (`sizeIR_descX6_le`). X7a rewrote X6b's unrolled rounds.

/-!
# The descent program `descX6`

* **Loop registers** `248 … 255` (above every register `lamIR`/`laneIR` (`< 208`), the copy (`64 … 69`) and the
  parts (`AllBelow rRd`) write): `rRd` the level's round index, `rLn` the lane index, `rDs` the copy's destination
  `colB + str·q`, `rSt` the stride; `cRd`/`nRd`, `cLn`/`nLn` the counters.
* **`laneX`** `= ld ; laneIR ; cpyX` (`cpyX`: `2^ℓ` words from `outA` to `M[rDs]`, then `rDs += str`, `rLn += 1`).
  **`roundL g`** `= g.sb ; lamIR ; rLn, rDs, rSt := 0, colB, str ; loopK g.n laneX ; rRd += 1`.
  **`groupX g`** `= loopK g.nr (roundL g)`: `g.nr` rounds of `g.n` lanes with one builder `g.sb` and one loader
  `g.ld`, which read the round and lane from `rRd`, `rLn` (`Lvm6XDescLoop`: their `SbOk`/`LoadOkB` per round/lane).
* **`levelX i L`** `= L.tr ; rRd := 0 ; groupX` over `L.gs`; **`descX6 L fin`** `= levelX 3 ; … ; levelX 0 ; fin`.
  Level 0 needs six groups (its rounds have 6, 64, 32, 16, 8, 4 `K`-lanes: one uniform group would charge
  `6·64` lanes, `2^43.7` steps over `descCost6`); levels 1–4 one group of four rounds of `64` lanes.
* **`descOk6_descX6`**: `DescOk6 (descX6 L fin)` when every part is well formed, has no `loopT` and no output, is
  within its budget (the builder's `sbCap i n = 2^27 + n·2^(ht6 i + 13)` affine in the round's lanes, X9), the loop
  parts write no register from `rRd` on, and each level has at most `rds i` rounds and
  `lns i` lanes in all (`LevelOk`). **`sizeIR_descX6_le`**: `sizeIR (descX6 L fin) ≤ 2^19` (X6a's `size_extX6`) when
  level 0 has at most six groups, levels 1–4 one, and the parts are within `sbSz = 2^14`, `ldSz = trSz = finSz = 2^13`
  statements (`LevelSz`): `lamIR ≤ 16,064`, `laneIR ≤ 1,617` statements at every level.
* X4's unrolled round `roundX` (`RoundX`, `roundX_sem`) is kept: X6b's `roundX_semB` and the size finding use it.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-- A level transition's budget. -/ def trCap : ℕ := 2 ^ 38

/-! ## The loops (F-X6b-4) -/

/-- The round index (level-wide, from `0`). -/ def rRd : ℕ := 248
/-- The lane index (from `0`). -/ def rLn : ℕ := 249
/-- The copy's destination `colB + str·q`. -/ def rDs : ℕ := 250
/-- The stride. -/ def rSt : ℕ := 251
/-- The round counter. -/ def cRd : ℕ := 252
/-- Its count. -/ def nRd : ℕ := 253
/-- The lane counter. -/ def cLn : ℕ := 254
/-- Its count. -/ def nLn : ℕ := 255

/-- **The copy addressed by the lane register**: `2^ℓ` words from `outA B ℓ` to `M[rDs]`, then `rDs += rSt`,
`rLn += 1`. -/
def cpyX (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs])
    (.seq (mcpLoop (2 ^ ℓ)) (.blk [.op .add rDs rDs rSt, .op .add rLn rLn cOne]))

/-- **One lane**: the loader, `laneIR`, the copy. -/
def laneX (N ℓ m B : ℕ) (ld : XIR) : XIR := .seq ld (.seq (laneIR N ℓ m B) (cpyX ℓ B))

/-- **A group of rounds**: `nr` rounds of `n` lanes, `|S| = m`, one builder `sb` and one loader `ld` (they read the
round and the lane from `rRd`, `rLn`). -/
structure GroupX where
  sb : XIR
  ld : XIR
  nr : ℕ
  n : ℕ
  m : ℕ

/-- The lanes of a round, a loop. -/
def lanesX (N ℓ m B : ℕ) (ld : XIR) (n : ℕ) : XIR := .loopK cLn nLn (toWord n) (laneX N ℓ m B ld)

/-- **One round**: the builder, `Λ`, the lane registers, the lanes, the next round index. -/
def roundL (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq g.sb (.seq (lamIR N ℓ g.m B) (.seq (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) (.seq (lanesX N ℓ g.m B g.ld g.n) (.blk [.op .add rRd rRd cOne]))))

/-- **The rounds of a group**, a loop. -/
def groupX (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq (.blk [.const nRd (toWord g.nr)]) (.loopK cRd nRd (toWord g.nr) (roundL N ℓ B colB str g))

/-- A level's groups, in order. -/
def groupsX (N ℓ B colB str : ℕ) : List GroupX → XIR
  | [] => .blk []
  | g :: gs => .seq (groupX N ℓ B colB str g) (groupsX N ℓ B colB str gs)

/-- **One level**: the transition `tr`, then the groups of rounds (last round first), in the scratch `B` with the
copies at `colB + str·q`. -/
structure LevelX where
  tr : XIR
  gs : List GroupX
  B : ℕ
  colB : ℕ
  str : ℕ

/-! ## The parts' obligations -/

/-- A part: well formed, no `loopT`, no output, within `c` steps. -/
structure PartOk (P : XIR) (c : ℕ) : Prop where
  wf : WF P
  noLoopT : NoLoopT P
  outs : ∀ t, outs P t = 0
  cost : ∀ t, cost P t ≤ c

/-- A part inside the loops: also no register from `rRd` on as a destination. -/
structure LoopPart (P : XIR) (c : ℕ) : Prop extends PartOk P c where
  low : AllBelow rRd P

/-! ## Structure -/

theorem nw_cpyX (ℓ B : ℕ) {r : ℕ} (hr : rRd ≤ r) (h1 : r ≠ rDs) (h2 : r ≠ rLn) : ¬ Writes (cpyX ℓ B) r := by
  intro h
  simp only [cpyX, mcpLoop, mcpBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, or_false,
    exists_eq_or_imp, exists_eq_left, ySr, yStr, yDs, yN, yC, yV, cTmp, rDs, rLn, rRd, rSt] at h hr h1 h2
  omega

theorem wf_cpyX (ℓ B : ℕ) : WF (cpyX ℓ B) := by
  simp +decide [cpyX, mcpLoop, mcpBody, WF, Writes, Prim.dst, ySr, yDs, yStr, yV, yC, yN, rDs, rLn, rSt]

theorem noLoopT_cpyX (ℓ B : ℕ) : NoLoopT (cpyX ℓ B) := by simp [cpyX, mcpLoop, mcpBody, NoLoopT]

theorem outs_cpyX (ℓ B t : ℕ) : outs (cpyX ℓ B) t = 0 := by simp [cpyX, mcpLoop, mcpBody, outs]

theorem wf_laneX {N ℓ m B : ℕ} {ld : XIR} (hw : WF ld) : WF (laneX N ℓ m B ld) := ⟨hw, wf_laneIR .., wf_cpyX ..⟩

theorem nw_laneX {N ℓ m B : ℕ} {ld : XIR} (hl : AllBelow rRd ld) {r : ℕ} (hr : rRd ≤ r) (h1 : r ≠ rDs)
    (h2 : r ≠ rLn) : ¬ Writes (laneX N ℓ m B ld) r :=
  nw_seq (nw_of_allBelow hr hl) (nw_seq (nw_laneIR _ _ _ _ (by simp only [rRd] at hr; omega)) (nw_cpyX ℓ B hr h1 h2))

theorem nw_roundL_cRd {N ℓ B colB str : ℕ} {g : GroupX} (hs : AllBelow rRd g.sb) (hl : AllBelow rRd g.ld) :
    ¬ Writes (roundL N ℓ B colB str g) cRd :=
  nw_seq (nw_of_allBelow (by decide) hs) (nw_seq (nw_lamIR _ _ _ _ (by decide))
    (nw_seq (nw_blk (by simp +decide [Prim.dst, rLn, rDs, rSt, nLn, cRd]))
      (nw_seq (nw_loopK (by decide) (by decide) (nw_laneX hl (by decide) (by decide) (by decide)))
        (nw_blk (by simp +decide)))))

theorem wf_roundL {N ℓ B colB str : ℕ} {g : GroupX} (hs : WF g.sb) (hl : WF g.ld) (hla : AllBelow rRd g.ld) :
    WF (roundL N ℓ B colB str g) :=
  ⟨hs, wf_lamIR .., by simp +decide [WF, Prim.dst, rLn, rDs, rSt, nLn],
    ⟨⟨by decide, by decide, by decide⟩, by decide, nw_laneX hla (by decide) (by decide) (by decide), wf_laneX hl⟩,
    by simp +decide [WF]⟩

theorem groupX_struct {N ℓ B colB str : ℕ} {g : GroupX} {c c' : ℕ} (hs : LoopPart g.sb c) (hl : LoopPart g.ld c') :
    WF (groupX N ℓ B colB str g) ∧ NoLoopT (groupX N ℓ B colB str g) ∧
      ∀ t, outs (groupX N ℓ B colB str g) t = 0 := by
  refine ⟨⟨by simp +decide [WF, Prim.dst, nRd], ⟨by decide, by decide, by decide⟩, by decide,
    nw_roundL_cRd hs.low hl.low, wf_roundL hs.wf hl.wf hl.low⟩,
    ⟨trivial, hs.noLoopT, noLoopT_lamIR .., trivial, ⟨hl.noLoopT, noLoopT_laneIR .., noLoopT_cpyX ..⟩, trivial⟩,
    fun t ↦ ?_⟩
  simp only [groupX, roundL, lanesX, laneX, outs, hs.outs, hl.outs, outs_lamIR, outs_laneIR, outs_cpyX,
    Nat.add_zero, Nat.mul_zero]

/-! ## Cost -/

theorem cost_cpyX (ℓ B t : ℕ) (hℓ : 2 ^ ℓ < 2 ^ 64) : cost (cpyX ℓ B) t = 20 + 13 * 2 ^ ℓ := by
  simp only [cpyX, mcpLoop, mcpBody, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hℓ]
  norm_num
  try ring

theorem cost_laneX (N ℓ m B t : ℕ) (ld : XIR) (hN : ℓ + 1 ≤ N) (hN63 : N ≤ 63) (hm : m < 2 ^ 64)
    (hℓ : 2 ^ ℓ < 2 ^ 64) : cost (laneX N ℓ m B ld) t = cost ld t + laneCost N ℓ m + 22 + 13 * 2 ^ ℓ := by
  simp only [laneX, cost, (fd1_cost N ℓ m B t hN hN63 hm).2, cost_cpyX ℓ B t hℓ]
  ring

theorem cost_roundL (N ℓ B colB str t : ℕ) (g : GroupX) (hN : ℓ + 1 ≤ N) (hN63 : N ≤ 63) (hm : g.m < 2 ^ 64)
    (hℓ : 2 ^ ℓ < 2 ^ 64) (hn : g.n < 2 ^ 64) : cost (roundL N ℓ B colB str g) t =
      cost g.sb t + lamCost N ℓ g.m + 20 + g.n * (cost g.ld t + laneCost N ℓ g.m + 25 + 13 * 2 ^ ℓ) := by
  simp only [roundL, lanesX, cost, (fd1_cost N ℓ g.m B t hN hN63 hm).1, cost_laneX N ℓ g.m B t g.ld hN hN63 hm hℓ,
    blkSteps, List.length_cons, List.length_nil, toNat_toWord hn]
  norm_num
  ring

theorem cost_groupX (N ℓ B colB str t : ℕ) (g : GroupX) (hnr : g.nr < 2 ^ 64) :
    cost (groupX N ℓ B colB str g) t = 10 + g.nr * (cost (roundL N ℓ B colB str g) t + 3) := by
  simp only [groupX, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hnr]
  norm_num
  ring

/-! ## Program size: `sizeIR descX6 ≤ 2^19` -/

/-- The transition's size cap. -/ def trSz : ℕ := 2 ^ 13
theorem sizeIR_cpyX (ℓ B : ℕ) : sizeIR (cpyX ℓ B) = 34 := rfl

theorem sizeIR_groupX (N ℓ B colB str : ℕ) (g : GroupX) : sizeIR (groupX N ℓ B colB str g) =
    sizeIR g.sb + sizeIR g.ld + sizeIR (lamIR N ℓ g.m B) + sizeIR (laneIR N ℓ g.m B) + 72 := by
  simp only [groupX, roundL, lanesX, laneX, sizeIR, sizeIR_cpyX, blkSteps, List.length_cons, List.length_nil]
  norm_num
  omega

/-- `lamIR`'s size does not depend on `|S|` or the scratch base. -/
theorem sizeIR_lamIR_free (N ℓ m B : ℕ) : sizeIR (lamIR N ℓ m B) = sizeIR (lamIR N ℓ 0 0) := by
  have ht : ∀ h, sizeIR (treeIR N ℓ B h) = sizeIR (treeIR N ℓ 0 h) := by
    intro h
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [treeIR, tLevelIR, parentBody, sizeIR, bflyNIR, fwdNIR, ih, List.length_cons, List.length_nil]
  simp only [lamIR, sizeIR, leavesIR, dummiesIR, dummyBody, invsIR, wtabNIR, ht, List.length_cons, List.length_nil]

/-- `laneIR`'s size does not depend on `|S|` or the scratch base. -/
theorem sizeIR_laneIR_free (N ℓ m B : ℕ) : sizeIR (laneIR N ℓ m B) = sizeIR (laneIR N ℓ 0 0) := by
  simp only [laneIR, sizeIR, zeroGIR, synIR, synBody, corrIR, cosIR, bflyNIR, fwdNIR, List.length_cons,
    List.length_nil]

end Lvm6.X
end BroadLvm6XDescProg

section BroadPackedBundle0216Part1
section ScopeLvm6XDescLoad
-- lvm6 X6b (X4 §6 item 1): loaders that read the rows. X4's `LoadOk` fixes the lane's values for every state, which
-- a loader reading the heap cannot meet; `LoadOkB` takes them as a function of the heap below the scratch `B` (the
-- rows `read6IR` left), and the round's semantics is re-proved with it (`lanesIR_semB`, `roundIR_semB`,
-- `roundX_semB`). The loader of the round on the committed word (`ldRow`: one strided copy) meets it (`ldRow_ok`),
-- and its words are W1's `E2` lane components (`coord_laneVal`). New.

/-!
# Loaders from the rows

* **`LoadOkB I ld ℓ B M₀ y`**: from any state whose heap below `B` is `M₀`'s (and `fdEnd B ℓ` words), the loader
  writes `y` at `yA B ℓ` and no other heap word, keeps `Inv` and the output. `LoadOk → LoadOkB`.
* **`lanesIR_semB`**, **`roundIR_semB`**: X4's `lanesIR_sem`/`roundIR_sem` with `LoadOkB` (the round keeps the heap
  below `B`, so every lane's loader sees `M₀`). **`roundX_semB`**: after the agreement-set builder (`SbOk`).
* **`ldRow wB occ w B ℓ`** `= mcpIR (2^ℓ) (wB + w) occ (yA B ℓ)`: word `w` of every row (`read6IR`'s layout
  `wB + occ·p + w`). **`ldRow_ok`**: `LoadOkB … (fun p ↦ rdK M₀ (wB + occ·p + w))` when the rows lie below `B`.
* **`coord_laneVal`**: the `K`-components (`basisE2`) of W1's `E2` lane `s` of a row at levels `≥ 1` are the row's
  words `2s` and `2s + 1`: the round on the committed word loads lane `s`'s component `i` with `ldRow … (2s + i)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-- **A loader reading the heap below `B`.** -/
def LoadOkB (I : Array Word) (ld : XIR) (ℓ B : ℕ) (M₀ : Mem) (y : ℕ → BF64) : Prop :=
  ∀ s : St, Inv s.M → fdEnd B ℓ ≤ s.M.size → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
    (∀ j < 2 ^ ℓ, rdK (semXIR I ld s).M (yA B ℓ + j) = y j) ∧ Inv (semXIR I ld s).M ∧ (semXIR I ld s).o = s.o ∧
    ∀ x, regs ≤ x → (x < yA B ℓ ∨ yA B ℓ + 2 ^ ℓ ≤ x) → rd (semXIR I ld s).M x = rd s.M x

end Lvm6.X

end ScopeLvm6XDescLoad

section ScopeLvm6XGlueCp
-- lvm6 EXG (DP6 §2 item 2): the scatter copy `scpIR n src str dst` (`M[dst + str·i] := M[src + i]`, `i < n`), the
-- mirror of season 1's `mcpIR` (LvmXCopy: `M[dst + i] := M[src + str·i]`) with the stride on the destination; the
-- level glue interleaves a decoded tuple's lanes with it. Proofs follow `mcpBody_sem`/`mcpLoop_sem`/`mcpIR_sem`. New.

/-!
# The scatter copy

* `scpBody`: `M[yDs] := M[ySr]`, `ySr += 1`, `yDs += yStr`; `scpLoop n`, `scpIR n src str dst` (the pointers set).
* **`scpIR_sem`**: `n` words `M[dst + str·i] := M[src + i]`; every other heap cell kept; `Inv`.
* `cost_scpIR` (`16 + 13 n`), `sizeIR_scpIR` (`30`), `wf_scpIR`, `noLoopT_scpIR`, `outs_scpIR`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X

attribute [local irreducible] entryK storeM

/-- One word: `M[yDs] := M[ySr]`, `ySr += 1`, `yDs += yStr`. -/
def scpBody : XIR :=
  .seq (.load yV ySr) (.seq (.store yDs yV) (.blk [.op .add ySr ySr cOne, .op .add yDs yDs yStr]))

/-- `n` words from the pointers in `ySr`, `yDs`, `yStr`. -/
def scpLoop (n : ℕ) : XIR := .seq (.blk [.const yN (toWord n)]) (.loopK yC yN (toWord n) scpBody)

/-- **The scatter copy** `M[dst + str·i] := M[src + i]`, `i < n`. -/
def scpIR (n src str dst : ℕ) : XIR :=
  .seq (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)]) (scpLoop n)

theorem wf_scpIR (n src str dst : ℕ) : WF (scpIR n src str dst) := by
  simp +decide [scpIR, scpLoop, scpBody, WF, Writes, Prim.dst, ySr, yDs, yStr, yV, yC, yN, cTmp]

theorem noLoopT_scpIR (n src str dst : ℕ) : NoLoopT (scpIR n src str dst) := by
  simp [scpIR, scpLoop, scpBody, NoLoopT]

theorem outs_scpIR (n src str dst t : ℕ) : outs (scpIR n src str dst) t = 0 := by
  simp [scpIR, scpLoop, scpBody, outs]

theorem cost_scpIR (n src str dst t : ℕ) (hn : n < 2 ^ 64) : cost (scpIR n src str dst) t = 16 + 13 * n := by
  simp only [scpIR, scpLoop, scpBody, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hn]
  norm_num; ring

theorem sizeIR_scpIR (n src str dst : ℕ) : sizeIR (scpIR n src str dst) = 30 := rfl

/-- **One scattered word**: `M[d] := M[a]`, `ySr := a + 1`, `yDs := d + k`. -/
theorem scpBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a d k : ℕ} (ha2 : a + 1 < 2 ^ 64)
    (hd : regs ≤ d) (hd2 : d + k < 2 ^ 64) (hds : d < s.M.size)
    (hS : rd s.M ySr = toWord a) (hD : rd s.M yDs = toWord d) (hK : rd s.M yStr = toWord k) :
    rd (semXIR I scpBody s).M d = rd s.M a ∧
    rd (semXIR I scpBody s).M ySr = toWord (a + 1) ∧
    rd (semXIR I scpBody s).M yDs = toWord (d + k) ∧
    (∀ r, r ≠ yV → r ≠ ySr → r ≠ yDs → r ≠ cTmp → r ≠ d → rd (semXIR I scpBody s).M r = rd s.M r) ∧
    Inv (semXIR I scpBody s).M := by
  have hs := hM.1
  simp only [regs] at hs hd
  rw [scpBody, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := yV) (p := ySr) (by decide) (by decide) hS
    (by (clear * - ha2; omega))
  have z1 := size_sem I (.load yV ySr) s
  generalize semXIR I (.load yV ySr) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := yDs) (v := yV) (x := d) (by decide) (by decide)
    (by rw [l2 _ (by decide), hD]) (by simp only [regs]; (clear * - hd; omega)) (by (clear * - hd hd2; omega))
    (by (clear * - hds z1; omega))
  have z2 := size_sem I (.store yDs yV) s1
  generalize semXIR I (.store yDs yV) s1 = s2 at c1 c2 hM2 z2
  have hdr : ∀ r, r < regs → r ≠ d := fun r hr => by simp only [regs] at hr; (clear * - hd hd2 hr; omega)
  have e2 : ∀ r, r ≠ yV → r ≠ cTmp → r ≠ d → rd s2.M r = rd s.M r := fun r h1 h2 h3 =>
    (c2 r h3 h2).trans (l2 r h1)
  have h1 : rd s2.M cOne = 1 := hM2.2 0 (by decide)
  refine ⟨?_, ?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, inv_sem I (P := .blk [.op .add ySr ySr cOne,
    .op .add yDs yDs yStr]) (by simp +decide [WF]) hM2⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, ySr, yDs]; (clear * - hd hd2; omega)), c1, l1]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [ySr]; (clear * - hs z1 z2; omega)),
      e2 _ (by decide) (by decide) (hdr _ (by decide)), h1, hS, add_one_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, yDs]; (clear * - hs z1 z2; omega)), rd_set_ne (by decide),
      rd_set_ne (by decide), e2 _ (by decide) (by decide) (hdr _ (by decide)),
      e2 _ (by decide) (by decide) (hdr _ (by decide)), hD, hK, add_toWord]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst]; exact ⟨Ne.symm r2, Ne.symm r3⟩), e2 r r1 r4 r5]

/-- **The scatter loop**: from `ySr = src`, `yDs = dst`, `yStr = str`, `n` words `M[dst + str·i] := M[src + i]`. -/
theorem scpLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ} (hs1 : 0 < str)
    (hn : n < 2 ^ 64) (hsrc2 : src + n < 2 ^ 64) (hdst : regs ≤ dst) (hdst2 : dst + str * n < 2 ^ 64)
    (hdsts : ∀ i < n, dst + str * i < s.M.size) (hdisj : ∀ i < n, ∀ i' < n, src + i ≠ dst + str * i')
    (hsrcR : regs ≤ src)
    (hS : rd s.M ySr = toWord src) (hD : rd s.M yDs = toWord dst) (hK : rd s.M yStr = toWord str) :
    (∀ i < n, rd (semXIR I (scpLoop n) s).M (dst + str * i) = rd s.M (src + i)) ∧
    (∀ r, KeepC r → (∀ i < n, r ≠ dst + str * i) → rd (semXIR I (scpLoop n) s).M r = rd s.M r) ∧
    Inv (semXIR I (scpLoop n) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst hsrcR
  rw [scpLoop, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const yN (toWord n)]) (by simp +decide [WF, Prim.dst, yN]) hM
  have n0 : rd (semXIR I (.blk [.const yN (toWord n)]) s).M yN = toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [yN]; (clear * - hs; omega))]
  have k0 : ∀ r, r ≠ yN → rd (semXIR I (.blk [.const yN (toWord n)]) s).M r = rd s.M r :=
    fun r hr => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z0 := size_sem I (.blk [.const yN (toWord n)]) s
  generalize semXIR I (.blk [.const yN (toWord n)]) s = s0 at hM0 n0 k0 z0
  have hmono : ∀ i j, i < j → str * i < str * j := fun i j h => Nat.mul_lt_mul_of_pos_left h hs1
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M ySr = toWord (src + j) ∧ rd s'.M yDs = toWord (dst + str * j) ∧
    rd s'.M yStr = toWord str ∧ (∀ i < j, rd s'.M (dst + str * i) = rd s.M (src + i)) ∧
    (∀ r, KeepC r → (∀ i < j, r ≠ dst + str * i) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun r hr _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hS, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hK]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hE _ r4 r6, k0 _ r5]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I scpBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hsj : dst + str * j + str ≤ dst + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by (clear * - hj; omega))
      rw [Nat.mul_succ] at this; (clear * - this; omega)
    have hdj := hdsts j hj
    obtain ⟨b1, b2, b3, b4, hM'⟩ := scpBody_sem I s' i1 (a := src + j) (d := dst + str * j)
      (k := str) (by (clear * - hsrc2 hj; omega)) (by simp only [regs]; (clear * - hdst; omega))
      (by (clear * - hdst2 hsj; omega)) (by (clear * - hdj i2; omega)) i3 i4 i5
    have hd : ∀ x, x ≠ yC → rd (decS yC (semXIR I scpBody s')).M x =
        rd (semXIR I scpBody s').M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS hM' (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_,
      fun i hi => ?_, fun r hr hr2 => ?_⟩
    · rw [hd _ (by decide), b2, Nat.add_assoc]
    · rw [hd _ (by decide), b3, Nat.mul_succ, Nat.add_assoc]
    · rw [hd _ (by decide), b4 _ (by decide) (by decide) (by decide) (by decide)
        (by simp only [yStr] at *; (clear * - hdst; omega)), i5]
    · have hdx : ∀ x, regs ≤ x → x ≠ yC := fun x hx => by simp only [yC, regs] at *; (clear * - hx; omega)
      rw [hd _ (hdx _ (by simp only [regs]; (clear * - hdst; omega)))]
      by_cases hij : i = j
      · subst hij
        rw [b1, i7 _ (keepC_of_regs (show regs ≤ src + i by simp only [regs]; (clear * - hsrcR; omega)))
          (fun i' hi' => hdisj i hj i' (by (clear * - hi' hj; omega)))]
      · have hk := keepC_of_regs (show regs ≤ dst + str * i by simp only [regs]; (clear * - hdst; omega))
        have hne : dst + str * i ≠ dst + str * j := by
          rcases Nat.lt_or_gt_of_ne hij with h | h
          · have := hmono i j h; (clear * - this; omega)
          · have := hmono j i h; (clear * - this; omega)
        rw [b4 _ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.2 hne, i6 i (by (clear * - hi hij; omega))]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hd _ r4, b4 r r1 r2 r3 r6 (hr2 j (by (clear * - hj; omega))),
        i7 r ⟨r1, r2, r3, r4, r5, r6⟩ (fun i hi => hr2 i (by (clear * - hi; omega)))]
  have hfin := loopK_run I scpBody P s0 hM0 (c := yC) (n := yN) (K := n) (by decide) (by decide)
    (by decide) n0 hn h0 hstep
  exact ⟨hfin.2.2.2.2.2.1, fun r hr hr2 => hfin.2.2.2.2.2.2 r hr hr2, hfin.1⟩

/-- **The scatter copy**: `n` words `M[dst + str·i] := M[src + i]`; every other heap cell kept. -/
theorem scpIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ} (hs1 : 0 < str)
    (hn : n < 2 ^ 64) (hsrc2 : src + n < 2 ^ 64) (hsrcR : regs ≤ src) (hdst : regs ≤ dst)
    (hdst2 : dst + str * n < 2 ^ 64) (hdsts : ∀ i < n, dst + str * i < s.M.size)
    (hdisj : ∀ i < n, ∀ i' < n, src + i ≠ dst + str * i') :
    (∀ i < n, rd (semXIR I (scpIR n src str dst) s).M (dst + str * i) = rd s.M (src + i)) ∧
    (∀ r, regs ≤ r → (∀ i < n, r ≠ dst + str * i) → rd (semXIR I (scpIR n src str dst) s).M r = rd s.M r) ∧
    Inv (semXIR I (scpIR n src str dst) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst hsrcR
  rw [scpIR, semXIR_seq]
  have w0 : WF (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)]) :=
    by simp +decide [WF, Prim.dst, ySr, yStr, yDs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s
  have r0 : rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M ySr = toWord src ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yDs = toWord dst ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yStr = toWord str := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, ySr, yStr, yDs]; (clear * - s I n src str dst hs z0; omega))) only [rd_set_self, rd_set_ne]
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
      .const yDs (toWord dst)]) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, ySr, yStr, yDs] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s = s0 at hM0 z0 r0 k0
  obtain ⟨a1, a2, a3⟩ := scpLoop_sem I s0 hM0 hs1 hn hsrc2 (by simp only [regs]; (clear * - hdst; omega)) hdst2
    (fun i hi => by rw [z0]; exact hdsts i hi) hdisj (by simp only [regs]; (clear * - hsrcR; omega))
    r0.1 r0.2.1 r0.2.2
  refine ⟨fun i hi => ?_, fun r hr hr2 => ?_, a3⟩
  · rw [a1 i hi, k0 _ (by simp only [regs]; (clear * - hsrcR; omega))]
  · rw [a2 r (keepC_of_regs hr) hr2, k0 r hr]

end Lvm6.X

end ScopeLvm6XGlueCp
end BroadPackedBundle0216Part1
