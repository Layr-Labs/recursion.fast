-- Shape B (`P17B`, `081-43L-23`, `26x25x23-TIGHT-b224`): `M = 22`, 43 occupied `2^16`-word lanes (`W = h42` 16-plane Subfield32),
-- no tree batch, `κ_s = 13` unpacked `D = 3, S = 8` sponge (`b1-mid`), typed over `Q2` without Hotwire or mini-bus (algebraic `rv`, `E(16)` `wSlices`),
-- shared-`(f, g)` 2-slice ring-switch (`ringPartB`), 3-level WHIR `fold = [6, 4, 4]`, `ht = [26, 25, 23]`, `q = [21, 16, 14]`,
-- `tail = 0` (direct `P_final`), `finalLen = 260`, `J₀ = 8`, `L₀ = 2326`, `qS = 1684`, `piLen = 70336`.
import Lvm6FormatP17
import Lvm6Params17BS

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (`M = 22`, `κ_s = 13`, direct `S_flat` region sum, direct `Φ_Q` check,
no Hotwire, no mini-bus). Sponge caller (`h = 13`: `13 × G(1)`, `G(4) D(7) E(1)`) and link (`18 × G(1)`: `b1-link`,
no shift rounds). Typed phases over `Q2`: `21 × G(1)` (τ), 21 eq rounds, `E(2)`; `G(2)` (γ); 22 plain wiring rounds,
`E(4)` (matrices), `E(1)` (region total); `2 × G(1)` (κ, `no-fold`). `bus := []`. -/
def subTB : SubT where
  spCaller := rep 13 [.G 1] ++ [.G 4, .D 8]
  spLink := rep 18 [.G 1]
  typed := rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 2] ++
    rep 21 (rnd 2 2) ++ [.E 16]
  bus := []

/-- **The pure-node final shape `P17B`** (`M = 22`, `κ_s = 13`, 43 lanes, 3-level WHIR `[6, 4, 4]`,
`R = [10, 13, 15]`, `ht = [26, 25, 23]`, `queries = [21, 16, 14]`, `tail = 0`, `finalLen = 260`,
`J₀ = 7`, `L₀ = 2326`, `qS = 1676`, `piLen = 69848`, `no-fold`). Threshold groups have schedule grind `0`
(the threshold check `lane < T` is in the verifier program `grp6T`). -/
def P17B : Shape :=
  { P17 with
    κs := 13
    M := 22
    lanes := 43
    levels := [⟨26, 0, 344, 21, 6, 0, 0, 0⟩, ⟨25, 0, 256, 16, 4, 0, 0, 0⟩,
      ⟨23, 0, 256, 14, 4, 0, 0, 0⟩]
    tail := 0
    finalLen := 260
    subT := subTB
    gRing := 0
    J₀ := 7
    qS := 1676
    L₀ := 2326
    piLen := 69848 }

/-- Layer 0 of the unpacked multi-segment Keccak sponge (`D = 3, S = 8`, 9-round pure-eq Gruen `(z, y)` +
5-column linear-`b₀` tail `E(4) G(3)`). -/
def spongeLayerB0 (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 4, .G 3]

/-- Layers 1–2 of the unpacked multi-segment Keccak sponge (`D = 3, S = 8`, 9-round `(z, y)` +
5-column linear-`b₀` tail `E(4) G(3)`). -/
def spongeLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4, .G 3]

/-- Unpacked multi-segment Keccak core of shape B (`D = 3, S = 8`, `b1-mid`: no middle slot rounds,
8 input slot rounds, 63 transmitted slices). -/
def spongeCoreB (sh : Shape) : List Item :=
  [.E 1] ++ spongeLayerB0 sh.κs ++ rep 2 (spongeLayerB sh.κs) ++
    rep 8 (rnd 2 2) ++ [.E 63]

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 3, S = 8`), and link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink

/-- **§6.1 at shape B with two OOD points**: cap, bind, `2M` draws (`z₀, z₀' ∈ E^M`), both values `y₀, y₀'`. -/
def commitPartB (sh : Shape) : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]

/-- **§6.5 at shape B (1 ring-switch map: sponge slices only)**: bind, `G(gRing)`, 16 draws (`16` ring coords + `λ₀`). -/
def ringPartB (sh : Shape) : List Item := [.B, .G sh.gRing, .D 16]

/-- Shape B's opening level `i` (§6.6): two OOD points at the next level and a bind `.B` after `.E sh.finalLen`. -/
def levelPartB (sh : Shape) (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * sh.nu (i + 1) - 1), .E 2,
        .pos i (sh.lvl i).gQuery, .D 1, .open i, .E 1]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)

/-- Shape B's opening section (§6.6), all levels. -/
def openPartB (sh : Shape) : List Item := (List.range sh.levels.length).flatMap (levelPartB sh)

/-- **The schedule of shape B**: child B's accumulator point (`E(43)`), §6.1, §6.3 (`κ_s = 13`, `D = 3, S = 8`),
typed phases over `Q2`, empty `bus`, §6.5 (`ringPartB`, 1 ring-switch map), §6.6. No §6.2. -/
def sched6B (sh : Shape) : List Item :=
  [.E sh.phiVars] ++ commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++
    openPartB sh

/-- **Level `i` of shape B as V1's `Lev`**: level 0's committed row is **64 words** (58 occupied lanes at its end:
`replicate 6 0 ++ row`, so `laneVal true row s = row.getD (63 − s)` reads half-slot `s`); later levels are `Shape.lev`'s. -/
def levB (sh : Shape) (i : ℕ) : V.Lev :=
  if i = 0 then ⟨(sh.lvl 0).ht, (sh.lvl 0).lv, 64, sh.lanes, (sh.lvl 0).nOpen⟩ else sh.lev i

/-- The levels of shape B as V1's `Lev`s. -/
def levsB (sh : Shape) : List V.Lev := (List.range sh.levels.length).map (levB sh)

/-- **The shape V1's scheme walks at shape B**. -/
def toVB (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, levsB sh, sched6B sh⟩

/-- The number of queries of an accepted shape-B proof (`q₀`, the seed, the schedule's). -/
def qSOfB (sh : Shape) : ℕ := 2 + V.queriesOf (levsB sh) (sched6B sh)

/-- The length of a shape-B `BODY`. -/
def bodyLenB (sh : Shape) : ℕ := V.bytesOf (levsB sh) (sched6B sh)

/-- The length of a shape-B proof. -/
def piLenOfB (sh : Shape) : ℕ := hdrLen sh + bodyLenB sh

/-- The length rule for shape B's schedule. -/
def fsLenOKB (sh : Shape) : Bool := V.fsLenOK (levsB sh) (sched6B sh)

/-- `shapeOK` with level 0's fold 6 (shape B folds `M = 22` as `6 + 4 + 4 + 8`, direct `P_final` with `tail = 0`). -/
def shapeOKB (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 2 ^ (sh.lvl 0).fold) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 6) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + Params17B.residualLog = sh.M) &&
    decide (sh.finalLen = 2 ^ Params17B.residualLog + (sh.lvl (sh.levels.length - 1)).fold) &&
    (levsB sh).all (fun l => V.capOfL (levsB sh) l.ht l.wd == l.lv && V.occL (levsB sh) l.ht l.wd == l.oc)

/-! ## The counts of `P17B` (kernel-checked against `Lvm6.Params17B` / `Lvm6.Params17BS`) -/

/-- **`qS` is the schedule's query count** (1,686). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (73,664 = 824 + 72,840). -/
theorem piLen_P17B : piLenOfB P17B = P17B.piLen := by decide +kernel

/-- **The length rule holds** for shape B's schedule. -/
theorem fsLenOK_P17B : fsLenOKB P17B = true := by decide +kernel

theorem shapeOKB_P17B : shapeOKB P17B = true := by decide +kernel

/-- The seed and header of `P17B` are `P17`'s (`phiVars = 43`). -/
theorem seedLen_P17B : seedLen P17B = 856 ∧ hdrLen P17B = 824 := by decide

/-- **`Params17B.qS` is the schedule's count.** -/
theorem qS_eq_params17B : qSOfB P17B = Params17B.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2`. -/
theorem qV_ok_P17B : Params17B.qV ≤ 2 ^ 16 ∧ qSOfB P17B * 3 / 2 ≤ Params17B.qV := by decide +kernel

/-- **The caps and occupied words agree with `P17`'s at every colliding `(height, row width)`** (none collide). -/
theorem caps_agree_P17B :
    (levsB P17B).all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

/-- **`P17B` is the slack ledger's row** (`Lvm6.Params17BS`, direct `P_final` `tail = 0`). -/
theorem P17B_params :
    P17B.M = Params17B.stackLog ∧ P17B.lanes = Params17B.leaf0Lanes ∧ P17B.tail = 0 ∧
    P17B.J₀ = Params17BS.stackedClaims ∧
    P17B.L₀ = Params17B.listOf (Params17BS.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) =
      Params17BS.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17B.levels.map (·.nOpen) = Params17BS.queries ∧ P17B.levels.map (·.lv) = Params17B.logCaps ∧
    P17B.levels.map (·.gFold) = [0, 0, 0] ∧ P17B.levels.map (·.gOod) = [0, 0, 0] ∧
    P17B.levels.map (·.gQuery) = [0, 0, 0] ∧ P17B.gRing = 0 ∧ Params17BS.oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    P17B.gr.tail = (Params17B.groups.getD 12 (0, 0)).2 := by
  decide +kernel

/-- **Section bytes and queries of shape B**. -/
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B) = 112 + 4848 + 144 ∧ V.bytesOf (levsB P17B) subTB.typed = 2144 ∧
      V.bytesOf (levsB P17B) subTB.bus = 0 ∧ V.queriesOf (levsB P17B) subTB.typed = 64 ∧
      V.queriesOf (levsB P17B) subTB.bus = 0 ∧ V.noncesOf subTB.typed = 64 ∧ V.noncesOf subTB.bus = 0 ∧
      V.bytesOf (levsB P17B) (openPartB P17B) = 25320 + 17344 + 18344 ∧
      V.queriesOf (levsB P17B) (openPartB P17B) = 619 + 454 + 348 := by
  decide +kernel

/-- The read widths of shape B: 942 reads, 739 of 16 bytes and 203 of 8 (the nonces). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 942 ∧ (V.widths (sched6B P17B)).count 16 = 739 ∧
      (V.widths (sched6B P17B)).count 8 = 203 := by
  decide +kernel

/-- Shape B's levels. -/
theorem levsB_P17B : levsB P17B =
    [⟨26, 0, 64, 43, 21⟩, ⟨25, 0, 32, 32, 16⟩, ⟨23, 0, 32, 32, 14⟩] := by decide +kernel

end Lvm6
