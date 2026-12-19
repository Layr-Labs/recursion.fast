-- Shape B (`P17B`, EV544-C5): `M = 22`, 60 occupied `2^16`-word lanes, no tree batch,
-- `κ_s = 13` unpacked `D = 3, S = 8` sponge (`b1-mid`), typed over `Q2` without Hotwire or mini-bus,
-- the logarithmic Frobenius switch `rf6` on the bus (`G(1)`, six `E(1) G(1)`), §6.5 the batch draw alone
-- (`ringPartB`), 3-level WHIR `fold = [6, 4, 4]`, `ht = [23, 22, 21]`, `q = [30, 22, 17]`,
-- `tail = 0`, `finalLen = 260`, `J₀ = 6`, `L₀ = 944`, `qS = 1892`, `piLen = 80504` (A-layer sponge, typed riders).
import Lvm6FormatP17
import Lvm6Params17BS

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (`M = 22`, `κ_s = 13`, direct `S_flat` region sum, direct `Φ_Q` check,
no Hotwire, no mini-bus). Sponge caller (`h = 13`: `13 × G(1)`, `G(4) D(8)`) and link (`18 × G(1)`: `b1-link`,
no shift rounds). Typed phase over `Q2`: `E(1)` (`v_W`, the `W = h42` planes' contribution to the wiring equation);
its zerocheck and wiring ride the sponge's rounds (`spongeLayerR`, `spongeCoreB`). `bus` (`rf6`, the logarithmic Frobenius
switch): `G(1)` (`μ` merges the sponge's input bit claim and the planes' bit claim into one bundle of 64 conjugate
stack functionals), then six halvings `E(1)` (`R_i`), `G(1)` (`λ_i`). -/
def subTB : SubT where
  spCaller := rep 13 [.G 1] ++ [.G 4, .D 8]
  spLink := rep 18 [.G 1]
  typed := [.E 1]
  bus := [.G 1] ++ rep 6 [.E 1, .G 1]

/-- **The pure-node final shape `P17B`** (`M = 22`, `κ_s = 13`, 43 lanes, 3-level WHIR `[6, 4, 4]`,
`R = [7, 10, 13]`, `ht = [23, 22, 21]`, `queries = [30, 22, 17]`, `tail = 0`, `finalLen = 260`,
`J₀ = 6`, `L₀ = 944`, `qS = 1892`, `piLen = 80504`, `no-fold`). Threshold groups have schedule grind `0`
(the threshold check `lane < T` is in the verifier program `grp6T`). -/
def P17B : Shape :=
  { P17 with
    κs := 13
    M := 22
    lanes := 43
    levels := [⟨23, 0, 344, 30, 6, 0, 0, 0⟩, ⟨22, 0, 256, 22, 4, 0, 0, 0⟩,
      ⟨21, 0, 256, 17, 4, 0, 0, 0⟩]
    tail := 0
    finalLen := 260
    subT := subTB
    gRing := 0
    J₀ := 6
    qS := 1892
    L₀ := 944
    piLen := 80504 }

/-- One A-layer of the unpacked multi-segment Keccak sponge (`D = 3, S = 8`): `κ + 3` instance rounds
`R(2,2)`, 9 position rounds `R(2,2)` (`(g₀, g₂)` of `Σ_h Ã_h B̃_h`, degree 2), then the pivot `E(2) G(2)`
(`m₀ = Ã₀(p)`, `m₁ = Ã₁(p)`, the draw `β`); layers 0 and 2. -/
def spongeLayerA (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 2, .G 2]

/-- **The A-layer that hosts the typed riders' start** (layer 1): `5 × G(1)` (the zerocheck's last coordinates
`τ′`), `G(1)` (the join `μ`), `κ + 3` instance rounds `R(2,2)` (host + `μ`·zerocheck), 5 position rounds `R(3,2)`
(degree 3: the zerocheck's end), `E(3)` (the three column values), `G(2)` (`γ`), `G(1)` (the join `ρ`), 4 position
rounds `R(2,2)` (host + `ρ`·wiring), the pivot `E(2) G(2)`. -/
def spongeLayerR (κ : ℕ) : List Item :=
  rep 5 [.G 1] ++ [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 5 (rnd 3 2) ++ [.E 3, .G 2, .G 1] ++
    rep 4 (rnd 2 2) ++ [.E 2, .G 2]

/-- Unpacked multi-segment Keccak core of shape B (`D = 3, S = 8`, `b1-mid`: no middle slot rounds,
three A-layers, the middle one hosting the typed riders' start, 8 input slot rounds, `E(1)`: the wiring's end
value `w_fin`; `rf6`: no slices, the rounds' end value less `ρ·w_fin` is the sponge's bit claim of the Frobenius
bundle). -/
def spongeCoreB (sh : Shape) : List Item :=
  [.E 1] ++ spongeLayerA sh.κs ++ spongeLayerR sh.κs ++ spongeLayerA sh.κs ++
    rep 8 (rnd 2 2) ++ [.E 1]

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 3, S = 8`), and link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink

/-- **§6.1 at shape B with two OOD points**: cap, bind, `2M` draws (`z₀, z₀' ∈ E^M`), both values `y₀, y₀'`. -/
def commitPartB (sh : Shape) : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]

/-- **§6.5 at shape B** (`rf6`: no ring-switch map): the batch group `G(gRing)` alone, its one draw is `λ₀`. No bind:
the buffer is empty after the bus's last ground group. -/
def ringPartB (sh : Shape) : List Item := [.G sh.gRing]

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
typed phases over `Q2`, the Frobenius switch on the `bus`, §6.5 (`ringPartB`, the batch draw), §6.6. No §6.2. -/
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

/-- `shapeOK` with level 0's fold 6 (shape B folds `M = 22` as `6 + 4 + 4 + 8`). -/
def shapeOKB (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 2 ^ (sh.lvl 0).fold) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 6) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + Params17B.residualLog = sh.M) &&
    decide (sh.finalLen = 2 ^ Params17B.residualLog + (sh.lvl (sh.levels.length - 1)).fold) &&
    (levsB sh).all (fun l => V.capOfL (levsB sh) l.ht l.wd == l.lv && V.occL (levsB sh) l.ht l.wd == l.oc)

/-! ## The counts of `P17B` (kernel-checked against `Lvm6.Params17B` / `Lvm6.Params17BS`) -/

/-- **`qS` is the schedule's query count** (1,892). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (80,504 = 824 + 79,680). -/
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

/-- **`P17B` is the slack ledger's row** (`Lvm6.Params17BS`). -/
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
    V.bytesOf (levsB P17B) (spongePartB P17B) = 112 + 3664 + 144 ∧ V.bytesOf (levsB P17B) subTB.typed = 16 ∧
      V.bytesOf (levsB P17B) subTB.bus = 152 ∧ V.queriesOf (levsB P17B) subTB.typed = 0 ∧
      V.queriesOf (levsB P17B) subTB.bus = 7 ∧ V.noncesOf subTB.typed = 0 ∧ V.noncesOf subTB.bus = 7 ∧
      V.bytesOf (levsB P17B) (openPartB P17B) = 33024 + 21568 + 20232 ∧
      V.queriesOf (levsB P17B) (openPartB P17B) = 772 + 545 + 386 := by
  decide +kernel

/-- The read widths of shape B: 720 reads, 566 of 16 bytes and 154 of 8 (the nonces). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 720 ∧ (V.widths (sched6B P17B)).count 16 = 566 ∧
      (V.widths (sched6B P17B)).count 8 = 154 := by
  decide +kernel

/-- Control of the riders' schedule. Positive: the hosting layer is 8 reads of 16 bytes and 8 nonces more than a plain
A-layer (the reads: one more coefficient in each of the 5 cubic position rounds, and `E(3)`; the nonces: `τ′ ×5`,
`μ`, `γ`, `ρ`), and the sponge core has 94 nonces.
Negative: the schedule before the riders (the typed phase's own 21 + 21 rounds: 1,904 bytes, 64 nonces) is not this
one's typed section. -/
theorem sched_ride_ctl :
    V.bytesOf (levsB P17B) (spongeLayerR 13) = V.bytesOf (levsB P17B) (spongeLayerA 13) + 8 * 16 + 8 * 8 ∧
      V.noncesOf (spongeCoreB P17B) = 94 ∧
      V.bytesOf (levsB P17B) (rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 2] ++ rep 21 (rnd 2 2) ++ [.E 1]) =
        1904 ∧
      subTB.typed ≠ rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 2] ++ rep 21 (rnd 2 2) ++ [.E 1] := by
  decide +kernel

/-- Shape B's levels. -/
theorem levsB_P17B : levsB P17B =
    [⟨23, 0, 64, 43, 30⟩, ⟨22, 0, 32, 32, 22⟩, ⟨21, 0, 32, 32, 17⟩] := by decide +kernel

end Lvm6
