-- Shape B (`P17B`, EV544-C5): `M = 22`, 60 occupied `2^16`-word lanes, no tree batch,
-- `κ_s = 13` unpacked `D = 3, S = 8` sponge (`b1-mid`), typed over `Q2` without Hotwire or mini-bus,
-- `rf7`: the typed zerocheck and wiring sumchecks ride the sponge core's rounds (layer 1, layer 2, the slot rounds),
-- `rf8`: the two accumulator points are committed stream words; one sumcheck of 43 rounds for both `Φ_Q` evaluations
-- rides layer 0 and layer 1, a product tree over 128 leaves rides layer 1, layer 2 and two slot rounds,
-- the logarithmic Frobenius switch `rf6` on the bus (`G(1)`, six `E(1) G(1)`), §6.5 the batch draw alone
-- (`ringPartB`), 3-level WHIR `fold = [6, 4, 4]`, `ht = [23, 22, 22]`, `q = [30, 21, 16]`,
-- `tail = 0`, `finalLen = 260`, `J₀ = 7`, `L₀ = 944`; H-PQ2 (FORMAT-HPQ2 §1): level 1's tail is the short sample
-- `G(0) D(231) E(116) B` and level 2 is the projected-quotient test, `q = [30, 21, 9]`, `qS = 2080`, `piLen = 72360`.
import Lvm6FormatP17
import Lvm6Params17BS

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (`M = 22`, `κ_s = 13`, direct `S_flat` region sum, direct `Φ_Q` check,
no Hotwire, no mini-bus). Sponge caller (`h = 13`: `13 × G(1)`, `G(4) D(8)`) and link (`18 × G(1)`: `b1-link`,
no shift rounds). Typed part (`rf7`): `E(1)` alone (`v_W`, the `W = h42` planes' contribution to the wiring
equation): the zerocheck's and the wiring's 42 rounds over `Q2` ride the sponge core's rounds (`spongeLayerR1`,
`spongeLayerR2`, `spongeSlotR`), where their draws (`τ'`, `γ`, the joining scalars) and values (`E(3)`, `w_fin`) are.
`bus` (`rf6`, the logarithmic Frobenius switch): `G(1)` (`μ` merges the sponge's input bit claim and the planes' bit
claim into one bundle of 64 conjugate stack functionals), then six halvings `E(1)` (`R_i`), `G(1)` (`λ_i`). -/
def subTB : SubT where
  spCaller := rep 13 [.G 1] ++ [.G 4, .D 7]
  spLink := rep 18 [.G 1]
  typed := [.E 1]
  bus := [.G 1] ++ rep 6 [.E 1, .G 1]

/-- **The pure-node final shape `P17B`** (`M = 22`, `κ_s = 13`, 43 lanes, 3-level WHIR `[6, 4, 4]`,
`R = [7, 10, 14]`, `ht = [23, 22, 22]`, `queries = [30, 21, 9]`, `tail = 0`, `finalLen = 260` (unused by H-PQ2's
schedule), `J₀ = 7`, `L₀ = 944`, `qS = 2080`, `piLen = 72360`, `no-fold`; FORMAT-HPQ2 §4.1: tree 2's leaf is
`256 B`, all sent, and it is opened at `t = 9` positions from 2 position draws). Threshold groups have schedule grind `0`
(the threshold check `lane < T` is in the verifier program `grp6T`). -/
def P17B : Shape :=
  { P17 with
    κs := 13
    M := 22
    lanes := 43
    levels := [⟨23, 0, 344, 30, 6, 0, 0, 0⟩, ⟨22, 0, 256, 21, 4, 0, 0, 0⟩,
      ⟨22, 0, 256, 9, 4, 0, 0, 0⟩]
    tail := 0
    finalLen := 260
    subT := subTB
    gRing := 0
    J₀ := 7
    qS := 2080
    L₀ := 944
    piLen := 72360 }

/-- Layer 0 of the unpacked multi-segment Keccak sponge (`D = 3, S = 8`) with the accumulator sumcheck's first 25
rounds riding (`rf8`): `G(1)` (`λ`, the two accumulator claims join), `G(1)` (`ρ_Φ`, they join the host); `κ + 3`
equality-mode rounds at the caller's point and 9 equality-mode `(z, y)` rounds (on an equality-mode round of host
weight `τ` the rider's equality factor is rescaled, so its quadratic adds to the host's two-value message); the
5-column tail with all five values sent, `E(5) G(3)`. -/
def spongeLayerB0 (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 4, .G 3]

/-- Layer 1 of the unpacked multi-segment Keccak sponge with the typed zerocheck (21 rounds) and the first four
wiring rounds riding (`rf7`): `5 × G(1)` (`τ'`), `G(1)` (`μ`, the zerocheck joins); `κ + 3` equality-mode rounds at
layer 0's point (the zerocheck's first `κ + 3` coordinates of `τ` are that point); 5 plain cubic `(z, y)` rounds;
`E(3)` (the three column values `A, B, C` at `x*`), `G(2)` (`γ`), `G(1)` (`ρ_w`, the wiring joins); 4 plain cubic
`(z, y)` rounds; the 5-column tail with all five values sent, `E(5) G(3)`. -/
def legacyLayer1 (κ : ℕ) : List Item :=
  rep 5 [.G 1] ++ [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 5 (rnd 3 2) ++ [.E 3, .G 2, .G 1] ++
    rep 4 (rnd 3 2) ++ [.E 5, .G 3]

/-- Layer 2 with the wiring waiting (the `κ + 3` equality-mode rounds) and riding (9 plain cubic `(z, y)` rounds)
(`rf7`): `G(1)` (`ρ_2`), the rounds, `E(5) G(3)`. -/
def legacyLayer2 (κ : ℕ) : List Item :=
  [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 5, .G 3]

/-- The 8 input slot rounds with the last eight wiring rounds riding (`rf7`): `G(1)` (`ρ_3`), 8 plain quadratic
rounds, `E(1)` (`w_fin`, the wiring's end value). -/
def spongeSlotR : List Item :=
  [.G 1] ++ rep 8 (rnd 2 2) ++ [.E 1]

/-- Unpacked multi-segment Keccak core of shape B (`D = 3, S = 8`, `b1-mid`: no middle slot rounds,
8 input slot rounds; `rf6`: no slices, the rounds' end value less the wiring's scaled end value is the sponge's bit
claim of the Frobenius bundle; `rf7`: layers 1, 2 and the slot rounds carry the typed sumchecks). -/
def legacyCoreB (sh : Shape) : List Item :=
  [.E 1] ++ spongeLayerB0 sh.κs ++ legacyLayer1 sh.κs ++ legacyLayer2 sh.κs ++ spongeSlotR

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 3, S = 8`), and link. -/
def legacyPartB (sh : Shape) : List Item :=
  (rep sh.κs [.G 1] ++ [.G 4, .D 8]) ++ legacyCoreB sh ++ sh.subT.spLink


def spongeLayerR0 (κ : ℕ) : List Item :=
  [.G 1, .G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 7, .G 3]

/-- Layer 1 of the unpacked multi-segment Keccak sponge with the typed zerocheck (21 rounds), the first four wiring
rounds (`rf7`), the accumulator sumcheck's last 18 rounds and the product tree's first two layers (`rf8`) riding:
`5 × G(1)` (`τ'`), `G(1)` (`μ`, the zerocheck joins), `G(1)` (`ρ_1`, the carried accumulator sumcheck joins);
`κ + 3` equality-mode rounds at layer 0's point; 2 quadratic position rounds (homogeneous riders, `WeightedFamily`);
the accumulator's end: `E(8)` (eight node values of the product tree), `G(2) D(2)` (the node point `z ∈ E^3`), `G(1)`
(`σ_A`); 3 quadratic rounds;
`E(3)` (the three column values `A, B, C` at `x*`), `G(2)` (`γ`), `G(1)` (`ρ_w`, the wiring joins); the tree
boundary `E(2)` (`t_0, t_1`), `G(1)` (`ρ'_A`), `G(1)` (`σ_B`); 4 quadratic rounds; the split pivot `E(5) G(3)`;
the tree boundary on the carry, `E(2)`, `G(1)` (`ρ'_B`), `G(1)` (`σ_C`). -/
def spongeLayerR1 (κ : ℕ) : List Item :=
  rep 5 [.G 1] ++ [.G 1, .G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 2 (rnd 2 2) ++
    [.E 8, .G 2, .D 2, .G 1] ++ rep 3 (rnd 2 2) ++ [.E 3, .G 2, .G 1] ++ [.E 2, .G 1, .G 1] ++ rep 4 (rnd 2 2) ++
    [.E 5, .G 3] ++ [.E 2, .G 1, .G 1]

/-- Layer 2 with the wiring waiting (the `κ + 3` equality-mode rounds) and riding (9 quadratic position rounds)
(`rf7`) and the product tree's third layer and the first four rounds of its fourth (`rf8`): `G(1)` (`ρ_2`), the
equality-mode rounds, 5 quadratic rounds, the tree boundary `E(2)`, `G(1)` (`ρ'_C`), `G(1)` (`σ_D`), 4 quadratic
rounds, the split pivot over six table halves `E(7) G(3)`. -/
def spongeLayerR2 (κ : ℕ) : List Item :=
  [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 5 (rnd 2 2) ++ [.E 2, .G 1, .G 1] ++
    rep 4 (rnd 2 2) ++ [.E 7, .G 3]

/-- Fourth Keccak layer. The product and wiring checks leave after two and eight quadratic rounds. -/
def fourthLayerB (κ : ℕ) : List Item :=
  [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 2 (rnd 2 2) ++ [.E 2, .G 1] ++
    rep 6 (rnd 2 2) ++ [.E 1] ++ rnd 2 2 ++ [.E 4, .G 3]

/-- Unpacked multi-segment Keccak core of shape B (`D = 3, S = 8`, `b1-mid`: no middle slot rounds,
8 input slot rounds; `rf6`: no slices, the rounds' end value less the wiring's scaled end value is the sponge's bit
claim of the Frobenius bundle; `rf7`: layers 1, 2 and the slot rounds carry the typed sumchecks; `rf8`: every layer
and two slot rounds carry the accumulator sumcheck and its product tree). -/
def spongeCoreB (sh : Shape) : List Item :=
  spongeLayerR0 sh.κs ++ spongeLayerR1 sh.κs ++ spongeLayerR2 sh.κs ++ fourthLayerB sh.κs

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 3, S = 8`), and link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink

/-- **§6.1 at shape B with two OOD points**: cap, bind, `2M` draws (`z₀, z₀' ∈ E^M`), both values `y₀, y₀'`. -/
def commitPartB (sh : Shape) : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]

/-- **§6.5 at shape B** (`rf6`: no ring-switch map): the batch group `G(gRing)` alone, its one draw is `λ₀`. No bind:
the buffer is empty after the bus's last ground group. -/
def ringPartB (sh : Shape) : List Item := [.G sh.gRing]

/-- H-PQ2's sample count `ℓ = 116` (FORMAT-HPQ2 §2.1): level 1's tail draws `2ℓ = 232` values `ξ_t, α_t`
(`G(0) D(231)`) and reads the `ℓ` answers `v_t` (`E(116)`). -/
def pqSmp : ℕ := 116

/-- H-PQ2's inner sumcheck rounds (FORMAT-HPQ2 §2.3, `R_k`, `k = 1..12`). -/
def pqRounds : ℕ := 12

/-- H-PQ2's projection draws `kg + 1 = 132` (`γ_0..γ_115`, `γ_0,0..γ_0,15`: `G(4) D(131)`, FORMAT-HPQ2 §2.3 Γ). -/
def pqKg : ℕ := 131

/-- H-PQ2's response words `nr = 128` (`K(128)`, FORMAT-HPQ2 §2.3 G). -/
def pqNr : ℕ := 128

/-- **Shape B's opening level `i` (§6.6) with H-PQ2's last two levels** (FORMAT-HPQ2 §1, `pq2_opening_level_b`).
Threshold groups have schedule grind `0` (their thresholds are in the verifier program).
* A level with two more below (level 0): the leader's, with its two OOD points at the next level.
* The level before the last (level 1): fold rounds, the high part, the next cap, a bind, the short sample
  `G(0) D(2ℓ − 1)`, its answers `E(ℓ)` and a bind (the query group grinds on a 40-byte query), the positions, `λ`,
  the openings, `E(1)`.
* The last level (level 2): 12 sumcheck rounds `E(2) G`, `h` (`E(16)`), `ζ` (`G`), `v'` (`E(15)`), `γ`
  (`G D(131)`), the response (`K(128)`), a bind, the positions and the openings. -/
def levelPartB (sh : Shape) (i : ℕ) : List Item :=
  if i + 2 < sh.levels.length then
    rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * sh.nu (i + 1) - 1), .E 2,
        .pos i (sh.lvl i).gQuery, .D 1, .open i, .E 1]
  else if i + 1 < sh.levels.length then
    rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * pqSmp - 1), .E pqSmp, .B,
        .pos i (sh.lvl i).gQuery, .D 1, .open i, .E 1]
  else
    rep pqRounds [.E 2, .G 0] ++
      [.E 16, .G 0, .E 15, .G 0, .D pqKg, .K pqNr, .B, .pos i (sh.lvl i).gQuery, .open i]

/-- Shape B's opening section (§6.6), all levels. -/
def openPartB (sh : Shape) : List Item := (List.range sh.levels.length).flatMap (levelPartB sh)

/-- **The schedule of shape B**: child B's accumulator value `y_B` (`E(1)`; `rf8`: its point is committed), §6.1,
§6.3 (`κ_s = 13`, `D = 3, S = 8`, with the typed sumchecks over `Q2`, the accumulator sumcheck and its product tree
riding its rounds), the typed part's `v_W`, the Frobenius switch on the `bus`, §6.5 (`ringPartB`, the batch draw),
§6.6. No §6.2. -/
def sched6B (sh : Shape) : List Item :=
  [.E 1] ++ commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++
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

/-- **`qS` is the schedule's query count** (2,080). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (72,360 = 824 + 71,536). -/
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
    P17B.levels.map (·.nOpen) = Params17BS.mchgWT ∧ P17B.levels.map (·.lv) = Params17B.logCaps ∧
    P17B.levels.map (·.gFold) = [0, 0, 0] ∧ P17B.levels.map (·.gOod) = [0, 0, 0] ∧
    P17B.levels.map (·.gQuery) = [0, 0, 0] ∧ P17B.gRing = 0 ∧ Params17BS.oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    P17B.gr.tail = (Params17B.groups.getD 12 (0, 0)).2 := by
  decide +kernel

/-- **Section bytes and queries of shape B**. -/
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B) = 112 + 4896 + 144 ∧ V.bytesOf (levsB P17B) subTB.typed = 16 ∧
      V.bytesOf (levsB P17B) subTB.bus = 152 ∧ V.queriesOf (levsB P17B) subTB.typed = 0 ∧
      V.queriesOf (levsB P17B) (spongePartB P17B) = 21 + 128 + 18 ∧
      V.queriesOf (levsB P17B) subTB.bus = 7 ∧ V.noncesOf subTB.typed = 0 ∧ V.noncesOf subTB.bus = 7 ∧
      V.noncesOf (spongePartB P17B) = 14 + 126 + 18 ∧
      V.bytesOf (levsB P17B) (openPartB P17B) = 33024 + 22432 + 10664 ∧
      V.queriesOf (levsB P17B) (openPartB P17B) = 772 + 731 + 355 := by
  decide +kernel

/-- The read widths of shape B: 802 reads, 478 of 16 bytes and 324 of 8 (196 nonces and the 128 response
words). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 802 ∧ (V.widths (sched6B P17B)).count 16 = 478 ∧
      (V.widths (sched6B P17B)).count 8 = 324 := by
  decide +kernel

/-- Shape B's levels. -/
theorem levsB_P17B : levsB P17B =
    [⟨23, 0, 64, 43, 30⟩, ⟨22, 0, 32, 32, 21⟩, ⟨22, 0, 32, 32, 9⟩] := by decide +kernel

end Lvm6
