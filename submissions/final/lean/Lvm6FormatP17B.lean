-- New for H6 (shape B, the pure-node final proof): the shape `P17B` and its schedule `sched6B`, the kernel checks
-- `Lvm6FormatP17H` has for `P17H`, in the same form. The item list is SPEC-B's (`h6-work/SPEC-B.md`, owned by the
-- prover helper); transcribed from SPEC-B v1 (2026-11-26). C12 (H+) replaces the mini-bus by a one-hot lookup: its
-- link group, read sum, batching coefficient and seed value in the typed phases, its row side in the mini-bus's place
-- (the prover's `fs6::schedule::typed_phases_b`/`hot_rows_b` with `B_HOTWIRE`, refv `verify_typed_b`/
-- `hot::verify_rows`).
import Lvm6FormatP17H
import Lvm6Params17BS

/-!
# The shape `P17B` (stack `2^23`, 46 lanes, no tree batch, κ_s = 14, typed over Q2)

`P17B`: `M = 23`, 46 committed `2^17`-word lanes (368-B level-0 leaf, l54),
a 3-level WHIR ladder (`levels` below: folds `[6, 4, 5]`, heights `[23, 22, 21]`, queries `[35, 24, 17]`, fold grinds
`[12, 12, 12]`), `tail = 8`, `finalLen = 261`; fractional batch threshold, `L₀ = 857`;
`κ_s = 14`; `phiVars = 43` (the header's accumulator is a `Φ_Q` claim; the typed phases run over `Q2`, 45
variables, `Lvm6Q2Factor`).

The schedule `sched6B` differs from `sched6` structurally: no §6.2 (the final proof has no data tree), and the
body starts with child B's accumulator point `p_B ∈ E^43`. `shapeOK` (`Lvm6Format`) pins level 0's fold at 6;
`shapeOKB` checks the final shape with fold 6 (the soundness rows are `Params17BS.whir_okS`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (Idea 024: direct `S_flat` region claim, direct `Φ_Q` check; C12's one-hot
lookup in place of the mini-bus). Sponge caller and link at `h = 14` (`14 × G(1)`, `G(4) D(7)`, `E(1)`; `19 × G(1)`: `b1-link`, no shift
rounds, the zero test is a stack claim). The typed phases over `Q2`: `21 × G(1)` (τ), 21 eq rounds, `E(2)`; the lookup's link group
`G(4), D(13)` (`τ_hot ∈ E^12`, `γ_h`, `γ₂`) and its read sum `E(1)` (`S_com`); `G(2), D(1)` (γ and the batching
coefficient ρ); 22 wiring rounds (the lookup's index side batched into their first 12 variables), `E(4)` (matrices),
`E(1)` (region sum), `E(1)` (the seeds' value `M(r_j)`); `κ` (`2 × G(1)`; `no-fold`: no line fold, `acc_A` and the own
claim are checked directly and `y_B = Φ_Q(p_B)` is computed). The lookup's row side (`bus`): `G(1), D(3)` (`α₀ … α₃`), 12 eq-factored rounds `R(4,3)`,
`E(28)` (the pointer column's chunk bit-slices). -/
def subTB : SubT where
  spCaller := rep 14 [.G 1] ++ [.G 4, .D 7, .E 1]
  spLink := rep 19 [.G 1]
  typed := rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 4, .D 13, .E 1, .G 2, .D 1] ++
    rep 22 (rnd 2 2) ++ [.E 4, .E 1, .E 1] ++ rep 2 [.G 1]
  bus := [.G 1, .D 3] ++ rep 12 (rnd 4 3) ++ [.E 28]

/-- **The pure-node final shape** `P17B` (`D = 3, S = 8` sponge GKR, tight spare-slot packing `lanes = 46`,
3-level rate-jump WHIR `[6, 4, 5]`, `R = [7, 9, 13]` (C32: level 0 at rate `1/128`), `ht = [24, 22, 21]`, `tail = 8`,
`finalLen = 261`; queries `[30, 24, 17]`; `J₀ = 10`, `L₀ = 1004`; no-fold, 5 derived scalars and a derived input slice). L37s (the slack
package): every WHIR fold, query and batch group is a **threshold** group (`lane < T`, `Params17BS.foldT`,
`queryT`, `batchT`), tested by the program (`grp6T`), and every OOD group is a two-point group of grind 0. The
schedule's grinds are the driver's bit test (`pw g`), so they are `0` at all of these groups (a threshold above
`2^(64−g)` must not be cut by the driver). `logN`, `κ` are `P17`'s (unused: no tree batch). -/
def P17B : Shape :=
  { P17H with
    κs := 14
    M := 23
    lanes := 46
    levels := [⟨24, 0, 368, 30, 6, 0, 0, 0⟩, ⟨24, 0, 256, 19, 4, 0, 0, 0⟩,
      ⟨24, 0, 512, 13, 5, 0, 0, 0⟩]
    tail := 8
    finalLen := 261
    subT := subTB
    gRing := 0
    J₀ := 10
    qS := 1983
    L₀ := 1004
    piLen := 86696 }

/-- One unpacked multi-segment Keccak layer of shape B (`D = 3, S = 8`, `packBits = 0`, `κ + 3` rounds). -/
def spongeLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 11 (rnd 3 2) ++ [.E 2, .G 2]

/-- Unpacked multi-segment Keccak core of shape B (`D = 3, S = 8`, `b1-mid`: no middle slot rounds, 8 input slot
rounds, 63 transmitted slices). -/
def spongeCoreB (sh : Shape) : List Item :=
  [.E 1] ++ rep 3 (spongeLayerB sh.κs) ++
    rep 8 (rnd 2 2) ++ [.E 63]

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 3, S = 8`), and link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink

/-- **§6.1 at shape B with two OOD points** (the prover's `commitment_b` under B_OOD2, independent points): the
stack's cap, a bind, one group of `2M` draws (`z₀ ∈ E^M`, then `z₀' ∈ E^M`), both values `y₀, y₀'`. -/
def commitPartB (sh : Shape) : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]

/-- Shape B's opening level `i` (§6.6): like `Shape.levelPart`, with two OOD points at the next level
(`G(g), D(2ν − 1), E(2)`, the prover's `opening_level_b` under B_OOD2) and a bind `.B` right after `.E sh.finalLen`
on the final level so the final query-position grind hashes a 40-byte single-permutation state. -/
def levelPartB (sh : Shape) (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * sh.nu (i + 1) - 1), .E 2,
        .pos i (sh.lvl i).gQuery, .D 1, .open i]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)

/-- Shape B's opening section (§6.6), all levels. -/
def openPartB (sh : Shape) : List Item := (List.range sh.levels.length).flatMap (levelPartB sh)

/-- **The schedule of shape B**: child B's accumulator point (`E(43)`), §6.1, §6.3 (κ_s = 14, `D = 3, S = 8`),
the typed phases over `Q2`, the lookup's row side (in the mini-bus's place), §6.5, §6.6. No §6.2. -/
def sched6B (sh : Shape) : List Item :=
  [.E sh.phiVars] ++ commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    openPartB sh

/-- **Level `i` of shape B as V1's `Lev`**: level 0's committed row is **64 words** (`P17`'s level-0 row width, the
occupied 26 lanes at its end: `replicate 38 0 ++ row`, so `Lvm6.Whir.laneVal true row s = row.getD (63 − s)` reads
slot `s`), not `2^fold = 32`; later levels are `Shape.lev`'s. -/
def levB (sh : Shape) (i : ℕ) : V.Lev :=
  if i = 0 then ⟨(sh.lvl 0).ht, (sh.lvl 0).lv, sh.lanes, sh.lanes, (sh.lvl 0).nOpen⟩ else sh.lev i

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

/-- `shapeOK` with level 0's fold 6 (shape B folds `M = 23` as `6 + 4 + 5 + 8`). -/
def shapeOKB (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 2 ^ (sh.lvl 0).fold) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 6) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + sh.tail = sh.M) &&
    decide (sh.finalLen = 2 ^ sh.tail + (sh.lvl (sh.levels.length - 1)).fold) &&
    V.levsOK (levsB sh)

/-! ## The counts of `P17B` (kernel-checked against `Lvm6.Params17B`) -/

/-- **`qS` is the schedule's query count** (2,110). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (93,768 = 824 + 92,944). -/
theorem piLen_P17B : piLenOfB P17B = P17B.piLen := by decide +kernel

/-- **The length rule holds** for shape B's schedule. -/
theorem fsLenOK_P17B : fsLenOKB P17B = true := by decide +kernel

theorem shapeOKB_P17B : shapeOKB P17B = true := by decide +kernel

/-- The seed and header of `P17B` are `P17`'s (the header keeps `phiVars = 43`). -/
theorem seedLen_P17B : seedLen P17B = 856 ∧ hdrLen P17B = 824 := by decide

/-- **`Params17B.qS` is the schedule's count.** -/
theorem qS_eq_params17B : qSOfB P17B = Params17B.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2`. -/
theorem qV_ok_P17B : Params17B.qV ≤ 2 ^ 16 ∧ qSOfB P17B * 3 / 2 ≤ Params17B.qV := by decide +kernel

/-- **The caps and occupied words agree with `P17`'s at every colliding `(height, row width)`** (level 3
`(19, 32)` is `P17`'s level 1; level 0 `(24, 64)` collides with none). -/
theorem caps_agree_P17B :
    (levsB P17B).all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

/-- **`P17B` is the slack ledger's row** (`Lvm6.Params17BS`): heights and folds, queries, caps, `J₀`, `L₀`, the
tail's grind; the schedule's grinds of the threshold groups (fold, query, batch) and of the grind-0 OOD groups are
`0` (the threshold test is the program's, `grp6T`). -/
theorem P17B_params :
    P17B.M = Params17B.stackLog ∧ P17B.lanes = Params17B.leaf0Lanes ∧ P17B.tail = Params17B.residualLog ∧
    P17B.J₀ = Params17BS.stackedClaims ∧
    P17B.L₀ = Params17B.listOf (Params17BS.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) =
      Params17BS.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17B.levels.map (·.nOpen) = Params17BS.queries ∧ P17B.levels.map (·.lv) = Params17B.logCaps ∧
    P17B.levels.map (·.gFold) = [0, 0, 0] ∧ P17B.levels.map (·.gOod) = [0, 0, 0] ∧
    P17B.levels.map (·.gQuery) = [0, 0, 0] ∧ P17B.gRing = 0 ∧ Params17BS.oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    P17B.gr.tail = (Params17B.groups.getD 19 (0, 0)).2 := by
  decide +kernel

/-- **Section bytes and queries of shape B** (rows 1–8; the opening is rows 9–11): the typed phases (`6.4ty`) are
2,064 bytes and 82 queries (68 nonces); the lookup's row side (`6.4mb`) 1,320 bytes and 16 queries (13 nonces). -/
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B) = 136 + 5352 + 152 ∧ V.bytesOf (levsB P17B) subTB.typed = 2064 ∧
      V.bytesOf (levsB P17B) subTB.bus = 1320 ∧ V.queriesOf (levsB P17B) subTB.typed = 82 ∧
      V.queriesOf (levsB P17B) subTB.bus = 16 ∧ V.noncesOf subTB.typed = 68 ∧ V.noncesOf subTB.bus = 13 ∧
      V.bytesOf (levsB P17B) (openPartB P17B) = 34688 + 19888 + 21504 ∧
      V.queriesOf (levsB P17B) (openPartB P17B) = 804 + 515 + 347 := by
  decide +kernel

/-- The read widths of shape B: 1,095 reads, 855 of 16 bytes and 240 of 8 (the nonces). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 1095 ∧ (V.widths (sched6B P17B)).count 16 = 855 ∧
      (V.widths (sched6B P17B)).count 8 = 240 := by
  decide +kernel

/-- Shape B's levels. -/
theorem levsB_P17B : levsB P17B =
    [⟨24, 0, 46, 46, 30⟩, ⟨24, 0, 32, 32, 19⟩, ⟨24, 0, 64, 64, 13⟩] := by decide +kernel

end Lvm6
