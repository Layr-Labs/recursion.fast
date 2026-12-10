-- New for H6 (shape B, the pure-node final proof): the shape `P17B` and its schedule `sched6B`, the kernel checks
-- `Lvm6FormatP17H` has for `P17H`, in the same form. The item list is SPEC-B's (`h6-work/SPEC-B.md`, owned by the
-- prover helper); transcribed from SPEC-B v1 (2026-11-26). The sponge core at depth 6 (4 segments, 7 sp-slot bits,
-- 23 lanes) is SPEC-B′'s (`b-spec-T0.md`, 2026-12-10); C11 runs it unpacked (`keccakCoreU`; the prover's `fs6`
-- KAT `kat::shape_b_spec` prints its literals).
import Lvm6FormatP17H
import Lvm6Params17B
import Lvm6SpShapeB

/-!
# The shape `P17B` (stack `2^23`, 23 lanes, no tree batch, κ_s = 14, typed over Q2)

`P17B`: `M = 23`, 23 lanes (184-B level-0 leaf, SPEC-B′ §4), level 0
`⟨ht 23, cap 0, 184 B, 43 openings, fold 5⟩`, levels 1–3 `P17H`'s; the final polynomial `2^6 + 4 = 68`
scalars and 6 tail rounds; batch grind 18, `L₀ = 141`;
`κ_s = 14`; `phiVars = 43` (the header's accumulator is a `Φ_Q` claim; the typed phases run over `Q2`, 45
variables, `Lvm6Q2Factor`).

The schedule `sched6B` differs from `sched6` structurally: no §6.2 (the final proof has no data tree), the
body starts with child B's accumulator point `p_B ∈ E^43`, and §6.3's core is the 4-segment unpacked
`keccakCoreU sh gB sbB κs` (`Lvm6SpShapeB`; 6 layers, 7 sp-slot bits) in place of `Shape.keccakCore`.
`shapeOK` (`Lvm6Format`) pins level 0's fold at 6; `shapeOKB` is it with level 0's fold 5 (the soundness
rows are `Params17B.whir_ok`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (SPEC-B v1 §2 rows 3, 5, 6, 7). Sponge caller and link at `h = 14` (`14 × G(1)`,
`E(25)`; `19 × G(1)`, `14 × R(2,2)`, `E(4)`). The typed phases over `Q2`: `21 × G(1)` (τ), 21 eq rounds, `E(3)`,
`G(2)` (γ), 22 wiring rounds, `E(4)`, `E(4)`, 18 relayout rounds, `E(2)` (`S_A(r)`, `S_B(r)`: the relayout is batched
by the copy bit `t_y`, no draw), `κ` (`2 × G(1)`), fold 1 (`E(44)` h₁, `G(6)` t₁), fold 2 (`E(44)` h₂, `G(6)` t₂). The
mini-bus at depth 13: `G(17), D(4)`, `E(2)`, the binary root layer (`G(2)`, `E(6)`, `G(2)`), then six two-level
steps with `2j + 1` rounds (`j = 0 … 5`). -/
def subTB : SubT where
  spCaller := rep 14 [.G 1] ++ [.E 25]
  spLink := rep 19 [.G 1] ++ rep 14 (rnd 2 2) ++ [.E 4]
  typed := rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ rnd 3 2 ++ rep 22 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 18 (rnd 2 2) ++ [.E 2] ++ rep 2 [.G 1] ++ rnd 44 6 ++ rnd 44 6
  bus := [.G 17, .D 4, .E 2] ++ [.G 2, .E 6, .G 2] ++ (List.range 6).flatMap fun j =>
    [.G 2] ++ rep (2 * j + 1) (rnd 4 3) ++ [.E 4, .E 4, .E 4, .G (if j = 5 then 3 else 2), .D 1]

/-- **The pure-node final shape** `P17B`. `logN`, `κ` are `P17`'s (unused: no tree batch); `layers` is `P17H`'s
(shape B's sponge reads `gB.d` instead, `sched6B`). -/
def P17B : Shape :=
  { P17H with
    κs := 14
    M := 23
    lanes := 23
    levels := [⟨23, 0, 184, 43, 5, 10, 18, 22⟩, ⟨22, 1, 256, 27, 4, 10, 19, 22⟩,
      ⟨21, 0, 256, 20, 4, 10, 19, 21⟩, ⟨20, 0, 256, 16, 4, 10, 19, 22⟩]
    subT := subTB
    qS := 2956
    L₀ := 141
    piLen := 121120 }

/-- **§6.3 of shape B**: the caller, the 4-segment unpacked reduction core at `κ_s` (`keccakCoreU`), the link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ keccakCoreU sh gB sbB sh.κs ++ sh.subT.spLink

/-- **The schedule of shape B**: child B's accumulator point (`E(43)`), §6.1, §6.3 (κ_s = 14, `spongePartB`), the
typed phases over `Q2`, the mini-bus, §6.5, §6.6. No §6.2. -/
def sched6B (sh : Shape) : List Item :=
  [.E sh.phiVars] ++ sh.commitPart ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    sh.openPart

/-- **Level `i` of shape B as V1's `Lev`**: level 0's committed row is **64 words** (`P17`'s level-0 row width, the
occupied 23 lanes at its end: `replicate 41 0 ++ row`, so `Lvm6.Whir.laneVal true row s = row.getD (63 − s)` reads
slot `s`), not `2^fold = 32`; later levels are `Shape.lev`'s. The leaf bytes (184) and every count are unchanged. -/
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

/-- `shapeOK` with level 0's fold 5 (shape B folds `M = 23` as `5 + 4·3 + 6`). -/
def shapeOKB (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 2 ^ (sh.lvl 0).fold) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 5) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + sh.tail = sh.M) &&
    decide (sh.finalLen = 2 ^ sh.tail + (sh.lvl (sh.levels.length - 1)).fold) &&
    V.levsOK (levsB sh)

/-! ## The counts of `P17B` (kernel-checked against `Lvm6.Params17B`) -/

/-- **`qS` is the schedule's query count** (2,956). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (121,120 = 824 + 120,296). -/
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

/-- **The caps and occupied words agree with `P17`'s at every colliding `(height, row width)`**. No level of
`levsB P17B` has the `(height, row width)` of a level of `P17.levs` (`P17`'s level 0 is `(20, 64)`), so the
check holds vacuously; it fails as soon as a level of `P17B` collides with a `P17` level of another cap or
occupied-word count. -/
theorem caps_agree_P17B :
    (levsB P17B).all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

/-- **`P17B` is the ledger's row** (`Lvm6.Params17B`). -/
theorem P17B_params :
    P17B.M = Params17B.stackLog ∧ P17B.lanes = Params17B.leaf0Lanes ∧ P17B.tail = Params17B.residualLog ∧
    P17B.gRing = Params17B.batchGrind ∧ P17B.J₀ = Params17B.stackedClaims ∧
    P17B.L₀ = Params17B.listOf (Params17B.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) =
      Params17B.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17B.levels.map (·.nOpen) = Params17B.queries ∧ P17B.levels.map (·.lv) = Params17B.logCaps ∧
    P17B.levels.map (·.gFold) = Params17B.foldGrind ∧ P17B.levels.map (·.gOod) = Params17B.oodGrind ∧
    P17B.levels.map (·.gQuery) = Params17B.queryGrind ∧
    P17B.gr.tail = (Params17B.groups.getD 24 (0, 0)).2 := by
  decide +kernel

/-- **The sponge's start group is the ledger's row 1** (`k + 5` coordinates at grind `gStartK`), and level 0's
leaf holds `lanesB` lanes. -/
theorem spStart_params17B :
    Params17B.groups.getD 1 (0, 0) = (gB.k + 5, gStartK gB) ∧ P17B.lanes = lanesB ∧
      (P17B.lvl 0).leafB = 8 * lanesB := by
  decide

/-- **The WHIR rounds check at `P17B`** (fold grind 10). -/
theorem roundsCheck_P17B : Whir.roundsCheckOf Params17B.levels = true := by decide +kernel

/-- **Shape B's sponge core, item for item** (the unpacked core the `fs6` KAT `kat::shape_b_spec` prints):
`G(3) D(6) E(1)`, 6 × [16×`R(2,2)` 11×`R(3,2)` `E(3) G(2)`], 7×`R(2,2)` `E(1)`, 7×`R(2,2)` `E(64)`. -/
theorem coreB_P17B :
    keccakCoreU P17B gB sbB P17B.κs =
      ([.G 3, .D 6, .E 1] : List Item) ++
        rep 6 (rep 16 (rnd 2 2) ++ rep 11 (rnd 3 2) ++ ([.E 3, .G 2] : List Item)) ++
        rep 7 (rnd 2 2) ++ ([.E 1] : List Item) ++ rep 7 (rnd 2 2) ++ ([.E 64] : List Item) := by
  decide +kernel

/-- **Section bytes and queries** (rows pB–6.5; the opening is rows 6.6L0–L3): the unpacked sponge core is
9,496 bytes and 189 queries (183 nonces). -/
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B) = 512 + 9496 + 776 ∧
      V.bytesOf (levsB P17B) (keccakCoreU P17B gB sbB 14) = 9496 ∧
      V.queriesOf (levsB P17B) (keccakCoreU P17B gB sbB 14) = 189 ∧ V.noncesOf (keccakCoreU P17B gB sbB 14) = 183 ∧
      V.bytesOf (levsB P17B) subTB.typed = 4264 ∧
      V.bytesOf (levsB P17B) subTB.bus = 3992 ∧ V.queriesOf (levsB P17B) subTB.typed = 87 ∧
      V.queriesOf (levsB P17B) subTB.bus = 61 ∧ V.bytesOf (levsB P17B) P17B.openPart = 40096 + 25472 + 18976 + 15960 ∧
      V.queriesOf (levsB P17B) P17B.openPart = 1071 + 624 + 464 + 353 := by
  decide +kernel

/-- The read widths of shape B: 1,614 reads, 1,214 of 16 bytes and 400 of 8 (the nonces). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 1614 ∧ (V.widths (sched6B P17B)).count 16 = 1214 ∧
      (V.widths (sched6B P17B)).count 8 = 400 := by
  decide +kernel

/-- The raw byte offset of the first occurrence of `it` in a shape-B proof: the header, then the schedule's bytes
before it. -/
def rawOffB (sh : Shape) (it : Item) : ℕ := hdrLen sh + V.bytesOf (levsB sh) ((sched6B sh).takeWhile (· != it))

/-- **The opening frames** `(raw start, bytes)`, from the schedule: levels 0–3's openings; with
`|π| = 121,120` the five other regions (the compact front) are `121,120 − 97,512 = 23,608` bytes. -/
theorem frames_P17B :
    [0, 1, 2, 3].map (fun i => (rawOffB P17B (.open i), V.bytesOf (levsB P17B) [.open i])) =
      [(21152, 39560), (61128, 25056), (86600, 18560), (106544, 14336)] ∧
      P17B.piLen - (39560 + 25056 + 18560 + 14336) = 23608 := by
  decide +kernel

/-- Shape B's levels. -/
theorem levsB_P17B : levsB P17B =
    [⟨23, 0, 64, 23, 43⟩, ⟨22, 1, 32, 32, 27⟩, ⟨21, 0, 32, 32, 20⟩, ⟨20, 0, 32, 32, 16⟩] := by decide +kernel

end Lvm6
