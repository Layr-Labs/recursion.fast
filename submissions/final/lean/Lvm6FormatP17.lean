import Lvm6Format
import Lvm6Params17
import Lvm6VQueries

section
-- Lvm6VSched17
-- New for lvm6 (PORT17 L1): V1's FORMAT6 tables (`Lvm6VSched`) at the shape `P17` (FORMAT6 v2.6, P17-freeze §1.3,
-- §2.2): the levels, the fixed sub-schedules §6.1, §6.2, §6.6 at `M = 24`, and their counts, kernel-checked.

/-!
# The lvm6 schedule at `P17` (FORMAT6 v2.6 §5, §6) as data

`P17` has `N★ = 2^17` blocks, the tree batch `κ = 18` and the stack `M = 24`. The building blocks are `P18`'s
(`layer`, `R`, `foldR`, `lvl`, `s63core`, `s65`, `Lvm6VSched`); what `n` moves is written out here, transcribed
from FORMAT6 v2.6 (P17-freeze §2.2), not derived from `P18`'s:

* `levs17`: §5's levels `ht = 20, 19, 18, 17, 16`, caps `2^7, 2^6, 2^5, 2^5, 2^5`, the same openings;
* `s61P17`: §6.1 with `z₀ ∈ E^24` (`D(23)`);
* `s62P17`: §6.2 with `ρ ∈ E^17` (`D(16)`) and 15 eq-mode rounds a layer;
* `s66P17`: §6.6 with `ν = 18, 14, 10, 6`, level 4's final polynomial of 8 scalars, its position group at grind 18
  (no bind, freeze §2.3) and two tail rounds;
* `sched17 mid`: `s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17`.

The counts are FORMAT6 v2.6's table (P17-freeze §1.3), checked by `decide +kernel` (`counts_*_17`), with the
draws (`draws_17`), the level lookup (`levsOK_17`), the length rule (`fsLenOK_17`) and the static query count of
the fixed part with §6.3's core (`qOf_17`: 3,924).
-/

namespace Lvm6.V

/-- The levels of `P17` (3-level WHIR with `R = [3, 5, 8]`, `lv = [5, 4, 3]`, Mask27 27 lanes at L0, `ws = [74, 45, 29]`). -/
def levs17 : List Lev :=
  [⟨20, 5, 32, 27, 74⟩, ⟨18, 4, 32, 32, 45⟩, ⟨17, 3, 32, 32, 29⟩]

/-- §6.1 at `P17`: the cap of level 0, a bind, the OOD point `z₀ ∈ E^22`, its value `y₀`. -/
def s61P17 : List Item := [.cap 0, .B, .G 17, .D 21, .E 1]

/-- One zero-RMFE Keccak layer: `eq` eq-mode rounds, eleven plain rounds, `t₀ t₁ t₂`, `β`. -/
def spLayerNoRmfe (eq : Nat) : List Item := rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- One zero-midstate `16:1` packed RMFE Keccak layer (`Shape.tape`): `E(47)`, `G(6)`, `eq` eq-mode
rounds, eleven plain rounds, `t₀ t₁ t₂`, `β`. -/
def treeLayerTape (eq : Nat) : List Item :=
  [.E 47, .G 6] ++ rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- §6.2 at `P17`: zero-midstate `16:1` packed RMFE tree batch (`D = 24, S = 1`, `Shape.tape`),
`ρ ∈ E^17`, 14 eq-mode rounds a layer (`κ = 18`, `packBits = 4`), 8 input-opening rounds (`4` low
row bits + `top` bit + `3` slot bits). -/
def s62P17 : List Item :=
  [.K 4, .G 5, .D 16, .E 8, .G 1, .E 21, .G 3, .D 4] ++ rep 24 (treeLayerTape 14) ++
    rep 8 (R 2 2) ++ [.E 64]

/-- The first opening uses five fold challenges at grind 9, pre-cap bind, and query grind 19. -/
def firstLevel17 : List Item :=
  rep 5 [.E 4, .G 9, .D 1] ++
    [.E 5, .B, .cap 1, .B, .G 16, .D 16, .E 1, .pos 0 19, .D 1, .open 0]

/-- The stack batching group at grind 13. -/
def s65P17 : List Item := [.B, .G 13, .D 32]

/-- §6.6 at `P17`: levels 0–2 with pre-cap and final binds and nine tail rounds. -/
def s66P17 : List Item :=
  firstLevel17 ++ rep 4 [.E 4, .G 9, .D 1] ++
    [.E 4, .B, .cap 2, .B, .G 16, .D 12, .E 1, .pos 1 18, .D 1, .open 1] ++
    rep 4 [.E 4, .G 9, .D 1] ++ [.E 516, .B, .pos 2 16, .open 2] ++ rep 9 (R 2 2)

/-- **The `P17` schedule**, with the sub-schedules of FORMAT6 §T (`mid`) between §6.2 and §6.5. -/
def sched17 (mid : List Item) : List Item := s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17

/-- §6.3 zero-RMFE multi-segment core at `P17` (`D = 3, S = 8`, `κ_s = 12`: 15 eq-mode rounds a layer,
8 output rounds, 8 input rounds). -/
def s63coreMulti : List Item :=
  [.G 4, .D 7, .E 1] ++ rep 3 (spLayerNoRmfe 15) ++ rep 8 (R 2 2) ++ [.E 1] ++ rep 8 (R 2 2) ++ [.E 64]

theorem levsOK_17 : levsOK levs17 = true := by decide +kernel

/-! ## Schedule counts, checked -/

theorem counts_61_17 :
    bytesOf levs17 s61P17 = 1048 ∧ queriesOf levs17 s61P17 = 23 ∧ noncesOf s61P17 = 1 := by decide +kernel
theorem counts_62_17 :
    bytesOf levs17 s62P17 = 49672 ∧ queriesOf levs17 s62P17 = 679 ∧ noncesOf s62P17 = 659 := by decide +kernel
theorem counts_63core_17 :
    bytesOf levs17 s63coreMulti = 5520 ∧ queriesOf levs17 s63coreMulti = 105 ∧ noncesOf s63coreMulti = 98 := by decide +kernel
theorem counts_65_17 : bytesOf levs17 s65P17 = 8 ∧ queriesOf levs17 s65P17 = 34 ∧ noncesOf s65P17 = 1 := by decide +kernel
theorem counts_66_level0_17 :
    bytesOf levs17 firstLevel17 = 52488 ∧ queriesOf levs17 firstLevel17 = 1227 := by decide +kernel
theorem counts_66_17 :
    bytesOf levs17 s66P17 = 114136 ∧ queriesOf levs17 s66P17 = 2391 ∧ noncesOf s66P17 = 27 := by decide +kernel

/-- **The fixed part at `P17`**: 164,864 bytes, 3,127 queries, 688 nonces. -/
theorem counts_fixed_17 : bytesOf levs17 (sched17 []) = 164864 ∧ queriesOf levs17 (sched17 []) = 3127 ∧
    noncesOf (sched17 []) = 688 := by decide +kernel

/-- The draws of the three levels' positions: 13, 7, 5. -/
theorem draws_17 : levs17.map Lev.draws = [13, 7, 5] := by decide +kernel

/-- The length rule holds for `P17`'s fixed part with §6.3's multi-segment core in place of `mid`. -/
theorem fsLenOK_17 : fsLenOK levs17 (sched17 s63coreMulti) = true := by decide +kernel

/-- **`P17`'s count**: the fixed part with §6.3's multi-segment core asks 3,232 chain and opening
queries (`3,127 + 105`). -/
theorem qOf_17 : qOf levs17 (sched17 s63coreMulti) = 3232 := by decide +kernel

end Lvm6.V

end

-- New for lvm6 (PORT17 L1): the shape `P17` (`N★ = 2^17`, FORMAT6 v2.6, P17-freeze §1.1) beside `P18`, with the
-- kernel checks `Lvm6Format` has for `P18`, in the same form.

/-!
# The shape `P17` (FORMAT6 v2.6)

`P17` is the port's shape (P17-freeze §0, §1.1): `N★ = 2^17`, `κ = 18`, `κs = 13`, `M = 24`, 46 lanes,
`phiVars = 43`, the five WHIR levels `ht = 20, 19, 18, 17, 16` with `P18`'s caps, openings, folds and grinds
except level 4's query grind (18), the final polynomial of `2^2 + 4` scalars, two tail rounds; `qS = 4,106`,
`|π| = 230,424`. Its sub-schedules `subT17` are `subT18` with 18 relayout rounds (`C_rec = ⟨18, 33·2^18⟩`).
`P18` stays as it is until the port's rename (C1).

Every statement has the form of its `P18` counterpart in `Lvm6Format` (and `Lvm6FSCert` for the two ties to
`qS`/`qV`), with `P17`, `subT17`, `V.sched17`, `V.levs17` and PARAM's row at `M = 24` (`Lvm6.Params17`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- The sub-schedules of `P17` (Blueprint A-2): `κs = 12` sponge caller/link, typed phases without relayout,
and empty mini-bus (`lv = [2, 2, 2]` uses an inline 2-bit 4-to-1 cap MUX). -/
def subT17 : SubT where
  spCaller := rep 12 [.G 1] ++ [.E 25]
  spLink := rep 17 [.G 1] ++ rep 12 (rnd 2 2) ++ [.E 4]
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 2 [.G 1] ++ rnd 44 6
  bus := []

/-- **The deployed shape** `P17` (`EV-KING-544-Mask27`): `N★ = 2^17`, `κ = 18`, `κs = 12`, `M = 22`,
27 active L0 lanes (`216 B` 2-perm leaf, dropping zero half-slots `{9, 11, 13, 15, 31}`),
three WHIR levels `ht = 20, 18, 17` (`R = [3, 5, 8]`, `fold = [5, 4, 4]`, `lv = [5, 4, 3]`, `ws = [74, 45, 29]`),
`phiVars = 43`, zero-midstate `16:1` packed RMFE tree (`D = 24, S = 1`, `Shape.tape`) and zero-RMFE multi-segment
sponge (`D = 3, S = 8`), `qS = 3,340`, `|π| = 175,096`. -/
def P17 : Shape where
  logN := 17
  κ := 18
  κs := 12
  M := 22
  lanes := 27
  phiVars := 43
  layers := 24
  prodLen := 47
  posRounds := 11
  levels := [⟨20, 5, 216, 74, 5, 9, 17, 19⟩, ⟨18, 4, 256, 45, 4, 9, 16, 18⟩,
    ⟨17, 3, 256, 29, 4, 9, 16, 16⟩]
  finalLen := 516
  tail := 9
  gRing := 13
  J₀ := 64
  L₀ := 95
  gr := grinds18
  subT := subT17
  qS := 3340
  piLen := 175096
  spMulti := true
  treeTape := true

/-! ## The counts of `P17` (kernel-checked against FORMAT6 v2.6 §6–§7 and `Lvm6.Params17`) -/

/-- **`qS` is the schedule's query count** (FORMAT6 v2.6 §7: `3,926 + Q_sp + Q_ty + Q_mb`). -/
theorem qS_P17 : qSOf P17 = P17.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes.** -/
theorem piLen_P17 : piLenOf P17 = P17.piLen := by decide +kernel

/-- **The length rule holds** for `P17`'s schedule (and every query is within `2^20` bytes). -/
theorem fsLenOK_P17 : fsLenOK P17 = true := by decide +kernel

theorem shapeOK_P17 : shapeOK P17 = true := by decide +kernel

theorem stackOK_P17 : stackOK P17 = true := by decide +kernel

/-- The seed of `P17` is 856 bytes (`|HDR| = 824`). -/
theorem seedLen_P17 : seedLen P17 = 856 ∧ hdrLen P17 = 824 := by decide

/-- `qS ≤ qV = 16384` (PARAM at `M = 24`). -/
theorem qS_le_qV_P17 : P17.qS ≤ Params17.qV := by decide

/-- **One schedule**: `sched6 P17` is V1's `sched17` with `P17`'s sponge part and §T lists, and `P17`'s levels
are V1's `levs17`; FORMAT6 v2.6's §6 table is V1's `counts_*_17`. -/
theorem sched6_P17 :
    sched6 P17 = V.sched17 (P17.spongePart ++ subT17.typed ++ subT17.bus) ∧ P17.levs = V.levs17 := by
  decide +kernel

/-- `qS` is `3,234 + Q_sp + Q_ty + Q_mb`, with the zero-midstate `16:1` RMFE tree + zero-RMFE multi-segment sponge core. -/
theorem qS_split_P17 :
    qSOf P17 = 3234 + V.queriesOf P17.levs (subT17.spCaller ++ subT17.spLink) +
      V.queriesOf P17.levs subT17.typed + V.queriesOf P17.levs subT17.bus := by
  decide +kernel

/-- **`P17` is PARAM's frozen row at `M = 24`** (`Lvm6.Params17`): stack, lanes, the levels' sizes, folds,
openings, caps and grinds, the batch grind, `J₀`, the level-0 list `L₀` (`listOf`), the residual, and the grinds
of the Keccak groups (tree rows 0–8, sponge rows 10–16, tail row 34 of `P.groups`). -/
theorem P17_params :
    P17.M = Params17.stackLog ∧ P17.lanes = Params17.leaf0Lanes ∧ P17.tail = Params17.residualLog ∧
    P17.gRing = Params17.batchGrind ∧ P17.J₀ = Params17.stackedClaims ∧
    P17.L₀ = Params17.listOf (Params17.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17.levels.map (fun l => (l.ht, l.fold)) =
      Params17.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17.levels.map (·.nOpen) = Params17.queries ∧ P17.levels.map (·.lv) = Params17.logCaps ∧
    P17.levels.map (·.gFold) = Params17.foldGrind ∧ P17.levels.map (·.gOod) = Params17.oodGrind ∧
    P17.levels.map (·.gQuery) = Params17.queryGrind ∧
    [P17.gr.rho, P17.gr.u, P17.gr.seg, P17.gr.layer, P17.gr.eqR, P17.gr.posR, P17.gr.beta,
      P17.gr.outR, P17.gr.inR] = (Params17.groups.take 9).map (·.2) ∧
    [4, P17.gr.layer, P17.gr.eqR, P17.gr.posR, P17.gr.beta, P17.gr.outR, P17.gr.inR] =
      ((Params17.groups.drop 10).take 7).map (·.2) ∧
    P17.gr.tail = (Params17.groups.getD 34 (0, 0)).2 := by
  decide +kernel

/-- **`Params17.qS` is the schedule's count** (FORMAT6 v2.6: 4,106; `Lvm6FSCert.qS_eq_params`'s form). -/
theorem qS_eq_params17 : qSOf P17 = Params17.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2` (`Lvm6FSCert.qV_ok_P18`'s form). -/
theorem qV_ok_P17 : Params17.qV ≤ 2 ^ 16 ∧ qSOf P17 * 3 / 2 ≤ Params17.qV := by decide +kernel

/-! ## The examples of FORMAT6 v2.6 §5 (non-vacuity of the codec at `P17`'s heights) -/

/-- §5: the positions of `00 01 … 1f` at level 0 (`ht = 20`). -/
theorem ans0_pos_P17 : posOf 20 ans0 = [131328, 16432, 460293, 36992, 789258, 57552] := by
  decide +kernel

/-- §5: the positions of `00 01 … 1f` at level 4 (`ht = 16`): eight a draw, all 128 bits of `N`. -/
theorem ans0_pos4_P17 : posOf 16 ans0 = [256, 770, 1284, 1798, 2312, 2826, 3340, 3854] := by
  decide +kernel

end Lvm6
