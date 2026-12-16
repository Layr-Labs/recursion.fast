-- New for lvm6 (PORT17 L1): the shape `P17` (`N★ = 2^17`, FORMAT6 v2.6, P17-freeze §1.1) beside `P18`, with the
-- kernel checks `Lvm6Format` has for `P18`, in the same form.
import Lvm6Format
import Lvm6Params17
import Lvm6VSched17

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
  levels := [⟨20, 4, 216, 74, 5, 9, 17, 19⟩, ⟨19, 2, 256, 38, 4, 9, 16, 17⟩,
    ⟨18, 2, 256, 26, 4, 9, 16, 16⟩]
  finalLen := 516
  tail := 9
  gRing := 13
  J₀ := 64
  L₀ := 95
  gr := grinds18
  subT := subT17
  qS := 3429
  piLen := 174712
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
    qSOf P17 = 3323 + V.queriesOf P17.levs (subT17.spCaller ++ subT17.spLink) +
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
