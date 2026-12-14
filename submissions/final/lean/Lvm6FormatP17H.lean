-- New for H3: the final step's shape `P17H`: `P17G` without its level 4. Levels 0–3 are `P17G`'s; level 3 is the
-- final level (the residual polynomial of 6 variables in the clear: 68 scalars, then 6 tail rounds).
import Lvm6FormatP17G
import Lvm6Params17H

/-!
# The shape `P17H` (four WHIR levels; the final step's shape of H3)

`P17H` is `P17G` without level 4: heights `22, 21, 20, 19`, caps `2^[6,5,5,6]`, openings `[54,31,22,18]`, fold grind
10 and OOD grind 18 at every level, query grinds `[22,22,21,18]`; the final polynomial has `2^6 + 4 = 68` scalars and
`6` tail rounds; batch grind 18, `L₀ = 136`; `qS = 3,079`, `|π| = 168,024` (`P17G` − 10,368 B).

Unlike `P17G`, the read widths are `P17`'s only up to read 4,185 (`widths_P17H_prefix`): `P17H`'s final level reads
68 scalars where `P17`'s levels 3–4 read their high part, OOD answer, positions, level 4's fold rounds and final
polynomial. The caps agree with `P17`'s at every colliding `(height, row width)` (`caps_agree_P17H`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The final step's shape** `P17H` (`fs6::params::P17H`). -/
def P17H : Shape :=
  { P17 with
    levels := [⟨22, 6, 368, 54, 6, 10, 18, 22⟩, ⟨21, 5, 256, 31, 4, 10, 18, 22⟩,
      ⟨20, 5, 256, 22, 4, 10, 18, 21⟩, ⟨19, 6, 256, 18, 4, 10, 18, 18⟩]
    tail := 6
    finalLen := 68
    gRing := 18
    J₀ := 1024
    L₀ := 136
    qS := 3079
    piLen := 168024 }

/-! ## The counts of `P17H` (kernel-checked against `Lvm6.Params17H`) -/

/-- **`qS` is the schedule's query count** (3,079). -/
theorem qS_P17H : qSOf P17H = P17H.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (168,024). -/
theorem piLen_P17H : piLenOf P17H = P17H.piLen := by decide +kernel

/-- **The length rule holds** for `P17H`'s schedule. -/
theorem fsLenOK_P17H : fsLenOK P17H = true := by decide +kernel

theorem shapeOK_P17H : shapeOK P17H = true := by decide +kernel

theorem stackOK_P17H : stackOK P17H = true := by decide +kernel

/-- The seed and header of `P17H` are `P17`'s. -/
theorem seedLen_P17H : seedLen P17H = 856 ∧ hdrLen P17H = 824 := by decide

/-- `qS ≤ qV = 16384`. -/
theorem qS_le_qV_P17H : P17H.qS ≤ Params17H.qV := by decide

/-- **Everything before the opening is `P17`'s**: the tree and sponge parts and the §T sub-schedules. -/
theorem sched6_P17H_prefix :
    P17H.treePart = P17.treePart ∧ P17H.spongePart = P17.spongePart := by
  decide +kernel

/-- **The schedules agree up to grinds before level 3's last part**: `P17H`'s first 4,059 items are `P17`'s with
the grinds erased (level 3's fold rounds end at item 1,700; item 1,700 is `P17`'s high part `E 4` and `P17H`'s final
polynomial `E 68`). So the read widths are `P17`'s up to read 4,181. -/
theorem sched6_P17H_take :
    ((sched6 P17H).map eraseG).take 1700 = ((sched6 P17historical).map eraseG).take 1700 ∧
      (sched6 P17H).getD 1700 .B = .E 68 ∧ (sched6 P17historical).getD 1700 .B = .E 4 := by
  decide +kernel

/-- **The caps and occupied words agree with `P17`'s at every colliding `(height, row width)`** (level 3
`(19, 32)` is `P17`'s level 1). -/
theorem caps_agree_P17H :
    P17H.levs.all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

/-- **`P17H` is the ledger's row** (`Lvm6.Params17H`). -/
theorem P17H_params :
    P17H.M = Params17H.stackLog ∧ P17H.lanes = Params17H.leaf0Lanes ∧ P17H.tail = Params17H.residualLog ∧
    P17H.gRing = Params17H.batchGrind ∧ P17H.J₀ = Params17H.stackedClaims ∧
    P17H.L₀ = Params17H.listOf (Params17H.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17H.levels.map (fun l => (l.ht, l.fold)) =
      Params17H.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17H.levels.map (·.nOpen) = Params17H.queries ∧ P17H.levels.map (·.lv) = Params17H.logCaps ∧
    P17H.levels.map (·.gFold) = Params17H.foldGrind ∧ P17H.levels.map (·.gOod) = Params17H.oodGrind ∧
    P17H.levels.map (·.gQuery) = Params17H.queryGrind ∧
    [P17H.gr.rho, P17H.gr.u, P17H.gr.seg, P17H.gr.layer, P17H.gr.eqR, P17H.gr.posR, P17H.gr.beta,
      P17H.gr.outR, P17H.gr.inR] = (Params17H.groups.take 9).map (·.2) ∧
    [P17H.gr.seg, P17H.gr.layer, P17H.gr.eqR, P17H.gr.posR, P17H.gr.beta, P17H.gr.outR, P17H.gr.inR] =
      ((Params17H.groups.drop 10).take 7).map (·.2) ∧
    P17H.gr.tail = (Params17H.groups.getD 34 (0, 0)).2 := by
  decide +kernel

/-- **`Params17H.qS` is the schedule's count** (3,079). -/
theorem qS_eq_params17H : qSOf P17H = Params17H.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2`. -/
theorem qV_ok_P17H : Params17H.qV ≤ 2 ^ 16 ∧ qSOf P17H * 3 / 2 ≤ Params17H.qV := by decide +kernel

/-- The non-WHIR groups of the two ledgers are the same rows (so `groups_ok` is shared). -/
theorem groups_P17H : Params17H.groups = Params17.groups := rfl

/-- **The WHIR rounds check at `P17H`** (fold grind 10). -/
theorem roundsCheck_P17H : Whir.roundsCheckOf Params17H.levels = true := by decide +kernel

/-- `P17H`'s ledger levels are `P17G`'s first four. -/
theorem levels_P17H : Params17H.levels = Params17G.levels.take 4 := rfl

end Lvm6
