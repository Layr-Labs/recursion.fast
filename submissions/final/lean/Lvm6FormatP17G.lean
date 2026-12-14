-- New for P17F (LEAN stream, CONTRACT CHANGE REQUEST candidate): the final step's shape `P17G`: `P17F` with the
-- WHIR layer's frozen grinds (fold 10, OOD 18), so that the generic ladder `Whir.ladAt` applies (`rowsOK_P17G`).
import Lvm6FormatP17
import Lvm6Params17G
import Lvm6WhirProg

/-!
# The shape `P17G` (a final-step shape the existing WHIR soundness layer covers)

`P17G` is `P17` with the level-0 rate `1/16`: heights `22, 21, 20, 19, 18`, caps `2^[6,5,5,6,5]`, openings
`[54,31,22,18,15]`, fold grind 10 and OOD grind 18 at every level (`P17`'s), query grinds `[22,22,21,18,22]`; batch grind
18, `L₀ = 136`; `qS = 3,304`, `|π| = 178,392` (`P17F` + 1,552 B). Read widths are `P17`'s (`rw_P17G`), caps agree at
colliding keys (`caps_agree_P17G`, removed in H7: `P17` is now P17S (C4″), whose key `(18, 32)` has cap `2^6`
against `P17G`'s `2^5`; no union contains both and nothing used it), and **`rowsOK_P17G : Whir.RowsOK P17G Params17G.levels`**: the WHIR ladder of
`Lvm6WhirProg` (`ladAt`, `ladAt_ok`) is available at `P17G` with no change to the WHIR layer.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The final step's shape** `P17G` (`fs6::params::P17G`). -/
def P17G : Shape :=
  { P17 with
    finalLen := 8
    tail := 2
    levels := [⟨22, 6, 368, 54, 6, 10, 18, 22⟩, ⟨21, 5, 256, 31, 4, 10, 18, 22⟩,
      ⟨20, 5, 256, 22, 4, 10, 18, 21⟩, ⟨19, 6, 256, 18, 4, 10, 18, 18⟩,
      ⟨18, 5, 256, 15, 4, 10, 18, 22⟩]
    gRing := 18
    J₀ := 1024
    L₀ := 136
    qS := 3304
    piLen := 178392 }

/-! ## The counts of `P17G` (kernel-checked against `Lvm6.Params17G`) -/

/-- **`qS` is the schedule's query count** (3,273). -/
theorem qS_P17G : qSOf P17G = P17G.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (176,840). -/
theorem piLen_P17G : piLenOf P17G = P17G.piLen := by decide +kernel

/-- **The length rule holds** for `P17G`'s schedule. -/
theorem fsLenOK_P17G : fsLenOK P17G = true := by decide +kernel

theorem shapeOK_P17G : shapeOK P17G = true := by decide +kernel

theorem stackOK_P17G : stackOK P17G = true := by decide +kernel

/-- The seed and header of `P17G` are `P17`'s. -/
theorem seedLen_P17G : seedLen P17G = 856 ∧ hdrLen P17G = 824 := by decide

/-- `qS ≤ qV = 16384`. -/
theorem qS_le_qV_P17G : P17G.qS ≤ Params17G.qV := by decide

/-- **Everything before the opening is `P17`'s** except level 0's OOD grind in §6.1: the tree and sponge parts
and the §T sub-schedules are the same lists. -/
theorem sched6_P17G_prefix :
    P17G.treePart = P17.treePart ∧ P17G.spongePart = P17.spongePart := by
  decide +kernel

/-- An item with its grind erased (a read's width does not depend on the grind). -/
def eraseG : Item → Item
  | .G _ => .G 0
  | .pos i _ => .pos i 0
  | it => it

theorem widths_eraseG (s : List Item) : V.widths (s.map eraseG) = V.widths s := by
  induction s with
  | nil => rfl
  | cons it r ih => cases it <;> simp only [List.map_cons, V.widths, eraseG, V.widthsI, ih]

def P17historical : Shape where
  logN := 17
  κ := 18
  κs := 13
  M := 24
  lanes := 46
  phiVars := 43
  layers := 12
  prodLen := 47
  posRounds := 11
  levels := [⟨20, 7, 368, 113, 6, 10, 15, 17⟩, ⟨18, 6, 256, 60, 4, 10, 14, 13⟩,
             ⟨17, 6, 256, 34, 4, 10, 15, 14⟩, ⟨15, 6, 256, 26, 4, 10, 16, 16⟩,
             ⟨12, 6, 256, 28, 4, 10, 13, 13⟩]
  finalLen := 8
  tail := 2
  gRing := 12
  J₀ := 53
  L₀ := 46
  gr := grinds18
  subT := subT17
  qS := 4284
  piLen := 248168

/-- The schedules of `P17G` and `P17` are the same items up to the grinds. -/
theorem sched6_eraseG_P17G : (sched6 P17G).map eraseG = (sched6 P17historical).map eraseG := by
  decide +kernel

/-- **The read widths are `P17`'s item for item** (Stage 0 (a), constraint 1): the scheme's `rw` is
`V.rwOf (sched6 sh)`, and `P17G`'s list of widths is `P17`'s. -/
theorem widths_P17G : V.widths (sched6 P17G) = V.widths (sched6 P17historical) := by
  rw [← widths_eraseG, ← widths_eraseG (sched6 P17historical), sched6_eraseG_P17G]

theorem rw_P17G : V.rwOf (sched6 P17G) = V.rwOf (sched6 P17historical) := by
  unfold V.rwOf; rw [widths_P17G]

/-- **`P17G` is the ledger's row** (`Lvm6.Params17G`). -/
theorem P17G_params :
    P17G.M = Params17G.stackLog ∧ P17G.lanes = Params17G.leaf0Lanes ∧ P17G.tail = Params17G.residualLog ∧
    P17G.gRing = Params17G.batchGrind ∧ P17G.J₀ = Params17G.stackedClaims ∧
    P17G.L₀ = Params17G.listOf (Params17G.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17G.levels.map (fun l => (l.ht, l.fold)) =
      Params17G.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17G.levels.map (·.nOpen) = Params17G.queries ∧ P17G.levels.map (·.lv) = Params17G.logCaps ∧
    P17G.levels.map (·.gFold) = Params17G.foldGrind ∧ P17G.levels.map (·.gOod) = Params17G.oodGrind ∧
    P17G.levels.map (·.gQuery) = Params17G.queryGrind ∧
    [P17G.gr.rho, P17G.gr.u, P17G.gr.seg, P17G.gr.layer, P17G.gr.eqR, P17G.gr.posR, P17G.gr.beta,
      P17G.gr.outR, P17G.gr.inR] = (Params17G.groups.take 9).map (·.2) ∧
    [P17G.gr.seg, P17G.gr.layer, P17G.gr.eqR, P17G.gr.posR, P17G.gr.beta, P17G.gr.outR, P17G.gr.inR] =
      ((Params17G.groups.drop 10).take 7).map (·.2) ∧
    P17G.gr.tail = (Params17G.groups.getD 34 (0, 0)).2 := by
  decide +kernel

/-- **`Params17G.qS` is the schedule's count** (3,273). -/
theorem qS_eq_params17F : qSOf P17G = Params17G.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2`. -/
theorem qV_ok_P17G : Params17G.qV ≤ 2 ^ 16 ∧ qSOf P17G * 3 / 2 ≤ Params17G.qV := by decide +kernel

/-- The non-WHIR groups of the two ledgers are the same rows (so `groups_ok` is shared). -/
theorem groups_P17G : Params17G.groups = Params17.groups := rfl

/-- **The generic WHIR ladder applies at `P17G`** (fold grind 10, OOD grind 18: `RowsOK.hgr`). -/
theorem roundsCheck_P17G : Whir.roundsCheckOf Params17G.levels = true := by decide +kernel

theorem rowsOK_P17G : Whir.RowsOK P17G Params17G.levels :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **The rows of `P17G`** (`midE i ko ℓ h κ' ℓ' h' kq t c gQ A'`, `finE κ ℓ h kq t c gq`), as `fWhirF` uses them. -/
theorem midRow_P17G : (List.range 4).map (Whir.midRow P17G Params17G.levels) =
    [⟨0, 17, 6, 22, 14, 4, 21, 10, 54, 5, 22, 191450 - 4, 18⟩, ⟨1, 13, 4, 21, 10, 4, 20, 5, 31, 6, 22, 35745 - 4, 18⟩,
      ⟨2, 9, 4, 20, 6, 4, 19, 3, 22, 6, 21, 7261 - 4, 18⟩, ⟨3, 5, 4, 19, 2, 4, 18, 2, 18, 6, 18, 1908 - 4, 18⟩] := by
  decide +kernel

theorem finRow_P17G : Whir.finRow P17G 4 = ⟨2, 4, 18, 2, 15, 7, 22⟩ := by decide +kernel

end Lvm6
