import PackedBundle0037
import PackedBundle0090
import PackedBundle0090Part1
import LvmXLayout

section ScopeLvmDecideM3Real
-- new for lvm (WP-9; frozen into WP-11a's interface by INT-2): the executable verifier's M3 decision from
-- the lvm tables (`LvmM3Tab`). The leaf decomposition transcribes the protocol's `Bus.busOut` (WP-2's
-- port of leanVM `Protocol/Bus.lean`: sources, stable largest-first stacking, selector weights,
-- `flushForm`, `countForm`, `total`) for an instance with no boundary block and no padding row.

/-!
# The executable M3 decision of the lvm instance

**Bus** (`busFinalR`). From `α`, `β`, the grand product's point `ζ` and its three values, side by
side (push, pull, count): the side's blocks in the protocol's order (each table's read pushes then
seed pushes; read pulls then finalize pulls; count columns), stably sorted largest first and stacked
at aligned offsets in `2^μ`; block `b`'s selector weight `w_b = eq(sel_b, ζ_{≥κ_b})`; on its table,
a flush block adds `w_b·(β + Σ_i eq(α, i)·coord_i)` to the side's form (characteristic two), a count
block `w_b·X_c`; the side's total is `v + 1 + Σ_b w_b` (no boundary block, no padding row). The bus
phase ends with one scalar that must be zero (`LvmM3Phase.lvmBusProg`): `leafdecReads = 1`.

**Tables** (`nativeTable`). Every column of a sumcheck table is an evaluation the prover sends,
committed and fixed alike (leanVM's derived columns); the constraints are the table's `CPoly`s at the
evaluations. **Claims** (`tableClaimsR`): each committed column's value at the table's point, on its
commitment. **Fixed columns** (A23, BLUEPRINT §12): `fixColsR` lists every fixed column but `PUB`'s
value column (`PUB` = sumcheck table `Params.pubTab`, its column 0); their sent evaluations
(`fixSentR`) are batched into the accumulator and their closed forms (`fixValsR`) are evaluated once,
at the folded point (`PhiC`, `LvmDecide`); `PUB`'s value column is checked against the header lanes
(`pubCheckR`). INT-2's per-column check `tableCheckR` stays defined (WP-9b's lemmas use it) but `V`
no longer runs it.

**`V_S`** (INT-2). `M3.real p tabs` is WP-11a's interface (`LvmDecideM3`) filled with these and the
layout and links of `M3.ofParts`; `V_S` is `VS p (M3.real p tabs)` (`LvmVerifierS.VSL`), `tabs` being
`fun pub => LvmM3LoopTab.lvmTabs Q pl groups (arrsOf pub) aux` of the final program (`fitsR` on its
shapes, which do not depend on `pub`). **`fitsR p tabs`** is the size
condition the record must meet for the tables (`Params.busDepth`, `leafdecReads = 1`, `tableRounds`,
`tableEvals`; the values are frozen in `LvmParams` from WP-9's size model).
-/

set_option autoImplicit false

namespace Lvm.M3

open Lvm DM

/-! ## Tables, claims, fixed columns -/

/-- A column of `Φ` (A23): its table's index and log-height, its column index, its closed form. -/
structure FixCol where
  /-- The table's index among the sumcheck tables. -/
  tab : Nat
  /-- The table's log-height. -/
  τ : Nat
  /-- The column's index in the table. -/
  col : Nat
  /-- The closed form of the column's extension (`ColSrc.fix`'s `ev`). -/
  ev : List FE → FE

/-- **`fixCols`** (BLUEPRINT §12.2): every fixed column of `tabs`, in table order then column order,
except column 0 of table `pubTab` (`PUB`'s value column). -/
def fixColsR (tabs : List Tab) (pubTab : Nat) : List FixCol :=
  tabs.zipIdx.flatMap fun (t, j) =>
    t.cols.zipIdx.filterMap fun (c, i) => match c with
      | .com _ _ => none
      | .fix _ e => if j == pubTab && i == 0 then none else some ⟨j, t.τ, i, e⟩

/-- **The closed forms of `fixCols`** at `p ∈ E^tableRounds`: column `k` at `p.take τ_k`. -/
def fixValsR (tabs : List Tab) (pubTab : Nat) (p : List FE) : List FE :=
  (fixColsR tabs pubTab).map fun c => c.ev (p.take c.τ)

/-- The tables of the table sumcheck: those with a constraint, a read or a seed. -/
def sumcheckTabs (tabs : List Tab) : List Tab :=
  tabs.filter fun t => !t.cons.isEmpty || !t.reads.isEmpty || !t.seeds.isEmpty

/-- The push side's leaves: one per row of every read and every seed of every sumcheck table. -/
def pushLeavesR (tabs : List Tab) : Nat :=
  ((sumcheckTabs tabs).map fun t => (t.reads.length + t.seeds.length) * 2 ^ t.τ).sum

end Lvm.M3

end ScopeLvmDecideM3Real
