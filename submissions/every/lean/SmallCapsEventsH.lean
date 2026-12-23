-- New for every H(0) (Δ6 step 3, route D): the slot views of `SmallCapsEvents` at H(0): `fixedEventH`,
-- `layerSlotH`, `fixedOpeningH` read words through `physicalWordH`, and the slot facts move from `logicalMemH M`
-- to `M`.
import SmallCapsWordMapH
import Lvm6QCStmt

/-!
# The H(0) slot views (`layerSlotH`, `fixedOpeningH`)

A copy of `SmallCapsEvents`' slot views with `physicalWord`, `logicalMem` replaced by `physicalWordH`,
`logicalMemH`:

* **`fixedEventH`**: a circuit slot's words are fixed by `physicalWordH`; then `event_unchangedH`,
  `eventMatch_originalH`, `powLay_originalH` read it the same in `logicalMemH M` and in `M`;
* **`layerSlotH`** (an opening slot's row words sent through `physicalWordH`) and **`fixedOpeningH`** (a phase slot
  is fixed); then `openingEvents_originalH`, `openingPow_originalH` move the opening's slot facts from
  `logicalMemH M` at the row slots to `M` at their `layerSlotH` images.

The rest of `SmallCapsEvents` (`openedRows_original`, the cell views, `wordBeforeOpenings`) is not copied here.
Controls: `Lvm6ControlsWordMapH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.E2V Lvm.Q2 Lvm6.QK
open LeanVM.Protocol.Compile

/-- **A circuit slot whose words `physicalWordH` fixes** (`fixedEvent` at H(0)): the two words of an extension
element, the word of a base element, the three words of a grinding slot. -/
def fixedEventH : LEv → Bool
  | .e a => decide (physicalWordH a = a ∧ physicalWordH (a+1) = a+1)
  | .k a => decide (physicalWordH a = a)
  | .d a _ => decide (physicalWordH a = a ∧ physicalWordH (a+1) = a+1 ∧ physicalWordH (a+2) = a+2)

theorem event_unchangedH (M : Mem) (slot : LEv) (event : Ev) (fixed : fixedEventH slot = true) :
    EvM (logicalMemH M) slot event ↔ EvM M slot event := by
  cases slot <;> cases event <;>
    simp only [fixedEventH, decide_eq_true_eq] at fixed <;>
    simp [EvM, ev2, ld2, C2.val, Cell.val, kc, Mem.rd, logicalMemH, lk, fixed,
      and_assoc] at *

theorem eventMatch_originalH {M : Mem} {slots : List LEv} {events : List Ev}
    (fixed : slots.all fixedEventH = true) (matched : EvMatch (logicalMemH M) slots events) :
    EvMatch M slots events := by
  induction matched with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fixed
    exact .cons ((event_unchangedH _ _ _ fixed.1).mp h) (ih fixed.2)

theorem powLay_originalH {M : Mem} {slots : List LEv}
    (fixed : slots.all fixedEventH = true) (work : PowLay (logicalMemH M) slots) :
    PowLay M slots := by
  intro a g mem
  have eq : physicalWordH (a+2) = a+2 :=
    (of_decide_eq_true (List.all_eq_true.mp fixed _ mem)).2.2
  simpa only [lk, logicalMemH, eq] using work a g mem

open Lvm6
open Lvm6.QC

/-- **An opening slot's rows read through `physicalWordH`** (`layerSlot` at H(0)); other slots are unchanged. -/
def layerSlotH : OEv → OEv
  | .o rows => .o (rows.map fun row => row.map (Option.map physicalWordH))
  | slot => slot

/-- **An opening-phase slot that `physicalWordH` fixes** (`fixedOpening` at H(0)): a phase slot is
`fixedEventH`; caps and rows always pass. -/
def fixedOpeningH : OEv → Bool
  | .b slot => fixedEventH slot
  | _ => true

theorem mappedRowsH (M : Mem) (rows : List (List (Option Nat))) :
    rowsOf (logicalMemH M) rows = rowsOf M (rows.map fun row => row.map (Option.map physicalWordH)) := by
  simp only [rowsOf, List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro word _
  cases word <;> rfl

theorem openingEvent_originalH (M : Mem) (slot : OEv) (event : Ev)
    (fixed : fixedOpeningH slot = true) :
    OEvM (logicalMemH M) slot event ↔ OEvM M (layerSlotH slot) event := by
  cases slot with
  | b phase => exact event_unchangedH M phase event fixed
  | c ht wd => cases event <;> rfl
  | o rows =>
    cases event <;> simp only [OEvM, layerSlotH, mappedRowsH]

/-- **The opening's events at H(0)**: matched in `logicalMemH M` at `slots`, they match in `M` at
`slots.map layerSlotH`. -/
theorem openingEvents_originalH {M : Mem} {slots : List OEv} {events : List Ev}
    (fixed : slots.all fixedOpeningH = true) (matched : OEvMatch (logicalMemH M) slots events) :
    OEvMatch M (slots.map layerSlotH) events := by
  induction matched with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fixed
    exact .cons ((openingEvent_originalH _ _ _ fixed.1).mp h) (ih fixed.2)

/-- **The opening's grinding at H(0)**: passing in `logicalMemH M` at `slots`, it passes in `M` at
`slots.map layerSlotH`. -/
theorem openingPow_originalH {M : Mem} {slots : List OEv}
    (fixed : slots.all fixedOpeningH = true) (work : PowLayO (logicalMemH M) slots) :
    PowLayO M (slots.map layerSlotH) := by
  intro a g mem
  obtain ⟨slot, hs, he⟩ := List.mem_map.mp mem
  cases slot with
  | c _ _ => cases he
  | o _ => cases he
  | b s =>
    simp only [layerSlotH, OEv.b.injEq] at he
    subst s
    have check : fixedEventH (.d a g) = true := List.all_eq_true.mp fixed _ hs
    have eq : physicalWordH (a+2) = a+2 := (of_decide_eq_true check).2.2
    simpa only [lk, logicalMemH, eq] using work a g hs

end Multiproof.SmallCaps
