-- New for every H(0) (Δ6 split): the stream-lane split, the ring slots and the opening's `RowsF` and slot facts of
-- the H(0) child: the generic Split family (`Lvm6.Node.SplitAt`) at the H(0) tree part `P17.treePartH`.
import Lvm6NodeSplitOpen
import Lvm6NodeQH
import Lvm6QLinkP17H
import Lvm6HeadH

/-!
# The stream-lane split of the H(0) child (Δ6)

`sched6H P17H` is `sched6 P17` with the tree part `P17.treePartH`, so its plan `planOfH P17H`, its transcript
`accOfH P17H` and its lanes `partLaneH` are the template's (`Lvm6.Node.SplitAt`) at `tp = P17.treePartH`, each by
`rfl`. The template takes three facts on `tp`: the plan walk ends well (`planOfH_P17H.1`), the stream is well formed
(`streamOkP17H`), and `tp` is plain (**`plainH`**, one table by the kernel). From them:

* **`split_accH`** (`hsplit`): `(accOfH P17H π tr).map (NV.val π)).reverse` is the six H(0) segments.
* **`split6H`** (items (3)): the tree, sponge and typed segments match the H(0) circuit's slots
  `layItems (treeItemsH 18) aTreeH`, `layItems (spItemsB 12 ++ linkItems 12) aSpH`, `layItems tyItems aTyH`.
* **`hc6H`** (item (2)): the commitment phase returns on its segment.
* **`ring_slotsH`**, **`rowsF_segOH`**, **`open_slots_rowH`**: the ring and opening slot facts at `aRingH`,
  `rowLayOH`, and `RowsF FDep [] (segOH ws)`.

Left for later: `dec_of_splitH` (on `dec_of_runsH`), `rowLayO_physicalH` and `rowLayO_fixedH` (on the H(0) word
map). This module imports no leader-instance module (`tools/closure_gate.py --root Lvm6NodeSplitH`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

/-! ## The H(0) objects are the template's at `P17.treePartH` -/

theorem levsH : P17H.levs = P17.levs := rfl
theorem ns0H : ns0 P17H = ns0 P17 := rfl
theorem lvOfH : lvOf P17H = lvOf P17 := rfl
theorem commitPartH : P17H.commitPart = P17.commitPart := rfl
theorem treePartHH : P17H.treePartH = P17.treePartH := rfl
theorem spongePartH : P17H.spongePart = P17.spongePart := rfl
theorem sched6H_eq : sched6H P17H = SplitAt.schedAt P17.treePartH := rfl
theorem itsOfH_eq : itsOfH P17H = SplitAt.itsAt P17.treePartH := rfl
theorem planOfH_eq : planOfH P17H = SplitAt.planAt P17.treePartH := rfl
theorem accOfH_eq (π : ByteArray) (tr : Trace) : accOfH P17H π tr = SplitAt.accAt P17.treePartH π tr := by
  unfold accOfH SplitAt.accAt; rw [sched6H_eq, levsH, ns0H]
theorem partLaneH_eq (pre : List V.Item) : partLaneH pre = SplitAt.partLaneAt P17.treePartH pre := rfl
theorem treeItemsH_eq : treeItemsH 18 = P17.treePartH := rfl
theorem aTreeH_at : aTreeH = SplitAt.partLaneAt P17.treePartH P17.commitPart := rfl
theorem aSpH_at : aSpH = SplitAt.partLaneAt P17.treePartH (SplitAt.preS P17.treePartH) := by
  unfold aSpH; rw [commitPartH, treePartHH]; exact partLaneH_eq _
theorem aTyH_at : aTyH = SplitAt.partLaneAt P17.treePartH (SplitAt.preY P17.treePartH) := by
  unfold aTyH; rw [commitPartH, treePartHH, spongePartH]; exact partLaneH_eq _

/-! ## The three facts on the H(0) tree part -/

/-- **The H(0) tree part is plain** (one table, by the kernel). -/
theorem plainH : P17.treePartH.all plainB = true := by
  decide +kernel

theorem plain_H : ∀ it ∈ P17.treePartH, plainB it = true := fun it h ↦ List.all_eq_true.mp plainH it h

theorem walkOK_H : walkOK (lvOf P17) (SplitAt.itsAt P17.treePartH) = true := planOfH_P17H.1

theorem streamOk_H : streamOkL6 (SplitAt.planAt P17.treePartH) = true := streamOkP17H

/-! ## The H(0) segments and lanes -/

/-- The H(0) state after the items `pre` (`stAt` on the H(0) child). -/
abbrev stAtH (ws : List Word) (pre : List V.Item) : AS := SplitAt.stAt P17.treePartH ws pre
/-- The items before the H(0) ring part. -/
abbrev preRH : List V.Item := SplitAt.preR P17.treePartH
/-- The items before the H(0) opening part. -/
abbrev preOH : List V.Item := SplitAt.preO P17.treePartH
/-- The H(0) commitment segment. -/
abbrev segCH (ws : List Word) : List V.Val := SplitAt.segC P17.treePartH ws
/-- The H(0) tree segment. -/
abbrev segTH (ws : List Word) : List V.Val := SplitAt.segT P17.treePartH ws
/-- The H(0) sponge segment. -/
abbrev segSH (ws : List Word) : List V.Val := SplitAt.segS P17.treePartH ws
/-- The H(0) typed segment. -/
abbrev segYH (ws : List Word) : List V.Val := SplitAt.segY P17.treePartH ws
/-- The H(0) ring segment. -/
abbrev segRH (ws : List Word) : List V.Val := SplitAt.segR P17.treePartH ws
/-- The H(0) opening segment. -/
abbrev segOH (ws : List Word) : List V.Val := SplitAt.segO P17.treePartH ws
/-- The H(0) ring part's first lane. -/
abbrev aRingH : ℕ := SplitAt.aRingAt P17.treePartH
/-- The H(0) opening's lanes. -/
abbrev aOH (j : ℕ) : ℕ := SplitAt.aOAt P17.treePartH j
/-- The H(0) opening's slots. -/
abbrev layOH : List QC.OEv := SplitAt.layOAt P17.treePartH
/-- The H(0) opening's row slots. -/
abbrev rowLayOH : List QC.OEv := SplitAt.rowLayOAt P17.treePartH

/-! ## The H(0) instances -/

/-- **`hsplit` at H(0)**: the H(0) transcript's values are the six H(0) segments. -/
theorem split_accH (ws : List Word) :
    ((accOfH P17H (reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)) (decode6 (planOfH P17H) ws)).map
        (V.NV.val (reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)))).reverse =
      segCH ws ++ (segTH ws ++ (segSH ws ++ (segYH ws ++ (segRH ws ++ segOH ws)))) := by
  rw [accOfH_eq, planOfH_eq]
  exact SplitAt.split_acc P17.treePartH ws

section H

variable {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws)

include hw hM hpow in
/-- **Items (3) at H(0)**: the tree, sponge and typed segments match the H(0) circuit's slots, and the simulation
reaches the ring part. -/
theorem split6H :
    (PowLay M (layItems (treeItemsH 18) aTreeH) ∧ NoRows (segTH ws) ∧
      EvMatch M (layItems (treeItemsH 18) aTreeH) ((segTH ws).map toEv)) ∧
    (PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH) ∧ NoRows (segSH ws) ∧
      EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH) ((segSH ws).map toEv)) ∧
    (PowLay M (layItems Lvm6.QD.tyItems aTyH) ∧ NoRows (segYH ws) ∧
      EvMatch M (layItems Lvm6.QD.tyItems aTyH) ((segYH ws).map toEv)) ∧
    ∃ w, Inv (planOfH P17H) ws (lvOf P17H) w (stAtH ws preRH) (its17 (P17.ringPart ++ P17.openPart)) ∧
      laneW (planOfH P17H) w = partLaneH preRH := by
  rw [treeItemsH_eq, aTreeH_at, aSpH_at, aTyH_at, partLaneH_eq, planOfH_eq, lvOfH]
  rw [planOfH_eq] at hw hpow
  exact SplitAt.split6 walkOK_H streamOk_H plain_H hw hM hpow

include hw hM hpow in
/-- **Item (2) at H(0)**: the commitment phase returns on its segment. -/
theorem hc6H : ∃ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) := by
  rw [planOfH_eq] at hw hpow
  exact SplitAt.hc6 walkOK_H streamOk_H hw hM hpow

include hw hM hpow in
/-- **The H(0) ring segment's slot facts** (at `aRingH`). -/
theorem ring_slotsH : QC.PowLayO M (QC.layRing6 P17.gRing aRingH) ∧ NoRows (segRH ws) ∧
    QC.OEvMatch M (QC.layRing6 P17.gRing aRingH) ((segRH ws).map toEv) := by
  rw [planOfH_eq] at hw hpow
  exact SplitAt.ring_slots walkOK_H streamOk_H plain_H hw hM hpow

include hw hM hpow in
/-- **The H(0) opening's slot facts** (at `rowLayOH`). -/
theorem open_slots_rowH : QC.PowLayO M rowLayOH ∧ QC.OEvMatch M rowLayOH ((segOH ws).map toEv) := by
  rw [planOfH_eq] at hw hpow
  exact SplitAt.open_slots_row walkOK_H streamOk_H plain_H hw hM hpow

end H

/-- **`RowsF` of the H(0) openings**: V1's opening values carry `FDep` of the values before them. -/
theorem rowsF_segOH (ws : List Word) : RowsF FDep [] (segOH ws) := SplitAt.rowsF_segO plain_H ws

end Lvm6.Node.Split
