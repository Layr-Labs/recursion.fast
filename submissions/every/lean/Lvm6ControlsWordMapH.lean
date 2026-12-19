-- New for every H(0) (Δ6 step 3/5, route D): controls of `SmallCapsWordMapH`, `SmallCapsEventsH` and
-- `Lvm6NodeSplitOpenH`.
import Lvm6NodeSplitOpenH

/-!
# Controls of the H(0) word map and the H(0) opening's slot facts

The witness word is **15,975** = `groupBaseH o0H + rowStride o0H` (row 1, slot 0 of the first H(0) opening): the
H(0) map sends it to 15,780 = `groupBaseH o0H + 32` (its layer-major place); the leader's group starts at 16,668,
so the leader's map fixes it.

* `groupBaseH`: positive `groupBaseH_o0H`, `groupBaseH_o12H` (and `groupBaseH_correct`); negative
  `groupBaseH_ne_leader` (the −920 shift) and `groupBase_leader_onH` (the leader's lanes are not the H(0)
  plan's).
* `groupContainsH`, `mapGroupWordH`, `physicalWordH`: positive `groupContainsH_witness`, `mapGroupWordH_witness`,
  `physicalWordH_witness`; negative `groupContains_leader_witness`, `mapGroupWord_leader_witness`,
  `physicalWordH_ne_leader`.
* `outsideOpeningsH`, `outsideOffsetH`, `outsideOffsetsAgreeH`: positive `outsideOpeningsH_before` and
  `outsideOffsetsCheckedH`; negative `outsideOpeningsH_first` (the first H(0) opening entry is inside) and
  `outsideOffsetH_differ`.
* `canonicalWordsH`, `logicalMemH`: positive `canonicalWordsH_witness`, `logicalMemH_witness`; negative
  `canonicalWordsH_ne_leader`, `logicalMemH_ne_leader`.
* `fixedEventH`, `fixedOpeningH`, `layerSlotH`: positive `fixedEventH_base`, `fixedOpeningH_cap`,
  `layerSlotH_witness` (and `rowLayO_physicalH`, `rowLayO_fixedH`); negative `fixedEventH_witness`
  (and `fixedEvent_leader_witness`, the leader's check passes there), `layerSlotH_ne_leader`,
  `rowLayOH_leader_map` (the leader's word map on the H(0) rows is not `layOH`).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.Q Lvm6.QC Multiproof.Plan

/-- **Positive** (`groupBaseH`): the first H(0) opening's group starts at lane 15,748. -/
theorem groupBaseH_o0H : groupBaseH o0H = 15748 := by decide

/-- **Positive** (`groupBaseH`): the second and third H(0) openings' groups start at lanes 32,905 and 43,955. -/
theorem groupBaseH_o12H : groupBaseH o1H = 32905 ∧ groupBaseH o2H = 43955 := by decide

/-- **Negative** (`groupBaseH`): it is not the leader's first group lane (16,668); the shift is 920. -/
theorem groupBaseH_ne_leader : groupBaseH o0H ≠ groupBase o0 ∧ groupBase o0 - groupBaseH o0H = 920 := by
  decide

/-- **Negative** (`groupBase` in the H(0) slot): the leader's lane function misses the H(0) plan's first opening. -/
theorem groupBase_leader_onH : eLane6 planP17H o0H.i0 ≠ groupBase o0H := by
  decide +kernel

/-- **Positive** (`groupContainsH`): the witness word lies in the first H(0) group. -/
theorem groupContainsH_witness : groupContainsH o0H 15975 := by decide

/-- **Negative** (`groupContains`): the leader's group test on the first H(0) opening misses it. -/
theorem groupContains_leader_witness : ¬ groupContains o0H 15975 := by decide

/-- **Positive** (`mapGroupWordH`): row 1, slot 0 goes to the group's leaf block, word 32. -/
theorem mapGroupWordH_witness : mapGroupWordH o0H 15975 = 15780 := by decide

/-- **Negative** (`mapGroupWord`): the leader's group map does not. -/
theorem mapGroupWord_leader_witness : mapGroupWord o0H 15975 ≠ 15780 := by decide

/-- **Positive** (`physicalWordH`): the witness word moves to 15,780. -/
theorem physicalWordH_witness : physicalWordH 15975 = 15780 := by decide

/-- **Negative** (`physicalWordH`): the leader's word map fixes it. -/
theorem physicalWordH_ne_leader : physicalWord 15975 = 15975 ∧ physicalWordH 15975 ≠ physicalWord 15975 := by
  decide

/-- **Positive** (`outsideOpeningsH`): the entry before the first H(0) opening is outside. -/
theorem outsideOpeningsH_before : outsideOpeningsH 945 = true := by decide

/-- **Negative** (`outsideOpeningsH`): the first H(0) opening entry is inside (the leader's opening starts at
992, so the leader's test says outside). -/
theorem outsideOpeningsH_first : outsideOpeningsH 946 = false ∧ outsideOpenings 946 = true := by decide

/-- **Negative** (`outsideOffsetH`): an outside index with differing offsets fails. -/
theorem outsideOffsetH_differ : outsideOffsetH (945, 1, 2) = false := by decide

/-- The witness stream: 15,975 zero words, then a one. -/
def wsW : List Word := List.replicate 15975 0 ++ [1]

/-- **Positive** (`canonicalWordsH`): logical word 15,975 is physical word 15,780 (a zero). -/
theorem canonicalWordsH_witness : (canonicalWordsH wsW).getD 15975 0 = 0 := by
  rw [canonicalWordsH_at _ (by decide +kernel), physicalWordH_witness]
  decide +kernel

/-- **Negative** (`canonicalWordsH`): the leader's map reads physical word 15,975 (the one). -/
theorem canonicalWordsH_ne_leader : canonicalWordsH ≠ canonicalWords := by
  intro h
  have e : (canonicalWordsH wsW).getD 15975 0 = (canonicalWords wsW).getD 15975 0 := by rw [h]
  rw [canonicalWordsH_witness, canonicalWords_at _ (by decide +kernel), physicalWordH_ne_leader.1] at e
  revert e
  decide +kernel

/-- **Positive** (`logicalMemH`): logical lane 15,975 reads physical lane 15,780. -/
theorem logicalMemH_witness (M : Lvm.Loop.Mem) : (logicalMemH M).k 15975 = M.k 15780 :=
  congrArg M.k physicalWordH_witness

/-- **Negative** (`logicalMemH`): it is not the leader's logical memory. -/
theorem logicalMemH_ne_leader : logicalMemH ≠ logicalMem := by
  intro h
  let M : Lvm.Loop.Mem := ⟨fun n => if n = 15780 then 1 else 0, fun _ => 0⟩
  have e : (logicalMemH M).k 15975 = (logicalMem M).k 15975 := by rw [h]
  rw [logicalMemH_witness] at e
  change M.k 15780 = M.k (physicalWord 15975) at e
  rw [physicalWordH_ne_leader.1] at e
  revert e
  decide

/-- **Positive** (`fixedEventH`): the first group word is its own physical word. -/
theorem fixedEventH_base : fixedEventH (.k 15748) = true := by decide

/-- **Negative** (`fixedEventH`): a base slot at the witness word is not fixed at H(0)... -/
theorem fixedEventH_witness : fixedEventH (.k 15975) = false := by decide

/-- ...though the leader's check passes there. -/
theorem fixedEvent_leader_witness : fixedEvent (.k 15975) = true := by decide

/-- **Positive** (`fixedOpeningH`): caps pass; a phase slot is `fixedEventH`. -/
theorem fixedOpeningH_cap : fixedOpeningH (.c 1 2) = true ∧ fixedOpeningH (.b (.k 15975)) = false := by decide

/-- **Positive** (`layerSlotH`): an opening row's words go through `physicalWordH`. -/
theorem layerSlotH_witness : layerSlotH (.o [[some 15975, none]]) = .o [[some 15780, none]] := by decide

/-- **Negative** (`layerSlotH`): the leader's `layerSlot` keeps the witness word. -/
theorem layerSlotH_ne_leader : layerSlotH (.o [[some 15975]]) ≠ layerSlot (.o [[some 15975]]) := by decide

end Multiproof.SmallCaps

namespace Lvm6.Node.Split

open Multiproof.SmallCaps

set_option maxRecDepth 25000 in
/-- **Negative** (`rowLayO_physicalH`): the leader's word map on the H(0) opening's rows does not give `layOH`. -/
theorem rowLayOH_leader_map : rowLayOH.map layerSlot ≠ layOH := by
  decide +kernel

end Lvm6.Node.Split
