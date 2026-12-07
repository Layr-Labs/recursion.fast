-- New for H6 (shape B): the WHIR ladder at `P17B` (the generic four-level `ladAt4` of `Lvm6WhirProgH`): level 0
-- folds 5 at height 22 (`κ = 18`), levels 1–3 are `P17H`'s. Decided rows, the ladder `ladB` and `ladB_ok`.
import Lvm6WhirProgH
import Lvm6FormatP17B

/-!
# The WHIR ladder of shape B

* **`rowsOK4_P17B : Whir.RowsOK4 P17B Params17B.levels`** (decided);
* `midRow_P17B`, `finRow_P17B`: the rows (level 0: `ko = 17`, `ℓ = 5`, `h = 22`, next `κ' = 14`, `ℓ' = 4`, `h' = 21`,
  54 openings from 11 draws, query grind 22, next agreement `191,450 − 4`; levels 1–2 and the final row `P17H`'s);
* **`ladB`**, **`ladB_ok : LadOK chalE2 εW ladB (1,060,195 − 5)`**.

Level 0's lane values are read by `Lvm6.Whir.laneVal true` from 64-word rows (`levsB`: the committed level-0 row is
`replicate 46 0 ++ row`, as at `P17`), so the ladder is the generic one with no change to the WHIR layer.
-/

set_option autoImplicit false

namespace Lvm6

/-- **The rows of `P17B` hold** (fold grind 10, OOD grind 18; level 0 folds 5; the final level 3 has no next list). -/
theorem rowsOK4_P17B : Whir.RowsOK4 P17B Params17B.levels :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **The rows of `P17B`**: level 0 is new (`κ = 18`, fold 5, height 22, 54 openings at grind 22); levels 1–2
are `P17H`'s rows. -/
theorem midRow_P17B : (List.range 3).map (Whir.midRow P17B Params17B.levels) =
    [⟨0, 17, 5, 23, 14, 4, 21, 8, 43, 5, 22, 191450 - 4, 18⟩, ⟨1, 13, 4, 21, 10, 4, 20, 5, 31, 6, 22, 35745 - 4, 18⟩,
      ⟨2, 9, 4, 20, 6, 4, 19, 3, 22, 6, 21, 7261 - 4, 18⟩] := by
  decide +kernel

theorem finRow_P17B : Whir.finRow P17B 3 = ⟨6, 4, 19, 2, 18, 6, 18⟩ := by decide +kernel

/-- The ladder at `P17B`. -/
noncomputable def ladB : Whir.Lad LeanVM.Parameters.E2 Whir.WtE (2 ^ (P17B.lvl 0).ht) (P17B.lvl 0).fold :=
  Whir.ladAt4 P17B Params17B.levels rowsOK4_P17B

/-- **The ladder's hypotheses at `P17B`**: from level 0's start agreement `A_end − ℓ₀ = 1,060,195 − 5`. -/
theorem ladB_ok :
    Whir.LadOK Whir.chalE2 Whir.εW ladB ((Whir.lvOf Params17B.levels 0).2.2.2.1 - (P17B.lvl 0).fold) :=
  Whir.ladAt4_ok (by decide +kernel) rowsOK4_P17B

end Lvm6
