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

/-- Concrete admissions for this ladder. The generic `MidRow.Ok` checks the actual
next level's OOD grind, so we need not require every OOD grind to be 18. -/
structure BAdmission : Prop where
  h0 : (Whir.midRow P17B Params17B.levels 0).Ok Params17B.levels
  h1 : (Whir.midRow P17B Params17B.levels 1).Ok Params17B.levels
  h2 : (Whir.midRow P17B Params17B.levels 2).Ok Params17B.levels
  hf : Whir.FinRowI.Ok Params17B.levels 3 (Whir.finRow P17B 3)

theorem rowsOK4_P17B : BAdmission :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The rows of `P17B`**: heights `23, 22, 21, 20`, caps `6, 5, 5, 5`, queries `43, 28, 20, 17`. -/
theorem midRow_P17B : (List.range 3).map (Whir.midRow P17B Params17B.levels) =
    [⟨0, 17, 5, 23, 14, 4, 22, 8, 43, 5, 22, 273850 - 4, 19⟩, ⟨1, 13, 4, 22, 10, 4, 21, 5, 28, 5, 18, 51068 - 4, 19⟩,
      ⟨2, 9, 4, 21, 6, 4, 20, 3, 20, 6, 21, 10381 - 4, 19⟩] := by
  decide +kernel

theorem finRow_P17B : Whir.finRow P17B 3 = ⟨6, 4, 20, 2, 17, 6, 15⟩ := by decide +kernel

/-- Level 3 (final) at `P17B`. -/
noncomputable def finB : Whir.FinLv LeanVM.Parameters.E2 Whir.WtE (2 ^ 20) 4 :=
  Whir.finAt4 P17B Params17B.levels rowsOK4_P17B.hf

/-- Level 2 at `P17B`. -/
noncomputable def midB2 : Whir.MidLv LeanVM.Parameters.E2 Whir.WtE (2 ^ 21) 4 (2 ^ 20) 4 :=
  Whir.midAt P17B Params17B.levels 2 rowsOK4_P17B.h2

/-- Level 1 at `P17B`. -/
noncomputable def midB1 : Whir.MidLv LeanVM.Parameters.E2 Whir.WtE (2 ^ 22) 4 (2 ^ 21) 4 :=
  Whir.midAt P17B Params17B.levels 1 rowsOK4_P17B.h1

/-- Level 0 at `P17B`. -/
noncomputable def midB0L : Whir.MidLv LeanVM.Parameters.E2 Whir.WtE (2 ^ 23) 5 (2 ^ 22) 4 :=
  Whir.midAt P17B Params17B.levels 0 rowsOK4_P17B.h0

theorem midB0L_eq : midB0L = Whir.midEOf 19 Params17B.levels 0 17 5 23 14 4 22 8 43 5 22 (273850 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl
theorem midB1_eq : midB1 = Whir.midEOf 19 Params17B.levels 1 13 4 22 10 4 21 5 28 5 18 (51068 - 4) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl
theorem midB2_eq : midB2 = Whir.midEOf 19 Params17B.levels 2 9 4 21 6 4 20 3 20 6 21 (10381 - 4) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl
theorem finB_eq : finB = Whir.finEOfI Params17B.levels 3 6 4 20 2 17 6 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- The ladder at `P17B`. -/
noncomputable def ladB : Whir.Lad LeanVM.Parameters.E2 Whir.WtE (2 ^ (P17B.lvl 0).ht) (P17B.lvl 0).fold :=
  .mid midB0L (.mid midB1 (.mid midB2 (.fin finB)))

/-- **The ladder's hypotheses at `P17B`**: from level 0's start agreement `A_end − ℓ₀ = 1,060,195 − 5`. -/
theorem ladB_ok :
    Whir.LadOK Whir.chalE2 Whir.εW ladB ((Whir.lvOf Params17B.levels 0).2.2.2.1 - (P17B.lvl 0).fold) :=
  ⟨Whir.midOK_At (by decide +kernel) 0 rowsOK4_P17B.h0,
    Whir.midOK_At (by decide +kernel) 1 rowsOK4_P17B.h1,
    Whir.midOK_At (by decide +kernel) 2 rowsOK4_P17B.h2,
    Whir.finOK_At4 (by decide +kernel) rowsOK4_P17B.hf⟩

end Lvm6
