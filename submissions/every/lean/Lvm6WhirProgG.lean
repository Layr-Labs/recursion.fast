-- New for P17F (LEAN stream, milestone 3 (d)); H3: retargeted to the final shape `P17H` (four levels): the opening
-- ladder `ladAt4` of `Lvm6WhirProgH` at `P17H`'s rows (fold grind 10, OOD grind 18: `rowsOK4_P17H`). The names keep
-- their `G` (`ladG`, `whirPG`, `whirSpecG`) so the union modules read them unchanged.
import Lvm6WhirProgH

/-!
# The opening at the final shape `P17H`

* `finG`, `midG0` … `midG2`, **`ladG = ladAt4 P17H Params17H.levels rowsOK4_P17H`**: positions `2^22 … 2^19`,
  `t = 54, 31, 22, 18`; the final level (3) sends the 6-variable residual in the clear. **`ladG_ok`**.
* `midG0_eq` … `finG_eq`: the levels as literal `midEOf`/`finEOfI` applications (`midRow_P17H`, `finRow_P17H`).
* **`whirPG cl`**, **`whirSpecG`**: the opening program and its rejection from the descent invariant at
  `1,060,192`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

/-- Level 3 (final) at `P17H` (H3: the final shape is `P17H`, four levels; the names keep `G`). -/
noncomputable def finG : FinLv E2 WtE (2 ^ 19) 4 := finAt4 P17H Lvm6.Params17H.levels rowsOK4_P17H.hf

/-- Level 2 at `P17H`. -/
noncomputable def midG2 : MidLv E2 WtE (2 ^ 20) 4 (2 ^ 19) 4 :=
  midAt P17H Lvm6.Params17H.levels 2 rowsOK4_P17H.h2

/-- Level 1 at `P17H`. -/
noncomputable def midG1 : MidLv E2 WtE (2 ^ 21) 4 (2 ^ 20) 4 :=
  midAt P17H Lvm6.Params17H.levels 1 rowsOK4_P17H.h1

/-- Level 0 at `P17H`. -/
noncomputable def midG0 : MidLv E2 WtE (2 ^ 22) 6 (2 ^ 21) 4 :=
  midAt P17H Lvm6.Params17H.levels 0 rowsOK4_P17H.h0

/-- **The final shape's ladder** (`P17H`). -/
noncomputable def ladG : Lad E2 WtE (2 ^ 22) 6 :=
  .mid midG0 (.mid midG1 (.mid midG2 (.fin finG)))

theorem ladG_eq_ladAt : ladG = ladAt4 P17H Lvm6.Params17H.levels rowsOK4_P17H := rfl

/-- **The ladder's hypotheses hold at `P17H`**, from level 0's start agreement `Aend₀ − 6 = 1,060,192`. -/
theorem ladG_ok : LadOK chalE2 εW ladG (1060198 - 6) :=
  ladAt4_ok roundsCheck_P17H rowsOK4_P17H

theorem ladG_i : ladG.i = 0 := rfl
theorem ladG_dom : ladG.dom = domE 22 (by norm_num) := rfl
theorem ladG_d : ladG.d = 2 ^ 18 - 1 + 6 := rfl
theorem ladG_word : ladG.word = wordE true 0 (0 + 6) 22 := rfl

theorem midG0_eq : midG0 = midEOf 18 Lvm6.Params17H.levels 0 17 6 22 14 4 21 10 54 5 22 (191450 - 4) true (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl
theorem midG1_eq : midG1 = midEOf 18 Lvm6.Params17H.levels 1 13 4 21 10 4 20 5 31 6 22 (35745 - 4) false (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl
theorem midG2_eq : midG2 = midEOf 18 Lvm6.Params17H.levels 2 9 4 20 6 4 19 3 22 6 21 (7261 - 4) false (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl
theorem finG_eq : finG = finEOfI Lvm6.Params17H.levels 3 6 4 19 2 18 6 18 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- **The final shape's opening program** of a batched claim (the same weight `w₀` as `P17`'s: `M = 24`). -/
noncomputable def whirPG (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladP chalE2 ladG (w₀ cl) cl.2

/-- **The final shape's opening rejects from the descent invariant** at level 0's start agreement. -/
noncomputable def whirSpecG (cl : (List E2 → E2) × E2)
    (hma : MA 24 (w₀ cl).2) :
    Spec (whirPG cl) (fun h ↦ (commits h).length = 1 ∧
      TViol (domE 22 (by norm_num)) (wordE true 0 (0 + 6) 22 (commits h)) (WtE.den (w₀ cl)) cl.2
        (1060198 - 6) (2 ^ 18 - 1 + 6) (fun _ ↦ True)) (fun b _ ↦ b = false) εW 0 0 :=
  ladSpec ladG (1060198 - 6) ladG_ok (w₀ cl) cl.2 ⟨rfl, hma⟩

end Lvm6.Whir
