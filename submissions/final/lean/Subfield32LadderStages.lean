import Subfield32Ladder

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
noncomputable def finB : FinLv LeanVM.Parameters.E2 WtE (2 ^ 21) 5 :=
  finAt3 P17B Params17B.levels Lvm6.rowsOK3_P17B.hf

/-- Level 1 at `P17B`. -/
noncomputable def midB1 : MidLv LeanVM.Parameters.E2 WtE (2 ^ 22) 4 (2 ^ 21) 5 :=
  midAtW P17B Params17B.levels 1 Lvm6.rowsOK3_P17B.h1

/-- Level 0 at `P17B`. -/
noncomputable def midB0L : MidLv LeanVM.Parameters.E2 WtE (2 ^ 23) 6 (2 ^ 22) 4 :=
  midAtW P17B Params17B.levels 0 Lvm6.rowsOK3_P17B.h0

theorem midB0L_eq : midB0L = midEOfW 21 32 Params17B.levels 0 16 6 23 13 4 22 6 35 5 24 (189758 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl

theorem midB1_eq : midB1 = midEOfW 22 64 Params17B.levels 1 12 4 22 8 5 21 4 23 5 26 (24777 - 5) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl

theorem finB_eq : finB = finEOfIG 12 Params17B.levels 2 8 5 21 2 16 6 27 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

end Lvm6.Subfield32.Deployed
