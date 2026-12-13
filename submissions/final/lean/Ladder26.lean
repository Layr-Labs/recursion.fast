import Binding26
import Subfield32Ladder
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000
namespace Lvm6.Subfield32.Deployed.B26
open Lvm6 Lvm6.Whir Lvm6.Params17BS
theorem wideChecks : (List.range 3).all (fun i ↦ levelCheckB _root_.Wide.Ladder.levels i ([800,3583,3584].getD i 0) &&
    admitsT ([800,3583,3584].getD i 0) (foldT.getD i 0)) = true := by decide +kernel

noncomputable def finB : Lvm6.Whir.FinLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 5 :=
  Lvm6.Subfield32.Deployed.finEOfIS 4503599627370496 762097599308 3584 _root_.Wide.Ladder.levels 2 8 5 22 2 15 5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 1 of the slack ladder**: index 1, `ko = 12`, 4 fold rounds, `2^23` positions, next `κ' = 8` (5 rounds) on
`2^22`, `kq = 4`, 21 openings of 5 positions a draw, start agreement of level 2 `A' = 34,856 − 5`, fold threshold
`foldT[1]` at need `3,583`, pair-OOD group of grind 0 (`2^64`), query threshold `queryT[1]`. -/
noncomputable def midB1 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 4 (2 ^ 22) 5 :=
  Lvm6.Subfield32.Deployed.midEOfWS 4504856562795383 (2 ^ 64) 1444862541848 3583 64 _root_.Wide.Ladder.levels 1 12 4 23 8 5 22 4 21 5
    (34856 - 5) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Height 26, 24 openings in six draws and a first fold budget of 800. -/
noncomputable def midB0L : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 (2 ^ 23) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 4503599627370496 (2 ^ 64) 5269947945457 800 32 _root_.Wide.Ladder.levels 0 16 6 26 13 4 23 5 24 4
    (265715 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **The slack ladder at `_root_.Wide.P17Bwide`**. -/
noncomputable def ladB : Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 :=
  .mid midB0L (.mid midB1 (.fin finB))

/-- The ladder's literals are the slack ledger's: thresholds, needs, ends, queries, and `_root_.Wide.P17Bwide`'s heights and folds. -/
theorem ladB_ok : Lvm6.Whir.LadOKS Lvm6.Whir.εW ladB (3100005 - 6) := by
  have hc := wideChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 0 16 6 26 13 4 23 5 24 4 (265715 - 4) true
      _ _ _ _ _ _ _ _ _ hc0 ha0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 64 1 12 4 23 8 5 22 4 21 5 (34856 - 5) false
      _ _ _ _ _ _ _ _ _ hc1 ha1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKS_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2 8 5 22 2 15 5 _ _ _ _ _ _ _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lvm6.Subfield32.Deployed.B26
