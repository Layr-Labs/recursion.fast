import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 5500000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.X Lvm6.CompactB Lvm6.Subfield32.Static

theorem descent_checked :
    wellFormed (Desc.descB FDep) = true ∧ fixed (Desc.descB FDep) = true ∧
    Lvm6.FD.hasOutF (Desc.descB FDep) = false ∧ cost (Desc.descB FDep) 0 ≤ 263882790653593 ∧
    sizeIR (Desc.descB FDep) ≤ 340000 := by decide +kernel

theorem descent_part : PartOk (Desc.descB FDep) 263882790653593 where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1

theorem fill_part : PartOk fillIRBC 12646 := by
  have bound := partOk_cpsIR fillTabBC
  rw [fillTabBC_facts.2.2] at bound
  exact bound

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := ⟨fill_part.wf, descent_part.wf⟩
  noLoopT := ⟨fill_part.noLoopT, descent_part.noLoopT⟩
  outs t := by
    show outs fillIRBC t + outs (Desc.descB FDep) t = 0
    rw [fill_part.outs, descent_part.outs]
  cost t := by
    show cost fillIRBC t + cost (Desc.descB FDep) t + 1 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add (fill_part.cost t) (descent_part.cost t)) 1

end Lvm6.Subfield32
