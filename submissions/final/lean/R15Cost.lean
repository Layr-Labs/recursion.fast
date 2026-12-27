-- Direct closed-program check using ArthurOstapenko #229's XIR checker.
import R15Static
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm6.Subfield32.Static

theorem checked_descent :
    wellFormed descent = true ∧ fixed descent = true ∧
    Lvm6.FD.hasOutF descent = false ∧ cost descent 0 = 3786051809064 ∧
    sizeIR descent = 164581 := by decide +kernel

theorem part_descent : PartOk descent 3786051809064 where
  wf := (wellFormed_iff _).mp checked_descent.1
  noLoopT := (fixed_iff _).mp checked_descent.2.1
  outs t := outs_zero _ t checked_descent.2.2.1
  cost t := le_of_eq ((cost_fixed _ t ((fixed_iff _).mp checked_descent.2.1)).trans
      checked_descent.2.2.2.1)

theorem sizes : sizeIR frontIR24 = 56068 ∧ sizeIR outIR24 = 23394 := by decide +kernel

theorem sizeH : sizeIR decodeH = 244045 := by
  rw [decodeH, sizeIR_seq, sizeIR_seq, sizes.1, sizes.2, checked_descent.2.2.2.2]

theorem residual (terminal : XIR) :
    sizeIR decodeH + sizeIR (.blk []) + sizeIR terminal ≤ 2^20 - 512 ↔
    sizeIR terminal ≤ 804018 := by
  rw [sizeH, show sizeIR (.blk []) = 1 from rfl]
  omega

#print axioms checked_descent
#print axioms part_descent
#print axioms sizeH
#print axioms residual
end Lvm6.X.Wide
