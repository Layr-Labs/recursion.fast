import SmallCapsResourceSegSize

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem size_layeredOut : sizeIR layeredOut ≤ 145000 := by
  have h := size_emitLeft
  simp only [layeredOut, layeredNodeOut, sizeIR_seq]
  change sizeIR (readAt rB6 6) +
    (sizeIR (emit6IR (toWord 1)) + (sizeIR (tcp6IR 12 4) + (sizeIR (leafStmtIR 8 7) +
      (sizeIR emitLeftChild + sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) + 1) + 1) + 1) + 1 +
      sizeIR (leafOutIR nD treeColB6 treeStride6) + 1) + 1 ≤ 145000
  have h₀ : sizeIR (readAt rB6 6) = 3 := rfl
  have h₁ : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h₂ : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h₃ : sizeIR (leafStmtIR 8 7) ≤ 12000 := by rw [sizeIR_leafStmtIR]; decide
  have h₄ : sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) ≤ 1000 := by decide
  have h₅ : sizeIR (leafOutIR nD treeColB6 treeStride6) ≤ 1000 := by decide
  omega

theorem sizeIR_ite (r : Nat) (p q : XIR) : sizeIR (.ite r p q) = sizeIR p+sizeIR q+1 := rfl

theorem sizeIR_check : sizeIR checkFallbackSize = 5 := rfl

attribute [local irreducible] sizeIR descentBody compactFront fallbackFront layeredOut

end Multiproof.SmallCaps
