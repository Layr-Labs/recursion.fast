import SmallCapsResourceSegSize

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

private theorem size_layeredOut_aux (rFlag : Nat) (r e t ls lc ro lo : XIR)
    (h₀ : sizeIR r = 3) (h₁ : sizeIR e ≤ 5) (h₂ : sizeIR t ≤ 100) (h₃ : sizeIR ls ≤ 12000)
    (h_lc : sizeIR lc ≤ 120000) (h₄ : sizeIR ro ≤ 1000) (h₅ : sizeIR lo ≤ 1000) :
    sizeIR (.seq r (.ite rFlag (.seq e (.seq t (.seq ls (.seq lc ro)))) lo)) ≤ 145000 := by
  simp only [sizeIR_seq]
  change sizeIR r + (sizeIR e + (sizeIR t + (sizeIR ls + (sizeIR lc + sizeIR ro + 1) + 1) + 1) + 1 + sizeIR lo + 1) + 1 ≤ 145000
  omega

theorem size_layeredOut : sizeIR layeredOut ≤ 145000 := by
  have h₀ : sizeIR (readAt rB6 6) = 3 := rfl
  have h₁ : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h₂ : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h₃ : sizeIR (leafStmtIR 8 7) ≤ 12000 := by rw [sizeIR_leafStmtIR]; decide
  have h₄ : sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) ≤ 1000 := by decide
  have h₅ : sizeIR (leafOutIR nD treeColB6 treeStride6) ≤ 1000 := by decide
  exact size_layeredOut_aux _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃ size_emitLeft h₄ h₅

theorem sizeIR_ite (r : Nat) (p q : XIR) : sizeIR (.ite r p q) = sizeIR p+sizeIR q+1 := rfl

theorem sizeIR_check : sizeIR checkFallbackSize = 5 := rfl

attribute [local irreducible] sizeIR descentBody compactFront fallbackFront layeredOut

end Multiproof.SmallCaps
