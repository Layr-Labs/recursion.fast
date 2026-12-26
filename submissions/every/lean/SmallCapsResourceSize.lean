import SmallCapsResourceOutputSize

set_option autoImplicit false
set_option maxRecDepth 1500

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem assembly_size (p q f d o w parse check : XIR)
    (hp : sizeIR p ≤ 331800) (hq : sizeIR q ≤ 176300)
    (hf : sizeIR f ≤ 23146) (hd : sizeIR d ≤ 340000) (ho : sizeIR o ≤ 145000)
    (hw : sizeIR w ≤ 40) (hparse : sizeIR parse ≤ 40) (hc : sizeIR check ≤ 5) :
    7 + sizeIR (.seq parse (.ite rIsK
      (.seq check (.ite rB0 (.seq (.ite rIsSz p q) (.seq f (.seq d o))) (.blk []))) w)) + 1 ≤ progCap := by
  have emp : sizeIR (.blk []) = 1 := rfl
  simp only [sizeIR_seq,sizeIR_ite,emp,progCap]
  omega

theorem parse_size_bound : sizeIR (parseIR packedBytes) ≤ 40 := by decide
theorem witness_size_bound : sizeIR wIR ≤ 40 := by decide

attribute [local irreducible] toProg layeredFillTab fillTab recoverPacked recoverFallback layeredFront compactChain fallbackChain
attribute [local irreducible] sizeIR

theorem compactFront_bound : sizeIR compactFront ≤ 331800 := by
    have a := size_layeredFront (posL packedBytes) compactCapBase recoverPacked compactChain compact_chain
    have b := size_recoverPacked
    unfold compactFront
    omega

theorem fallbackFront_bound : sizeIR fallbackFront ≤ 176300 := by
    have a := size_layeredFront (posL answerFallbackBytes) capW6 recoverFallback fallbackChain fallback_chain
    unfold recoverFallback at a
    have s := size_recover fallbackSlots
    have b := sum_fallback_recovery
    unfold fallbackFront recoverFallback
    omega

theorem layeredFill_bound : sizeIR layeredFill ≤ 23146 := by
  have n : layeredFillTab.length = 1102 := by
    rw [layeredFillTab,List.length_map]
    exact fill_ok.2.2.2.2.2.2
  have f := sizeIR_cpsIR layeredFillTab
  rw [n] at f
  unfold layeredFill
  exact f

theorem descentBody_bound : sizeIR descentBody ≤ 340000 := by
  unfold descentBody
  exact sizeIR_desc_tight FDep

theorem toProg_size_bound (P : XIR) (h : 7 + sizeIR P + 1 ≤ progCap) :
    (toProg mem6 mpwX P).body.size ≤ progCap :=
  (body_size_toProg mem6 mpwX P).symm ▸ h

theorem layeredIR_eq (D : XIR) : layeredIR D =
    .seq (parseIR packedBytes) (.ite rIsK
      (.seq checkFallbackSize (.ite rB0
        (.seq (.ite rIsSz compactFront fallbackFront) (.seq layeredFill (.seq D layeredOut)))
        (.blk []))) wIR) := rfl

attribute [local irreducible] layeredIR layeredDec

theorem layeredIR_size : 7 + sizeIR (layeredIR descentBody) + 1 ≤ progCap := by
  rw [layeredIR_eq]
  exact assembly_size compactFront fallbackFront layeredFill descentBody layeredOut wIR (parseIR packedBytes)
    checkFallbackSize compactFront_bound fallbackFront_bound layeredFill_bound descentBody_bound
    size_layeredOut witness_size_bound parse_size_bound sizeIR_check.le

theorem layeredExt_size : (layeredExt descentBody).body.size ≤ progCap :=
  toProg_size_bound (layeredIR descentBody) layeredIR_size

end Multiproof.SmallCaps
