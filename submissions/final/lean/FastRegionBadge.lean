import FastRegion
import Subfield32Badge
set_option autoImplicit false
namespace Lvm6.Subfield32.Compact
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB

def VSBregion : Lvm.T.SProg := fun vk c π =>
  if flagB = true then
    if π.size ∈ Lvm6.CompactB.sizesBC then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) Lvm6.V.FastRegion.ty pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

theorem VSBregion_eq : VSBregion = VSBcompact := by
  unfold VSBregion VSBcompact VSBcompactRaw
  rw [Lvm6.V.FastRegion.ty_eq]
  rfl

end Lvm6.Subfield32.Compact
