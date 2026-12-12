import G3C24Extract
import Lvm6UnionBExt

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.V.T24N

theorem competitionFuel24 : fuel24 = XB.fuel6B := rfl

theorem computes_declared24 (inst : V.T24.Inst24) :
    Computes (extX24 XB.mem6B) (EX24 XB.mem6B inst) XB.fuel6B :=
  computes24 XB.mem6B (by decide) (by decide) inst

theorem extEq6_declared24 {VS : SProg} {i : Hdr → Ty.TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    ExtEq6 (EX24 XB.mem6B (instOfTy24 i)) (childCertificate24 hn vk) :=
  extEq6_24 XB.mem6B (by decide) hn vk

theorem extEqD_declared24 {VS : SProg} {i : Hdr → Ty.TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    ExtEqD (EX24 XB.mem6B (instOfTy24 i)) (childCertificate24 hn vk) :=
  (extEq6_declared24 hn vk).toD

#print axioms computes_declared24
#print axioms extEq6_declared24
#print axioms extEqD_declared24
#print axioms Lvm6.V.T24N.childCertificate24
#print axioms Lvm6.V.T24N.childCertificate24_budget

end Lvm6.X
