-- New for every H(0) (Δ5 C2): the circuit's unpacked H(0) tree input end and tree batch (the node gadgets of
-- `treeEnd6` on an H(0) claim and of `K.treeProgH`).
import Lvm6QKLayH
import Lvm6QKTree

set_option autoImplicit false

namespace Lvm6.QK.En

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6 (Item rep rnd)

/-- **The unpacked tree end on given weight factors** (`treeEndCore` after `wDataG`, 4 plain rounds):
`ta = eq(p₀…₅)`, `bc` the 25 lane weights. -/
def treeEndCoreW (κ q : ℕ) (claim : ClaimC) (z one : C2) (ta bc : List C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  cwG z ta bc cPbits >>= fun cwp ↦ cwG z ta bc cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 4 q v' >>= fun lv ↦
  treeTotG z one ta bc (slC 4 q) (claim.point.getD (κ - 1) z) lv.1 >>= fun tot ↦
  g2Add tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, claim.point.take (κ - 1) ++ lv.1 ++ [z], slC 4 q)

/-- **Positive** (`treeEndCoreW`): the leader's end is `wDataG` then `treeEndCoreW`. -/
theorem treeEndCore_eq_W (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    treeEndCore κ q claim pos β gate = (g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
      wDataG z one pos β >>= fun wd ↦ treeEndCoreW κ q claim z one wd.1 wd.2 gate) := rfl

/-- **The tree end on an H(0) claim** (`S3`'s `G`): `ta = eq(pHi)`, `bc = Y`. -/
def treeEndGH (κ q : ℕ) (claim : ClaimCH) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] claim.pHi >>= fun ta ↦
  treeEndCoreW κ q ⟨claim.value, claim.mu, claim.point, .first []⟩ z one ta claim.Y gate

end Lvm6.QK.En

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-- **The unpacked H(0) tree batch gadget** for `2^κ` rows, lanes from `a` (`S4`'s `G`). -/
def treeG6H (κ a : ℕ) (gate : Cell) : BM TreeOutC :=
  let q1 := layEnd (headItems κ) a
  let q2 := layEnd (P17H.layerNoRmfe κ ++ rep 23 (P17H.layerNoRmfeH κ)) q1
  treeHeadG κ a >>= fun hd ↦
  layers6GH κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate >>= fun cl ↦
  En.treeEndGH κ q2 cl gate >>= fun en ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩

end Lvm6.QK
