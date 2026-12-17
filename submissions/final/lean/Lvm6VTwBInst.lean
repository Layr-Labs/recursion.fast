-- Deployed two-circuit shape-B instance (`A3b`: Copy 0 = `P17` (`base6.Ti` / `phiFast6`),
-- Copy 1 = `Pure-Leaf_16` (`tiLeaf` / `phiFastLeaf`), zero `p_B`, zero `y_B`).
import Lvm6VTwBMA
import Lvm6VTwBClaims
import Lvm6PhBProg
import Lvm6VGuard6
import Lvm6VPhiPT
import Lvm6LeafLink

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm Lvm.E2V
open Lvm6.QD (TyLayOk StreamRegs6)

/-- `S_flat` identity hypothesis for a typed instance (independent of `sigmaW` offset). -/
def SflatRegOk (Ti : Lvm6.Ty.TInst6) : Prop :=
  ∃ bs, Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩] ∧
    ∀ p < 2 ^ Lvm6.Ty.relayRounds, Ti.sflatW (bs + p) = p

/-- **The instance facts the fast two-circuit typed phase needs** (`Ti0` + `Ti1`). -/
structure InstOkB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) : Prop where
  ok0 : i.Ti0.Ok
  lay0 : PubLayOk i.Ti0
  str0 : SflatRegOk i.Ti0
  phi0 : PhiOk ev0 i.Ti0.Q i.Ti0.lay
  ok1 : i.Ti1.Ok
  lay1 : PubLayOk i.Ti1
  str1 : SflatRegOk i.Ti1
  phi1 : PhiOk ev1 i.Ti1.Q i.Ti1.lay

/-- **The deployed shape-B instance** of a parent header `x` (`Ti0 = base6.Ti`, `Ti1 = tiLeaf`). -/
def iBdep (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, Lvm6.Leaf.Asm.tiLeaf, PhB.pwAOf base6.Ti x, PhB.pwBOf Lvm6.Leaf.Asm.tiLeaf x, accFix x⟩

/-- The typed stack claims (`claimsOnStackB` lifted to `M_32 = 22`). -/
noncomputable def tyCdep (_x : Hdr) (o : PhB.OutB) : List StackClaim6 :=
  PhB.claimsOnStackB base6.Ti Lvm6.Leaf.Asm.tiLeaf o

/-- Their fast twin. -/
def tyFdep (_x : Hdr) (o : OutBF) : List FClaim :=
  claimsBF base6.Ti Lvm6.Leaf.Asm.tiLeaf o

theorem tyFdep_dec (x : Hdr) (o : OutBF) : (tyFdep x o).map FClaim.dec = tyCdep x (outBD o) :=
  claimsBF_dec _ _ _

/-- **The two guards (`guard6` and `guardLeaf`) give the instance facts** (`phiFast6`, `phiFastLeaf`). -/
theorem instOkB_dep_fast (h0 : guard6 = true) (h1 : Lvm6.Leaf.Asm.guardLeaf = true) (x : Hdr) :
    InstOkB (iBdep x) phiFast6 phiFastLeaf := by
  have hS0 := staticOk6_ok h0
  have hS1 := Lvm6.Leaf.Asm.guardLeaf_ok h1
  obtain ⟨bs0, _, hsf0, _, hsw0, _⟩ := hS0.tyLay.1
  exact ⟨⟨hS0.lay, hS0.one⟩, pubLayOk_of_tyLayOk hS0.tyLay, ⟨bs0, hsf0, hsw0⟩,
    fun pt => (congrFun phiFast6_eq pt).trans (phiChk_ok hS0.lay hS0.phi pt),
    Lvm6.Leaf.Asm.tiLeafOf_ok hS1,
    ⟨⟨Lvm6.Leaf.Asm.bsLeaf, hS1.sflatReg⟩, ⟨Lvm6.Leaf.Asm.bgLeaf, hS1.sigmaReg⟩, hS1.pubReg, hS1.noQlt⟩,
    Lvm6.Leaf.Asm.sflatReg_tiLeafOf hS1,
    fun pt => (congrFun phiFastLeaf_eq pt).trans (phiChk_ok hS1.lay hS1.phi pt)⟩

end Lvm6.V
