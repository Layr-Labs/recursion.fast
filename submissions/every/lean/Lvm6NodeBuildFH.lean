-- New for every H(0) (Δ5 C3): the H(0) deployed program built by the fast builder, `progQ6HF lay`, with
-- `progQ6HF_eq : progQ6HF lay = progQ6H lay`, and the typed instance over it (`tiOfLQH`). Additive.
import Lvm6NodeBuildF
import Lvm6NodeDeployH
import Lvm6GspKsW

/-!
# `progQ6HF` and `tiOfLQH`

`Lvm6NodeBuildF`'s twins over an H(0) child: `treeG6HF` (`treeG6H` with its layers and end lifted), `node6EHF`,
`ccGoHF` (on `inpRealH`), `famQ6HF`, `progQ6HF`. Each `rep_…` is the gadget's `Rep` from `Lvm6BuildF`'s
homomorphism lemmas only; **`progQ6HF_eq`** is the bridge to `progQ6H`.

`tiOfLH lay` is `tiOfL lay` (`Lvm6NodeTi`) over the H(0) program and `KS` map (`progQ6H`, `ksWOfH`, `regTgtH`);
`tiOfLQH lay` is it with the fast build and the window-table `KS` map (`ksWTH`), **`tiOfLQH_eq`**.
-/

set_option autoImplicit false

namespace Lvm6.BF

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QC Lvm6.Node Lvm6.Node.Dep

section Node

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

/-- **`treeG6H`'s twin.** -/
def treeG6HF (κ a : ℕ) (gate : Cell) : FM TreeOutC :=
  let q1 := layEnd (headItems κ) a
  let q2 := layEnd (P17H.layerNoRmfe κ ++ rep 23 (P17H.layerNoRmfeH κ)) q1
  lift (treeHeadG κ a) >>= fun hd ↦
  lift (layers6GH κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate) >>= fun cl ↦
  lift (En.treeEndGH κ q2 cl gate) >>= fun en ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩

theorem rep_treeG6H (κ a : ℕ) (gate : Cell) : Rep (treeG6HF κ a gate) (treeG6H κ a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_pure _

/-- **`node6EH`'s twin.** -/
def node6EHF (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : FM NodeOutE :=
  treeG6HF 18 aTreeH gate >>= fun t ↦ spG6MultiF 12 aSpH gate >>= fun s ↦
    lift (ksLinkG6 12 10 Bh 3471 3936 aLinkH gate) >>= fun l ↦
      lift (Lvm6.QD.ty6 Ti pubC ain yIn own ownY aTyH gate) >>= fun y ↦ pure ⟨t, s, l, y⟩

theorem rep_node6EH (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) :
    Rep (node6EHF Ti pubC ain yIn own ownY gate) (node6EH Ti pubC ain yIn own ownY gate) :=
  rep_bind (rep_treeG6H _ _ _) fun _ ↦ rep_bind (rep_spG6Multi _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_pure _

end Node

/-! ## CC and the families -/

/-- **`ccGoH`'s twin.** -/
def ccGoHF (o : NodeOutE) (lay : Lay) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPre o) >>= fun pr ↦ ccGIF (inpRealH o lay pr.1 pr.2.1 pr.2.2) B gate

theorem rep_ccGoH (o : NodeOutE) (lay : Lay) (B : ℕ) (gate : Cell) :
    Rep (ccGoHF o lay B gate) (ccGoH o lay B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_ccGI _ _ _

/-- **`famQ6H`'s twin.** -/
def famQ6HF (lay : Lay) : FM Unit :=
  node6EHF (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun o ↦ lift famRH >>= fun _ ↦
    ccGoHF o lay ccbC gateC

theorem rep_famQ6H (lay : Lay) : Rep (famQ6HF lay) (famQ6H lay) :=
  rep_bind (rep_node6EH _ _ _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGoH _ _ _ _

/-- **The deployed H(0) program, built fast.** -/
def progQ6HF (lay : Lay) : Program := toProgramB nK 0 (famQ6HF lay)

/-- **It is the deployed H(0) program**, for every layout. -/
theorem progQ6HF_eq (lay : Lay) : progQ6HF lay = progQ6H lay :=
  toProgramB_eq (rep_famQ6H lay) nK 0

end Lvm6.BF

namespace Lvm6.Node.Ti

open Lvm6.Node.Dep Lvm6.BF

/-- **The H(0) `KS` word map on the window table.** -/
def ksWTH (T : List Lvm6.Gsp.Win) (y : ℕ) : ℕ := ksPH.cellTgt (Lvm6.Gsp.cellOfWordT T y)

theorem ksWTH_eq (lay : Lvm.Typed.Lay) : ksWTH (Lvm6.Gsp.cowTbl lay) = ksWOfH lay := by
  funext y
  rw [ksWTH, Lvm6.Gsp.cellOfWordT_eq]
  rfl

/-- **The H(0) node's typed instance** (`tiOfL` over `progQ6H`, `ksWOfH`, `regTgtH`). -/
def tiOfLH (lay : Lvm.Typed.Lay) : Ty.TInst6 :=
  ⟨progQ6H lay, lay, regW6 (regTgtH lay) lay .com, ksWOfH lay, regW6 (regTgtH lay) lay .sflat,
    regW6 (regTgtH lay) lay .sigma, fun _ ↦ 0⟩

/-- `tiOfLH`'s instance on a given program `p` and the window-table `KS` map. -/
def tiOfLMH (lay : Lvm.Typed.Lay) (p : Lvm.Loop.Program) : Ty.TInst6 :=
  ⟨p, lay, regW6 (regTgtH lay) lay .com, ksWTH (Lvm6.Gsp.cowTbl lay), regW6 (regTgtH lay) lay .sflat,
    regW6 (regTgtH lay) lay .sigma, fun _ ↦ 0⟩

/-- **`tiOfLH` with the fast build** (`progQ6HF`). -/
def tiOfLQH (lay : Lvm.Typed.Lay) : Ty.TInst6 := tiOfLMH lay (progQ6HF lay)

/-- **It is `tiOfLH`.** -/
theorem tiOfLQH_eq (lay : Lvm.Typed.Lay) : tiOfLQH lay = tiOfLH lay := by
  simp only [tiOfLQH, tiOfLMH, tiOfLH, progQ6HF_eq, ksWTH_eq]

end Lvm6.Node.Ti
