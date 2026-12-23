-- New for every H(0) (Δ5 C4). The guard Bools of `Lvm6NodeGuardB` that name the leader's plan: the PoW blocks
-- (`powAnsH`) and the QLT constants (the H(0) plan). Additive: no existing definition changes.
import Lvm6NodeGuardB
import Lvm6NodeDeployH

/-!
# Layout facts as guard Bools at H(0) (DESIGN-D5 §1.5)

`pubCellsB` and `noPubB` read only the layout's regions and cells, so the H(0) guard uses them unchanged. The two
Bools that name the plan get H(0) twins:
* **`powAuxInBH`/`powAuxInBH_sound`**: every PoW answer of `powAnsH` (the H(0) plan's 846 grinds) has its block
  among the layout's auxiliary blocks.
* **`qltCstBH`/`qltCstBH_sound`**: the layout's constants are the zero word and `qltData6` of the H(0) plan.
* **`nodeLayBH`**: the four, as `nodeLayB`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.Q2
open Lvm6.Ty (TInst6)

/-- **The H(0) PoW blocks are in the layout**, by position: aux block `k` is `powAnsH[k]`'s. -/
def powAuxInBH (lay : Lay) : Bool :=
  decide (powAnsH.length ≤ lay.aux.length) && (powAnsH.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

theorem powAuxInBH_sound {lay : Lay} (h : powAuxInBH lay = true) :
    ∀ a ∈ powAnsH, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powAuxInBH, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

/-- **The H(0) QLT constants** (`qltData6` of the H(0) plan). -/
def qltCstBH (lay : Lay) : Bool := decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 (Lvm6.Q.planOfH P17H) lay6)])

theorem qltCstBH_sound {lay : Lay} (h : qltCstBH lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 (Lvm6.Q.planOfH P17H) lay6)] := of_decide_eq_true h

/-- **The H(0) node layout's facts** (`nodeLayB` with `powAuxInBH`, `qltCstBH`). -/
def nodeLayBH (Ti : TInst6) : Bool := powAuxInBH Ti.lay && qltCstBH Ti.lay && pubCellsB Ti && noPubB Ti

end Lvm6.Node.Dep
