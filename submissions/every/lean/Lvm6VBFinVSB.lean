-- New for H6 (shape B, helper L1f): the final shape-B `S` decision `VSB` (the `b = 1` wrapper `bOneB` around L3's
-- specified runner `VSBspec` at the deployed flag `guard6 && capInB && regChkB`), its program `P₂`, its header check
-- `ok₂`, and the two static obligations of `certifiedFinal`: `VSB` is `VSoff` off the guard (`hBoff`) and asks at most
-- `qVlvm` queries (`hqB`). The deployed computable runner `bOneB VSBfastB` is `VSB` (`VSBfastB_VSB`).
import Lvm6VBWrap
import Lvm6VTwBFast
import Lvm6VTwBDep
import Lvm6FVRef
import Lvm6WOnly
import Lvm6VBChain

/-!
# The shape-B decision

* **`flagB`** `= guard6 && capInB && regChkB base6.Ti`; **`VSB := bOneB (VSBspec (guard6 && capInB && regChkB base6.Ti) iBdep tyCdep)`**;
  **`VSBfastB_VSB : bOneB VSBfastB = VSB`**.
* **`P₂ := progB iBdep (tyB iBdep)`**, **`ok₂ vk c x := capInB && u64At x 8 == 1 && hdrOkWithM magicB …`**.
* **`hBoff`**, `queriesB`, **`hqB`**.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The deployed shape-B flag** (L3's `V.flagB`). -/
def flagB : Bool := V.guard6 && PhBTab.capInB && V.regChkB V.base6.Ti

theorem flagB_eq : flagB = V.flagB := rfl

/-- **The final shape-B `S` decision**: header word `b = 1`, then L3's specified runner at the deployed flag. -/
noncomputable def VSB : SProg :=
  bOneB (V.VSBspec (V.guard6 && PhBTab.capInB && V.regChkB V.base6.Ti) V.iBdep V.tyCdep)

/-- **The deployed computable runner is `VSB`.** -/
theorem VSBfastB_VSB : bOneB V.VSBfastB = VSB := by
  rw [V.VSBfastB_spec]; rfl

/-- **L3's deployed runner is `VSB`** (`VSBdeployed_eq`; `VSBspecDep` is `VSB` verbatim). -/
theorem VSBdeployed_VSB : V.VSBdeployed = VSB := V.VSBdeployed_eq

/-- **Shape B's interactive program**: `progB` at the deployed instance map. -/
noncomputable def P₂ : List UInt8 → VerifierProgram Bool := ProgB.progB V.iBdep (tyB V.iBdep)

/-- **Shape B's header check**: the table guard, `b = 1`, and the version-3 header check `VS6M magicB` performs. -/
def ok₂ (vk : Digest) (c : Digest) (x : List UInt8) : Bool :=
  PhBTab.capInB && (Lvm.u64At ⟨x.toArray⟩ 8 == 1) &&
    V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩

/-- **Off the guard, `VSB` is `VSoff`.** -/
theorem hBoff : ¬ V.guard6 = true → VSB = W.VSoff := by
  intro hg
  have hf : (V.guard6 && PhBTab.capInB && V.regChkB V.base6.Ti) = false := by
    cases e : V.guard6
    · rfl
    · exact absurd e hg
  funext vk c π
  unfold VSB bOneB V.VSBspec W.VSoff
  rw [hf]
  split <;> rfl

/-- The walk of shape B asks few queries. -/
theorem queriesB : 2 + V.qOf (toVB P17B).levs (toVB P17B).sched ≤ qVlvm := by
  decide +kernel

/-- **`VSB` asks at most `qVlvm` queries.** -/
theorem hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm := by
  intro H vk c π
  unfold VSB bOneB V.VSBspec
  split
  · split
    · exact (V.VS6M_queries _ _ _ vk c π H).trans queriesB
    · simp [OProg.queries]
  · simp [OProg.queries]

end Lvm6.VB
