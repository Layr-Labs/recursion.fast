-- New for every H(0) (Δ6 cone): the H(0) statements S1–S5 (the tree gadgets' HARs and T2 for the H(0) tree batch),
-- moved unchanged from `Lvm6StmtH` into a leaf module that imports no leader node module. Prop-valued definitions.
import Lvm6HeadH
import Lvm6QKClaimH
import Lvm6KStmt
import Lvm6QKStmt
import Lvm6StmtPhase

/-!
# The H(0) statements S1–S5 (Δ5 C1; moved here in Δ6)

The statements and their docstrings are `Lvm6StmtH`'s, unchanged; `Lvm6StmtH` imports this module. The overview of
S1–S10 stays in `Lvm6StmtH`.
-/

set_option autoImplicit false

/-! ## S1–S4: the circuit's tree gadgets -/

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-- **S1, one H(0) layer** (statement): for `κ ≥ 5`, `step < 24`, with the gate on and an H(0) carried claim
represented (point of `κ − 4` coordinates), the gadget re-executes `layer6H κ step` on the lanes of
`P17H.layerTapeH κ` from `q`, and represents the next claim in the same form. -/
def LayerHHarStmt (G : ℕ → ℕ → ℕ → ClaimCH → Cell → BM ClaimCH) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ step, step < 24 → ∀ (q : ℕ) (claim : ClaimCH) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → LyS claim → ∀ cl : KClaim E2, ClaimRepH M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (Lvm6.P17H.layerTapeH κ) q) (layer6H κ step cl)
          (fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o)

/-- **S2, the converter** (statement): with `z = 0`, `one = 1` and the gate on, a represented `lt` claim with 11
position cells (layer 0's output) is represented by `ltToLy`'s cells in the H(0) form, same point. -/
def LtToLyStmt : Prop :=
  ∀ (z one : C2) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem), z.val M = 0 → one.val M = 1 →
    gate.val M = 1 → LtS claim.w → ∀ cl : KClaim E2, ClaimRep M claim cl →
      HsA c M (ltToLy z one claim gate) fun o ↦ ClaimRepH M o cl ∧ o.point = claim.point ∧ LyS o

/-- **S3, the tree's input end on an H(0) claim** (statement): `TreeEndHarStmt` with the H(0) carried form
(`LyS` for the leader's `lt` with 11 position cells). -/
def TreeEndHHarStmt (G : ℕ → ℕ → ClaimCH → Cell → BM (List C2 × List C2 × List C2)) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (q : ℕ) (claim : ClaimCH) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → LyS claim →
      ∀ cl : KClaim E2, ClaimRepH M claim cl →
        HsA c M (G κ q claim gate) fun o ↦
          Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
            (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s)

/-- **S4, CB-1 at H(0), the tree batch** (statement): `G κ a gate` re-executes `treeProgH κ` on the stream laid out
by `treeItemsH κ`. -/
def TreeHarStmtH (G : ℕ → ℕ → Cell → BM TreeOutC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (a : ℕ) (gate : Cell),
    Har gate (G κ a gate) (treeProgH κ) (layItems (treeItemsH κ) a) TreeRep

end Lvm6.QK

/-! ## S5: T2 for the H(0) tree batch -/

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.ASM (εS)
open RecursionFast
open scoped ENNReal

/-- **S5, T2 `treeSpec` at H(0)** (statement): `TreeSpecStmt κ` for `treeProgH κ`: from doom of `TreeOkG ∧ R` to
doom of the claims the batch leaves and `R`; lead `0`; every group `≤ εS` at one candidate. -/
def TreeSpecStmtH (κ : ℕ) : Prop :=
  ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
    ∀ (stk : β → Stack) (h : Digest) (R : β → Prop) (T : ℝ≥0∞), T ≤ εS →
      Nonempty (Spec (treeProgH κ) (Doomed C (fun q ↦ TreeOkG κ (stk q) h ∧ R q))
        (fun out hist ↦ TreeShape κ out ∧
          Doomed C (fun q ↦ TreeClaims κ (stk q) h out ∧ R q) hist) εS 0 T)

/-- **S5, the bridge at H(0)** (statement): `TreeSpecStmtH` at every `5 ≤ κ ≤ 26` (the leader's `treeSpec` range:
the wiring point's group fits `εS` there) gives S's `Stmt.treeSpec` of the phase `phases6H` installs, `treeProgS6H`
(its guard `logN ≤ 25`, as `treeProgS29`'s: the leader's `treeSpecS`, `treeSpecS6`). -/
def TreeBridgeStmtH : Prop := (∀ κ, 5 ≤ κ → κ ≤ 26 → TreeSpecStmtH κ) → Stmt.treeSpec treeProgS6H

end Lvm6.K
