-- New for every H(0) (Δ6 RB-r1): the proofs of the cheap R-B H(0) statements `SlotsCoh6H`,
-- `ProgTie6H`, `Stmt.vsasmH_whirAt`, `Stmt.refines6H` and `Stmt.VS_queriesH` (probe evidence until RB-r1), and the
-- H(0) instances of the `BITS` class template (moved from `Lvm6ControlsGuardH`). No leader instance is imported.
-- Step 4: `planFacts6H` (`PlanFacts6H`), `leafCopy6H` (`LeafCopy6H`).
import Lvm6NodeFactsAtH
import Lvm6NodeStmtRBH
import Lvm6NodeBitsH
import Lvm6NodeDeployH
import Lvm6NodeQH
import Lvm6P17MemoSH
import Lvm6VQueries
import Lvm6VEq
import Lvm6VReplay
import Lvm6AsmProg
import Lvm6TyProg
import Lvm6TyStmt
import SmallCapsLayoutH
import SmallCapsQInputsH
import Lvm6NodeQHarH

/-!
# The R-B H(0) statements that hold by small proofs (Δ6 RB-r1)

* **`opensP17H_at`**, **`bitsSpecs6H_at`** (with its per-part forms): the H(0) openings and `BITS` classes are the
  templates `opensAt`, `bitsSpecsAt` at the H(0) slots.
* **`slotsCoh6H`**: `SlotsCoh6H`. The `KS` field is `KSAliasOkH` at the stack's pair (its targets lie in
  `C_main`, `ksTgtH_lt`).
* **`progTie6H`**: `ProgTie6H` (the base is built as `tiOfLH layQ6H`).
* **`vsasmH_whirAt_holds`**, **`refines6H_holds`**, **`VS_queriesH_holds`**: `Stmt.vsasmH_whirAt`,
  `Stmt.refines6H`, `Stmt.VS_queriesH` (`2 + qOf (sched6H P17H) ≤ 3,294` by kernel evaluation of the memo).
* **`planFacts6H`** (step 4): `PlanFacts6H`, from the `Lvm6QLinkP17H`/`Lvm6NodeDeployH` facts and
  `SmallCapsQInputsH`'s `table_keptH`, `posLane_sameH`.
* **`leafCopy6H`** (step 4): `LeafCopy6H`, `sigLeaf_of_tgoodE`'s proof at `famQ6H` (`famQ6H_parts`).

The leader's lemmas these proofs follow (`prog6_whir`, `whirAt_key`, `comCell_main6`) sit in modules that reach the
leader's guard, so their one-line proofs are repeated here.
-/

set_option autoImplicit false

namespace Lvm6.Q

/-- **Positive** (template): `opensP17H` is `opensAt` at the H(0) schedule `sched6H P17H`. -/
theorem opensP17H_at : opensP17H = opensAt Lvm6.P17H (Lvm6.sched6H Lvm6.P17H) := by
  unfold opensP17H itsOfH opensAt
  with_reducible rfl

end Lvm6.Q

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig
open Lvm6.Q (Open6Q PE6 bitBase6 ansLane6 qsig6)

/-- **Positive** (`posSpec6H`): the H(0) position class is the template at `opensP17H` and the H(0) plan. -/
theorem posSpec6H_at (k l : ℕ) : posSpec6H k l = posSpecAt Lvm6.Q.opensP17H (Lvm6.Q.planOfH P17H) k l := by
  unfold posSpec6H posOutH usedBitsH nDrawsH posSpecAt posOutAt usedBitsAt nDrawsAt
  with_reducible rfl

/-- **Positive** (`posSpecs6H`): both answer lanes of every H(0) opening. -/
theorem posSpecs6H_at : posSpecs6H = posSpecsAt Lvm6.Q.opensP17H (Lvm6.Q.planOfH P17H) := by
  unfold posSpecs6H posSpecsAt
  simp only [posSpec6H_at]

/-- **Positive** (`sigSpecs6H`): `Q_sig`'s classes at the H(0) pointer `pSH lay ⟨nK, 0⟩`. -/
theorem sigSpecs6H_at (lay : Lay) : sigSpecs6H lay = sigSpecsAt (pSH lay ⟨nK, 0⟩) := by
  unfold sigSpecs6H sigSpecsAt
  with_reducible rfl

/-- **Positive** (`projectionSpecs6H`): one class per H(0) opening over the H(0) physical plan. -/
theorem projectionSpecs6H_at :
    projectionSpecs6H = projectionSpecsAt Lvm6.Q.opensP17H Multiproof.SmallCaps.physicalPlanH := by
  unfold projectionSpecs6H projectionSpecsAt
  with_reducible rfl

/-- **Positive** (`bitsSpecs6H`): the H(0) classes are the template at the H(0) openings, plan, physical plan and
pointer. -/
theorem bitsSpecs6H_at (lay : Lay) :
    bitsSpecs6H lay =
      bitsSpecsAt Lvm6.Q.opensP17H (Lvm6.Q.planOfH P17H) Multiproof.SmallCaps.physicalPlanH (pSH lay ⟨nK, 0⟩) := by
  unfold bitsSpecs6H bitsSpecsAt
  rw [sigSpecs6H_at, posSpecs6H_at, projectionSpecs6H_at]

end Lvm6.Node.Dep

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink

/-- The H(0) `KS` alias targets lie in `C_main` (KSA's parameters at `Bh = 2,967`). -/
theorem ksTgtH_lt {f : Lvm6.KSP.KSFam} (hf : f ∈ ksPH.fams) {r l : ℕ} (hr : r < f.rows) (hl : l < f.w) :
    f.tgt r l < 2 ^ 22 := by
  have hfit : ∀ g ∈ ksPH.fams, g.tb + (g.w - 1) * g.ts + g.rows ≤ 2 ^ 22 := by
    unfold ksPH ksTH
    rw [show Bh = 2967 from blocks_P17H.2.2]
    decide
  have := hfit f hf
  have hm : l * f.ts ≤ (f.w - 1) * f.ts := Nat.mul_le_mul_right _ (by omega)
  unfold Lvm6.KSP.KSFam.tgt
  omega

/-- **R-B, the H(0) slots agree** (`SlotsCoh6H`, proved). The term fields are checked at reducible transparency, so a
wrong slot fails with a readable mismatch, not by recursion depth. -/
theorem slotsCoh6H : SlotsCoh6H where
  shape := by
    unfold planOfH itsOfH planAt
    with_reducible rfl
  openings := by with_reducible exact opensP17H_at
  plan := rfl
  powL := by
    unfold powAnsH
    with_reducible rfl
  specs := funext fun lay ↦ by
    rw [bitsSpecs6H_at]
    unfold Multiproof.SmallCaps.physicalPlanH
    with_reducible rfl
  fits := by rw [blocks_P17H.2.2]; decide
  rows := by with_reducible exact contRows6H_derived
  ks := fun Ti pw q hk ↦ by
    have h1 : KSAliasH (memTi Ti Lvm6.Ty.L6 pw (Lvm6.Ty.toPair q)).k (SP.xOf q) (SP.yOf q) :=
      hk Lvm6.Ty.L6 pw (Lvm6.Ty.toPair q) q fun _ hf _ hr _ hl ↦ by
        have hn := ksTgtH_lt hf hr hl
        simp only [Lvm6.Ty.TInst6.comCell, Lvm6.Ty.toPair, Lvm6.Ty.colOf, Bool.false_eq_true, if_false,
          dif_pos hn, Vector.getElem_ofFn]
    have h2 : KSAliasAt (Bh - 1) (memTi Ti Lvm6.Ty.L6 pw (Lvm6.Ty.toPair q)).k (SP.xOf q) (SP.yOf q) :=
      ⟨h1.xs, h1.ys, h1.ysl, h1.md⟩
    unfold Bh at h2
    exact h2

/-- **RB-r1, the H(0) program tie** (`ProgTie6H`, proved): the base is `tiOfLH layQ6H`, whose program is
`progQ6H layQ6H`. -/
theorem progTie6H : ProgTie6H := by
  unfold ProgTie6H ProgTie
  rw [Lvm6.V.base6H_Ti]
  simp only [Lvm6.Node.Ti.tiOfLH]

/-! ## Step 4: the H(0) instances of the generic node theorem's per-instance hypotheses (R-B2) -/

/-- **R-B2, the H(0) child plan's static facts** (`PlanFacts6H`, proved): the stream, windows, queries and static
facts of `planOfH P17H`/`opensP17H` (`Lvm6QLinkP17H`, `Lvm6NodeDeployH`), and the signed H(0) plan keeps the QLT
table and the drawn lanes (`table_keptH`, `posLane_sameH`, `SmallCapsQInputsH`). -/
theorem planFacts6H : PlanFacts6H := by
  unfold PlanFacts6H
  exact
    { stream := streamOkP17H
      opensOk := opensOKP17H
      queries := qOkSP17H
      static := nodeStaticBH_true
      table := table_keptH
      lanes := fun _ ho _ hj ↦ posLane_sameH ho hj }

/-- **R-B2, the H(0) program copies `σ_leaf`** (`LeafCopy6H`, proved; `sigLeaf_of_tgoodE` at `famQ6H`): the typed
relation gives `famQ6H`'s segments (`segs_of_tgoodE`), whose `σ_leaf` copy (`famQ6H_parts`) gives the copy. -/
theorem leafCopy6H : LeafCopy6H := fun Ti L pw p hQ hwf htw hE3 hok hrd hg hfl ↦
  sigLeafCopy6_spec
    (famQ6H_parts (segs_of_tgoodE (famQ6H Ti.lay) nK 0 Ti L pw p hQ hwf htw hE3 hok hrd hg)).2.2.2.1 hfl

end Lvm6.Node.Dep

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **R-B, link 7 at H(0)** (`Stmt.vsasmH_whirAt`, proved): `P17H` has `P17`'s opening constants, so the shape-keyed
opening is V's there, and `prog6` at a shape reads the opening only at that shape. -/
theorem vsasmH_whirAt_holds : Stmt.vsasmH_whirAt := fun inst ↦ by
  have hk : whirAt Whir.whirP P17H = fun cl ↦ Whir.whirP cl := funext fun _ ↦ ite_eq_left (by decide)
  have key : ∀ (Φ : Phases) (w : Shape → StackClaim6 → VerifierProgram Bool) {sh : Shape},
      w sh = Φ.whir sh → prog6 { Φ with whir := w } sh = prog6 Φ sh := fun Φ w sh hw ↦ by
    funext vk x
    simp only [prog6, rest6, batchJ, hw]
  have h := key (phases6H (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl ↦ Whir.whirP cl))
    (whirAt Whir.whirP) (sh := P17H) hk
  unfold VSasmH F6H prog6H
  rw [show phases6H (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 (whirAt Whir.whirP) =
    { phases6H (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl ↦ Whir.whirP cl) with
      whir := whirAt Whir.whirP } from rfl, h]

/-- **R-B, T7 `refines6` at H(0)** (`Stmt.refines6H`, proved): `VSasmH` is `VS6` of the replay of `prog6H`. -/
theorem refines6H_holds : Stmt.refines6H := by
  intro typed ring whir sh vk L c π _ h
  rw [VSasmH, V.VS6_refines (toVH sh) vk (fun x acc ↦ V.replay (prog6H typed ring whir sh vk x) acc.reverse)
    (F6H typed ring whir sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (toVH sh) vk (prog6H typed ring whir sh vk) L c π h

/-- The H(0) schedule's query count at `P17H` is within `qS = 3,294` (kernel evaluation of the memo). -/
theorem queriesDH : 2 + Lvm6.V.qOf (toVH P17H).levs (sched6H P17H) ≤ P17H.qS := by
  rw [show (toVH P17H).levs = P17H.levs from rfl, sched6H_P17H_eq]
  decide +kernel

/-- **R-B, `VS_queries` at H(0)** (`Stmt.VS_queriesH`, proved). -/
theorem VS_queriesH_holds : Stmt.VS_queriesH := by
  intro typed ring whir vk c π H
  have h := V.VS6_queries (toVH P17H) (F6H typed ring whir P17H vk) vk c π H
  rw [show (toVH P17H).sched = sched6H P17H from rfl] at h
  exact Nat.le_trans h queriesDH

end Lvm6
