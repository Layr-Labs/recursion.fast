-- New for every H(0) (Δ6 R-B): controls of the generic R-B templates (`Lvm6NodeFactsAt`) and their H(0) instances
-- (`Lvm6NodeFactsAtH`, `Lvm6NodeStmtRBH`): the leader's objects and the H(0) ones are each an instance of one
-- template; the slots' `≠ leader` facts are the negatives. RB-r1: controls of `opensAt`, `SlotsCoh`'s `opens` and
-- `specs` ties and `ProgTie`. R-B2: controls of `PlanFacts`, `LeafCopy` and the generic statement `Stmt.nodeFactsG`.
import Lvm6NodeStmtRBH
import Lvm6NodeFactsAtH
import Lvm6ControlsRAH
import Lvm6ControlsHeadH
import Lvm6ControlsGuardH
import Lvm6ControlsNodeH
import Lvm6NodeFactsPfH

/-!
# Controls of the R-B templates (Δ6 R-B)

Each template is instantiated twice: the leader's definition is the template at the leader's slots, the H(0)
definition (written out in full) the template at the H(0) slots, both by `unfold; with_reducible rfl` or field by
field. A leader value in an H(0) slot, a slot the template ignores, or a dropped conjunct fails one line.

* **`PowRowsHoldAt`**: `powRowsHold_at` (leader at `powAns`), `powRowsHoldAt_def` (it reads its list),
  `powAnsH_of` (H(0)'s answers are its plan's).
* **`KSAliasAt`**: `ksAlias_at` (row `3,020`), `ksAliasH_at` (row `Bh − 1`); negatives `ksAliasRow_ne`,
  `ksAlias_not_H` (`Lvm6ControlsLayH`).
* **`NodeFactsAt`**: `nodeFacts6_at` (leader), `nodeFacts6H_at` (H(0)). Negatives of the slots: `P6H_ne` (plan),
  `opensP17H_ne` (openings), `toVH_ne` (the decision's schedule), `accOfH_sched_ne` (the reads),
  `semanticTraceH_ne`, `physicalTraceH_ne` (the traces). `progQ6H`/`pSH` against `progQ6`/`pS` have no kernel
  negative (they need a run of the circuit builder); they are pinned by `nodeFacts6H_at` only.
* **`DecAtWith`**: `decAtH_with` (H(0)).
* **`planAt`**: `planOf_at`, `planOfH_at`; negative `planAt_sched6_P17H` (the leader schedule's plan at `P17H`
  has 3,340 entries).
* **`opensAt`** (RB-r1): `opensP17_at`, `opensP17H_at`; negative `opensP17H_ne` (`Lvm6ControlsGuardH`).
* **`SlotsCoh`**: `slotsCoh_iff` (its body); it is satisfiable: at H(0) `SlotsCoh6H` holds (`slotsCoh6H`,
  `Lvm6NodeFactsPfH`); `slotsCoh6H_iff` (its body at the H(0) slots); negatives `slotsCoh6H_rows_ne`,
  `slotsCoh6H_plan_ne`, `slotsCoh6H_shape_ne`, `slotsCoh6H_opens_ne`, `slotsCoh6H_specs_ne`: the leader's rows, plan,
  schedule, openings or `BITS` classes in an H(0) slot fail it. Known limit: no negative for the pointer slot `pSig`
  (`pS` against `pSH` needs a run of the circuit builder, as for `NodeFactsAt`); it is pinned by `slotsCoh6H` and the
  specs tie through `sigSpecsAt`.
* **`ProgTie`** (RB-r1): `progTie6H` (`Lvm6NodeFactsPfH`), `progTie_def`;
  negative `progTie6H_nInK_ne` (a program with another input count fails it).
* **`PlanFacts`** (R-B2): `planFacts_iff` (its body), `planFacts6` (**the leader's plan and openings satisfy
  it**), `planFacts6H_def` (the H(0) instance reads `planOfH P17H`, `opensP17H`), `planFacts6H_static` (four of its
  six fields hold at H(0); `table` and `lanes` are step 4's); negatives `planFacts_opensP17_ne` (the leader's
  openings on the H(0) plan), `planFacts_P6_ne` (the H(0) openings on the leader's plan); step 4:
  `planFacts_table_opensP17_ne`, `planFacts_lanes_opensP17_ne` (with the leader's openings on the H(0) plan the
  `table` and `lanes` fields are false).
* **`LeafCopy`** (R-B2): `leafCopy_def` (its body), `leafCopy6` (the leader's program satisfies it, by
  `sigLeaf_of_tgoodE`), `leafCopy6H_def` (the H(0) instance reads `progQ6H`). Known limit: no kernel negative (a
  program without the copy needs a run of the circuit builder and a witness).
* **`Stmt.nodeFactsG`** (R-B2): `nodeFactsG_H` (at the
  deployed H(0) guard it gives `NodeFacts6H … trOfSH …` from `PlanFacts6H` and `LeafCopy6H` alone, `SlotsCoh6H` and
  `ProgTie6H` being proved), `trOfS_reader` (the leader's reader is the conclusion's `physicalTrace ∘ wsS`).
* **`toVAt`, `schemeOfAt`, `Refines6At`, `QueriesAt`, `Open6At`**: `schemeOf_at`, `schemeOfH_at`, `refines6_at`,
  `refines6H_at`, `refines6_asm_at` (the leader's instance holds), `queriesAt_VSasmH` (the H(0) instance holds),
  `VS_queriesH_at`, `open6_at` (field by field), `open6At_iff` (it reads its shape and schedule), `open6H_def`.
  Negatives: `schemeOfH_rw_ne` (at `P17H` the H(0) scheme's read widths are not `schemeOf`'s), `qS_P17H_ne`.
* **`WhirKeyAt`**: `whirKeyH` (the H(0) link 7 is the template at `VSasmH`, and holds), `vsasmH_whirAt_at`,
  `vsasmH_whirAt_V` (in S9′'s names `V.typedV`, `V.whirV`), `prog6H_whirAt` (the right side is `phasesWH`'s
  program, `Stmt.phaseSpecsWH`'s phases), `openKey_P17H`. Known limit: no negative (as `Stmt.phaseSpecsWH`).
* **`Stmt.node6VH_final`**: `node6VH_final_def` (its body), `node6VH_final_G` (it is S9′ at the guard-generic
  `inst6G`/`rest6G` of R-A at the H(0) guard), with `inst6H_deployed`.

At the Δ6 swap the leader-only instances (`decAt_with`, `slotsCoh6`, `progTie6`, `nodeFactsG_leader`,
`queriesAt_VSasm`, `whirKey_P17`) went with the leader's modules; satisfiability is carried by the H(0) instances.
-/

set_option autoImplicit false

/-! ## The plans -/

namespace Lvm6.Q

/-- **Positive** (template): `planOf` is `planAt` at the leader's schedule `sched6`. -/
theorem planOf_at (sh : Lvm6.Shape) : planOf sh = planAt sh (Lvm6.sched6 sh) := by
  unfold planOf itsOf planAt
  with_reducible rfl

/-- **Positive** (template): `planOfH` is `planAt` at the H(0) schedule `sched6H`. -/
theorem planOfH_at (sh : Lvm6.Shape) : planOfH sh = planAt sh (Lvm6.sched6H sh) := by
  unfold planOfH itsOfH planAt
  with_reducible rfl

/-- The plan of the leader's schedule at `P17H` has the leader's `3,340` entries (not `P6H`'s `3,294`). -/
theorem planAt_sched6_P17H : (planAt Lvm6.P17H (Lvm6.sched6 Lvm6.P17H)).length = 3340 := by
  unfold planAt
  decide +kernel

/-- **Positive** (template, RB-r1): `opensP17` is `opensAt` at the leader's schedule `sched6 P17`. -/
theorem opensP17_at : opensP17 = opensAt Lvm6.P17 (Lvm6.sched6 Lvm6.P17) := by
  unfold opensP17 itsOf opensAt
  with_reducible rfl

end Lvm6.Q

/-! ## The PoW rows, the `KS` alias cells, the node's facts -/

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open LeanVM.Parameters

/-- **Positive** (template): the leader's PoW rows are `PowRowsHoldAt` at the leader's answers `powAns`. -/
theorem powRowsHold_at (lay : Lay) (z : ℕ → FK) : PowRowsHold lay z = PowRowsHoldAt powAns lay z := by
  unfold PowRowsHold PowRowsHoldAt
  with_reducible rfl

/-- **Positive** (`PowRowsHoldAt` reads its list): every answer of `powL` has a block whose rows hold. -/
theorem powRowsHoldAt_def (powL : List (ℕ × ℕ)) (lay : Lay) (z : ℕ → FK) :
    PowRowsHoldAt powL lay z ↔ ∀ a ∈ powL, ∃ bw, ∀ r ∈ (powBlk a.2 bw a.1).rows, ARowHolds lay z 0 r := by
  unfold PowRowsHoldAt
  with_reducible exact Iff.rfl

/-- **Positive** (`powAnsH`): the H(0) PoW answers are the H(0) plan's. -/
theorem powAnsH_of : powAnsH = powAnsOf (planOfH Lvm6.P17H) := by
  unfold powAnsH
  with_reducible rfl

/-- **Positive** (template): the leader's `KS` alias cells are `KSAliasAt` at row `3,020`. -/
theorem ksAlias_at (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : KSAlias v X Yl ↔ KSAliasAt 3020 v X Yl :=
  ⟨fun h ↦ ⟨h.xs, h.ys, h.ysl, h.md⟩, fun h ↦ ⟨h.xs, h.ys, h.ysl, h.md⟩⟩

/-- **Positive** (template): the H(0) `KS` alias cells are `KSAliasAt` at row `Bh − 1`. -/
theorem ksAliasH_at (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : KSAliasH v X Yl ↔ KSAliasAt (Bh - 1) v X Yl :=
  ⟨fun h ↦ ⟨h.xs, h.ys, h.ysl, h.md⟩, fun h ↦ ⟨h.xs, h.ys, h.ysl, h.md⟩⟩

/-- **Negative** (`KSAliasAt`'s row): the H(0) digest row is not the leader's (`2,966` against `3,020`). -/
theorem ksAliasRow_ne : Bh - 1 ≠ 3020 := by
  rw [Lvm6.ControlsNodeH.Bh_eq.2]
  decide

/-- **Positive** (template): the leader's `NodeFacts6 Φ` is `NodeFactsAt` at `progQ6`, `pS`, `P6`, `opensP17`,
`F6 Φ P17`, `accOf P17`, `semanticTrace`, `physicalTrace`. -/
theorem nodeFacts6_at (Φ : Phases) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) :
    NodeFacts6 Φ trOf σOf σlOf x q =
      NodeFactsAt progQ6 pS P6 opensP17 (F6 Φ P17) (accOf P17) semanticTrace physicalTrace trOf σOf σlOf x q := by
  unfold NodeFacts6 NodeFactsAt PowRowsHold PowRowsHoldAt physicalPlan powAns
  with_reducible rfl

/-- **Positive** (`NodeFacts6H`): the H(0) node facts are `NodeFactsAt` at `progQ6H`, `pSH`, `P6H`, `opensP17H`,
`F6H … P17H`, `accOfH P17H`, `semanticTraceH`, `physicalTraceH`. -/
theorem nodeFacts6H_at (typed : Lvm6.Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool)
    (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) :
    NodeFacts6H typed ring whir trOf σOf σlOf x q =
      NodeFactsAt progQ6H pSH P6H opensP17H (F6H typed ring whir P17H) (accOfH P17H) semanticTraceH physicalTraceH
        trOf σOf σlOf x q := by
  unfold NodeFacts6H NodeFactsAt physicalPlanH powAnsH
  with_reducible rfl

/-- **Negative** (`NodeFactsAt`'s `phys`): the H(0) physical trace is not the leader's (`3,294` entries against
`3,340`). -/
theorem physicalTraceH_ne : physicalTraceH ≠ physicalTrace := by
  intro h
  have := congrArg List.length (congrFun h [])
  rw [physicalSizeH, physicalSize] at this
  omega

/-- **Negative** (`NodeFactsAt`'s `sem`): the H(0) semantic trace is not the leader's. -/
theorem semanticTraceH_ne : semanticTraceH ≠ semanticTrace := by
  intro h
  have := congrArg List.length (congrFun h [])
  rw [semanticSizeH, semanticTrace, Multiproof.Plan.toCanonical_length] at this
  revert this
  decide +kernel

/-! ## The coherence of the guard's slots -/

/-- **Positive** (`SlotsCoh` reads its slots): its body. -/
theorem slotsCoh_iff {sh : Lvm6.Shape} {schedOf : Lvm6.Shape → List Lvm6.Item} {P : List PE6}
    {opens : List Open6Q} {pSig : Lay → Ptr → Ptr} {powL : List (ℕ × ℕ)} {plan : List PE6}
    {specs : Lay → List Lvm.BitsTab.BSpec} {rows : List ℕ} {KSOk : Lvm6.Ty.TInst6 → Prop} :
    SlotsCoh sh schedOf P opens pSig powL plan specs rows KSOk ↔
      P = planAt sh (schedOf sh) ∧ opens = opensAt sh (schedOf sh) ∧ plan = P ∧ powL = powAnsOf P ∧
        specs = (fun lay ↦ bitsSpecsAt opens P (Multiproof.SmallCaps.signedFrom 0 P opens) (pSig lay ⟨nK, 0⟩)) ∧
        Lvm.KSponge.nBlk (hashedLen6 P) ≤ 3072 ∧
        rows = rowsBK2 (Lvm.KSponge.nBlk (hashedLen6 P)) 3471 3936 ∧
        ∀ (Ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (q : Stack), KSOk Ti →
          KSAliasAt (Lvm.KSponge.nBlk (hashedLen6 P) - 1) (memTi Ti Lvm6.Ty.L6 pw (Lvm6.Ty.toPair q)).k
            (SP.xOf q) (SP.yOf q) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩

/-- **Positive** (`SlotsCoh6H` reads the H(0) slots): its body at `P17H`, `sched6H`, `opensP17H`, `pSH`,
`bitsSpecs6H`, `contRows6H`. -/
theorem slotsCoh6H_iff : SlotsCoh6H ↔
    planOfH P17H = planAt P17H (sched6H P17H) ∧ opensP17H = opensAt P17H (sched6H P17H) ∧
      powAnsH = powAnsOf (planOfH P17H) ∧
      bitsSpecs6H = (fun lay ↦ bitsSpecsAt opensP17H (planOfH P17H)
        (Multiproof.SmallCaps.signedFrom 0 (planOfH P17H) opensP17H) (pSH lay ⟨nK, 0⟩)) ∧
      Lvm.KSponge.nBlk (hashedLen6 (planOfH P17H)) ≤ 3072 ∧
      SP.contRows6H = rowsBK2 (Lvm.KSponge.nBlk (hashedLen6 (planOfH P17H))) 3471 3936 ∧
      ∀ (Ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (q : Stack), KSAliasOkH Ti →
        KSAliasAt (Lvm.KSponge.nBlk (hashedLen6 (planOfH P17H)) - 1)
          (memTi Ti Lvm6.Ty.L6 pw (Lvm6.Ty.toPair q)).k (SP.xOf q) (SP.yOf q) := by
  unfold SlotsCoh6H
  rw [slotsCoh_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- **Negative** (`SlotsCoh`'s rows): the leader's rows `contRows6` in the H(0) slot fail it. -/
theorem slotsCoh6H_rows_ne :
    ¬ SlotsCoh P17H sched6H P6H opensP17H pSH powAnsH P6H bitsSpecs6H SP.contRows6 KSAliasOkH :=
  fun h ↦ Lvm6.V.contRows6H_ne (contRows6H_derived.trans h.rows.symm)

/-- **Negative** (`SlotsCoh`'s plan): the leader's QLT plan `P6` in the H(0) slot fails it. -/
theorem slotsCoh6H_plan_ne :
    ¬ SlotsCoh P17H sched6H P6H opensP17H pSH powAnsH P6 bitsSpecs6H SP.contRows6H KSAliasOkH :=
  fun h ↦ P6H_ne h.plan.symm

/-- **Negative** (`SlotsCoh`'s shape): under the leader's schedule map `sched6` the H(0) plan is not `P17H`'s. -/
theorem slotsCoh6H_shape_ne :
    ¬ SlotsCoh P17H sched6 P6H opensP17H pSH powAnsH P6H bitsSpecs6H SP.contRows6H KSAliasOkH :=
  fun h ↦ by
    have := congrArg List.length h.shape
    rw [P6H_length, planAt_sched6_P17H] at this
    omega

/-- **Negative** (`SlotsCoh`'s openings, RB-r1): the leader's openings `opensP17` in the H(0) slot fail it. -/
theorem slotsCoh6H_opens_ne :
    ¬ SlotsCoh P17H sched6H P6H opensP17 pSH powAnsH P6H bitsSpecs6H SP.contRows6H KSAliasOkH :=
  fun h ↦ opensP17H_ne (opensP17H_at.trans h.openings.symm)

/-- The last `BITS` class is the last projection class (the openings are not empty). -/
theorem bitsSpecsAt_getLast (os : List Open6Q) (P phys : List PE6) (p : Ptr) (h : os ≠ []) :
    (bitsSpecsAt os P phys p).getLast? = (projectionSpecsAt os phys).getLast? := by
  unfold bitsSpecsAt projectionSpecsAt
  exact List.getLast?_append_of_ne_nil _ (by simpa using h)

/-- **Negative** (`SlotsCoh`'s classes, RB-r1): the leader's `BITS` classes `bitsSpecs6` in the H(0) slot fail it
(the last projection class reads the leader's first stream cell, not H(0)'s). -/
theorem slotsCoh6H_specs_ne :
    ¬ SlotsCoh P17H sched6H (planOfH P17H) opensP17H pSH powAnsH (planOfH P17H) bitsSpecs6 SP.contRows6H
      KSAliasOkH :=
  fun h ↦ by
    have h1 := congrArg (fun l ↦ (List.getLast? l).map (fun S ↦ S.wc 0)) (congrFun h.specs default)
    rw [bitsSpecs6_at, bitsSpecsAt_getLast _ _ _ _ (by rw [opensP17_eq]; exact List.cons_ne_nil _ _),
      bitsSpecsAt_getLast _ _ _ _ (by rw [opensP17H_eq]; exact List.cons_ne_nil _ _)] at h1
    revert h1
    unfold projectionSpecsAt Multiproof.SmallCaps.physicalPlan
    rw [opensP17H_eq, opensP17_eq, Lvm6.planOfH_P17H_eq, Lvm6.planOf_P17_eq]
    decide +kernel

end Lvm6.Node.Dep

/-! ## The program tie -/

namespace Lvm6.Node.Dep

/-- **Positive** (`ProgTie` reads its slots): its body. -/
theorem progTie_def (prog : Lvm.Typed.Lay → Lvm.Loop.Program) (B : Lvm6.V.TyBase6) :
    ProgTie prog B ↔ B.Ti.Q = prog B.Ti.lay :=
  Iff.rfl

/-- **Negative** (`ProgTie` reads the program): a node program with another input count than `nK` is not the
deployed H(0) base's. -/
theorem progTie6H_nInK_ne :
    ¬ ProgTie (fun lay ↦ { progQ6H lay with nInK := nK + 1 }) Lvm6.V.base6H := fun h ↦ by
  unfold ProgTie at h
  have h1 := congrArg Lvm.Loop.Program.nInK h
  have h2 : Lvm6.V.base6H.Ti.Q.nInK = nK := by
    rw [Lvm6.V.base6H_Ti]
    simp only [Lvm6.Node.Ti.tiOfLH, progQ6H, Lvm.VF.toProgramF]
  rw [h2] at h1
  simp at h1

end Lvm6.Node.Dep

/-! ## R-B2: `PlanFacts` and `LeafCopy` -/

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **Positive** (`PlanFacts` reads its slots): its body. -/
theorem planFacts_iff {P : List PE6} {opens : List Open6Q} : PlanFacts P opens ↔
    streamOkL6 P = true ∧ opensOK P opens = true ∧ qOkS6 P opens 16 6 11 = true ∧ nodeStaticG P opens = true ∧
      qltData6 (signedFrom 0 P opens) lay6 = qltData6 P lay6 ∧
      ∀ o ∈ opens, ∀ j < o.t,
        ansLane6 (signedFrom 0 P opens) (o.pd0 + j / o.per) = ansLane6 P (o.pd0 + j / o.per) :=
  ⟨fun h ↦ by with_reducible exact ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ by with_reducible exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **Positive** (`LeafCopy` reads its program): its body. -/
theorem leafCopy_def (prog : Lay → Program) : LeafCopy prog ↔
    ∀ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec),
      Ti.Q = prog Ti.lay → Ti.Q.wf = true → Ti.Q.twinsOk = true → NoE3 Ti.Q Ti.lay → Ti.Ok →
      ReaddOk Ti.Q (memTi Ti L pw p) → TGoodE Ti L pw p → (memTi Ti L pw p).k (pbC + 1) = 1 →
      sigAtP (memTi Ti L pw p).k sigIl.sg = sigAt' (memTi Ti L pw p).k (sgC + 597) :=
  Iff.rfl

/-- **Positive** (satisfiable, leader): the leader's child plan `P6` and openings `opensP17` have the static facts
(`streamOkP17`, `opensOKP17`, `qOkSP17`, `nodeStaticB_true`, `table_kept`, `posLane_same`). -/
theorem planFacts6 : PlanFacts P6 opensP17 where
  stream := streamOkP17
  opensOk := opensOKP17
  queries := qOkSP17
  static := nodeStaticB_true
  table := table_kept
  lanes := fun _ ho _ hj ↦ posLane_same ho hj

/-- **Positive** (H(0), the four fields with an H(0) proof): the H(0) plan and openings have the stream, window,
query and static facts. The other two (`table`, `lanes`) are step 4's obligations. -/
theorem planFacts6H_static :
    streamOkL6 P6H = true ∧ opensOK P6H opensP17H = true ∧ qOkS6 P6H opensP17H 16 6 11 = true ∧
      nodeStaticG P6H opensP17H = true :=
  ⟨streamOkP17H, opensOKP17H, qOkSP17H, nodeStaticBH_true⟩

/-- **Positive** (`PlanFacts6H` reads the H(0) slots): it is `PlanFacts` at `planOfH P17H` and `opensP17H`. -/
theorem planFacts6H_def : PlanFacts6H ↔ PlanFacts (planOfH Lvm6.P17H) opensP17H := by
  unfold PlanFacts6H
  with_reducible exact Iff.rfl

/-- **Negative** (`PlanFacts` reads the openings): the leader's openings do not fit the H(0) plan. -/
theorem planFacts_opensP17_ne : ¬ PlanFacts (planOfH Lvm6.P17H) opensP17 := fun h ↦ by
  have h1 := h.opensOk
  rw [Lvm6.planOfH_P17H_eq, opensP17_eq, opensOK_eq_F] at h1
  exact absurd h1 (by decide +kernel)

/-- **Negative** (`PlanFacts` reads the plan): the H(0) openings do not fit the leader's plan. -/
theorem planFacts_P6_ne : ¬ PlanFacts (planOf Lvm6.P17) opensP17H := fun h ↦ by
  have h1 := h.opensOk
  rw [Lvm6.planOf_P17_eq, opensP17H_eq, opensOK_eq_F] at h1
  exact absurd h1 (by decide +kernel)

/-- Every third cell of a list (proof helper: the QLT entries' values in `tblOf`'s cells). -/
private def thirdsFK : List FK → List FK
  | _ :: _ :: c :: r => c :: thirdsFK r
  | _ => []

private theorem thirdsFK_tblOf :
    ∀ l : List (ℕ × ℕ × ℕ), thirdsFK (Lvm.QLink.tblOf l) = l.map (fun e ↦ Lvm.Loop.Build.kOf e.2.2)
  | [] => rfl
  | e :: l => by simp only [Lvm.QLink.tblOf, thirdsFK, List.map_cons, thirdsFK_tblOf l]

/-- **Negative** (`PlanFacts.table`, step 4): with the leader's openings on the H(0) plan, the
signed plan does not keep the QLT table (the entries' values differ). -/
theorem planFacts_table_opensP17_ne :
    qltData6 (signedFrom 0 (planOfH Lvm6.P17H) opensP17) lay6 ≠ qltData6 (planOfH Lvm6.P17H) lay6 := by
  intro h
  have h2 := congrArg thirdsFK h
  rw [qltData6, qltData6, thirdsFK_tblOf, thirdsFK_tblOf, Lvm6.planOfH_P17H_eq, opensP17_eq] at h2
  revert h2
  decide +kernel

/-- **Negative** (`PlanFacts.lanes`, step 4): with the leader's openings on the H(0) plan, the first
drawn position of the leader's second opening reads another answer lane in the signed plan. -/
theorem planFacts_lanes_opensP17_ne :
    ¬ ∀ o ∈ opensP17, ∀ j < o.t, ansLane6 (signedFrom 0 (planOfH Lvm6.P17H) opensP17) (o.pd0 + j / o.per) =
      ansLane6 (planOfH Lvm6.P17H) (o.pd0 + j / o.per) := by
  rw [Lvm6.planOfH_P17H_eq, opensP17_eq]
  intro h
  have hl : 1 < opensTabP17.length := by decide +kernel
  have hm : opensTabP17.getD 1 default ∈ opensTabP17 := by
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  have h1 := h _ hm 0 (by decide +kernel)
  rw [Nat.zero_div, Nat.add_zero] at h1
  revert h1
  decide +kernel

/-- **Positive** (satisfiable, leader): the leader's node program copies `σ_leaf` (`sigLeaf_of_tgoodE`). Known
limit: no kernel negative (a program without the copy needs a run of the circuit builder and a witness). -/
theorem leafCopy6 : LeafCopy progQ6 := fun Ti L pw p hQ hwf htw hE3 hok hrd hg hfl ↦
  sigLeaf_of_tgoodE Ti L pw p hQ hwf htw hE3 hok hrd hg hfl

/-- **Positive** (`LeafCopy6H` reads the H(0) program): it is `LeafCopy` at `progQ6H`. -/
theorem leafCopy6H_def : LeafCopy6H ↔ LeafCopy progQ6H := by
  unfold LeafCopy6H
  with_reducible exact Iff.rfl

end Lvm6.Node.Dep

/-! ## The decision -/

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open Lvm6.Node.Dep

/-- **Positive** (`DecAtH`): the H(0) decision is `DecAtWith` at `P6H`, `F6H … P17H`, `accOfH P17H`,
`semanticTraceH`. -/
theorem decAtH_with (typed : Lvm6.Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (B : Lvm6.V.TyBase6) (x : Hdr)
    (q : Stack) :
    DecAtH typed ring whir B x q = DecAtWith P6H (F6H typed ring whir P17H) (accOfH P17H) semanticTraceH B x q := by
  unfold DecAtH DecAtWith
  with_reducible rfl

end Lvm6.Node.Asm

/-! ## The compiled scheme, the certificate's obligations, link 7, S9′ -/

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal

/-- **Positive** (template): `schemeOf` is `schemeOfAt` at the leader's schedule map. -/
theorem schemeOf_at (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape) (vk : Digest) :
    schemeOf prog sh vk = schemeOfAt sched6 prog sh vk := by
  unfold schemeOf schemeOfAt toVAt toV
  with_reducible rfl

/-- **Positive** (`schemeOfH`): the H(0) scheme is `schemeOfAt` at `sched6H`. -/
theorem schemeOfH_at (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape) (vk : Digest) :
    schemeOfH prog sh vk = schemeOfAt sched6H prog sh vk := by
  unfold schemeOfH schemeOfAt toVAt toVH
  with_reducible rfl

/-- **Negative** (`schemeOfH`): at `P17H` its read widths are not those of the leader's `schemeOf` (they differ at read
`292`). -/
theorem schemeOfH_rw_ne (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest) :
    (schemeOfH prog P17H vk).rw ≠ (schemeOf prog P17H vk).rw := by
  intro h
  have : V.rwOf (sched6H P17H) 292 = V.rwOf (sched6 P17H) 292 := congrFun h 292
  revert this
  decide +kernel

/-- **Positive** (template): `Stmt.refines6` is `Refines6At` at the leader's schedule map. -/
theorem refines6_at (VS : Shape → SProg) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) :
    Stmt.refines6 VS prog = Refines6At sched6 VS prog := by
  unfold Stmt.refines6 Refines6At
  simp only [show ∀ (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape),
    schemeOf prog sh = schemeOfAt sched6 prog sh from fun prog sh ↦ funext (schemeOf_at prog sh)]

/-- **Positive** (satisfiable): the leader's instance of `Refines6At` holds (`refines6_asm`). -/
theorem refines6_asm_at (Φ : Phases) : Refines6At sched6 (VSasm Φ) (prog6 Φ) :=
  refines6_at (VSasm Φ) (prog6 Φ) ▸ refines6_asm Φ

/-- **Positive** (`Stmt.refines6H`): it is `Refines6At` at `sched6H`, `VSasmH`, `prog6H`, for all phases. -/
theorem refines6H_at : Stmt.refines6H =
    ∀ (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
      (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
      (whir : Shape → StackClaim6 → VerifierProgram Bool),
        Refines6At sched6H (VSasmH typed ring whir) (prog6H typed ring whir) := by
  unfold Stmt.refines6H Refines6At
  simp only [show ∀ (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape),
    schemeOfH prog sh = schemeOfAt sched6H prog sh from fun prog sh ↦ funext (schemeOfH_at prog sh)]


/-- **Positive** (`Stmt.VS_queriesH`): it is `QueriesAt` of `VSasmH` at `P17H`, for all phases. -/
theorem VS_queriesH_at : Stmt.VS_queriesH =
    ∀ (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
      (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
      (whir : Shape → StackClaim6 → VerifierProgram Bool), QueriesAt (VSasmH typed ring whir P17H) P17H := by
  unfold Stmt.VS_queriesH QueriesAt
  with_reducible rfl

/-- **Positive** (satisfiable; Δ6 swap, replacing the leader's `queriesAt_VSasm`): `VSasmH` meets `QueriesAt` at
`P17H` for all phases (`VS_queriesH_holds`). -/
theorem queriesAt_VSasmH (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) : QueriesAt (VSasmH typed ring whir P17H) P17H := by
  have h := VS_queriesH_holds
  rw [VS_queriesH_at] at h
  exact h typed ring whir

/-- **Negative** (the query bound): `P17H`'s bound is not the leader's (`3,294` against `3,340`). -/
theorem qS_P17H_ne : P17H.qS ≠ P17.qS := by decide

/-- **Positive** (template): `Open6` is `Open6At` at `P17` and `sched6`, field by field. -/
theorem open6_at (VS : Shape → SProg) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (EX : Digest → Proof → Log → Option Wit) (extX : XProg) :
    Open6 VS prog EX extX ↔ Open6At P17 sched6 VS prog EX extX :=
  ⟨fun h ↦ ⟨h.queries, h.refines, h.sound, h.wBranch, h.computes, h.size⟩,
    fun h ↦ ⟨h.queries, h.refines, h.sound, h.wBranch, h.computes, h.size⟩⟩

/-- **Positive** (`Open6At` reads its shape and schedule map): its body. -/
theorem open6At_iff (sh : Shape) (schedOf : Shape → List Item) (VS : Shape → SProg)
    (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (EX : Digest → Proof → Log → Option Wit)
    (extX : XProg) :
    Open6At sh schedOf VS prog EX extX ↔
      (∀ vk c π (H : ByteArray → Digest), ((VS sh vk c π).queries H).length ≤ sh.qS) ∧
      Refines (VS sh) (schemeV (schemeOfAt schedOf prog sh)) ∧
      (∀ vk, ∃ K : Lvm.FS.KCert (schemeOfAt schedOf prog sh vk) (Rel (accV (VS sh) vk)),
        Nonempty (Lvm.FS.Scheme.Fmt K) ∧ Lvm.FS.Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K) ∧
      (∀ c π L, isS π = false → EX c π L = RecursionFast.WitnessSending.decode π) ∧
      Computes extX EX fuel6 ∧ extX.body.size ≤ progCap :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **Positive** (`Open6H`): `Open6At` at `P17H` and the H(0) schedule map (negatives: `P17H_ne`,
`sched6H_P17H_ne`). -/
theorem open6H_def (VS : Shape → SProg) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (EX : Digest → Proof → Log → Option Wit) (extX : XProg) :
    Open6H VS prog EX extX = Open6At P17H sched6H VS prog EX extX := by
  unfold Open6H
  with_reducible rfl


/-- **Positive** (`Stmt.vsasmH_whirAt`): it is `WhirKeyAt` of `VSasmH` at `P17H`, for every instance map. -/
theorem vsasmH_whirAt_at : Stmt.vsasmH_whirAt =
    ∀ inst : Hdr → Ty.TyInst6,
      V.WhirKeyAt (fun w ↦ VSasmH (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 w) P17H := by
  unfold Stmt.vsasmH_whirAt V.WhirKeyAt
  with_reducible rfl

/-- **Positive** (template, satisfiable; Δ6 swap, replacing the leader's `whirKey_P17`): link 7 at `P17H` is
`WhirKeyAt` of `VSasmH`, and holds (`vsasmH_whirAt_holds`). -/
theorem whirKeyH (inst : Hdr → Ty.TyInst6) :
    V.WhirKeyAt (fun w ↦ VSasmH (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 w) P17H := by
  have h := vsasmH_whirAt_holds
  rw [vsasmH_whirAt_at] at h
  exact h inst

/-- **Positive** (`Stmt.vsasmH_whirAt`): in S9′'s names, V's phases `V.typedV inst`, `ringPhase6`, `V.whirV`. -/
theorem vsasmH_whirAt_V : Stmt.vsasmH_whirAt =
    ∀ inst : Hdr → Ty.TyInst6,
      VSasmH (V.typedV inst) ringPhase6 V.whirV P17H = VSasmH (V.typedV inst) ringPhase6 (whirAt Whir.whirP) P17H := by
  unfold Stmt.vsasmH_whirAt V.typedV V.whirV
  with_reducible rfl

/-- **Positive** (link 7's right side): the program of `VSasmH` with the shape-keyed opening is the program of the
certificate's H(0) phases `phasesWH inst` (those of `Stmt.phaseSpecsWH`). -/
theorem prog6H_whirAt (inst : Hdr → Ty.TyInst6) :
    prog6H (V.typedV inst) ringPhase6 (whirAt Whir.whirP) = prog6 (V.phasesWH inst) := by
  unfold prog6H V.phasesWH V.typedV
  with_reducible rfl

/-- **Positive** (link 7 at H(0)): `P17H` has `P17`'s opening constants, so `whirAt whirP` is `whirP` there. -/
theorem openKey_P17H : openKey P17H = true := by decide

open Lvm6.V

/-- The H(0) instance at the deployed base is the guard-generic one at the H(0) guard. -/
theorem inst6H_deployed (h : guard6H = true) :
    inst6H base6H (guard6H_ok h) = inst6G guard6HG guard6HG_ok base6H (guard6H_G ▸ h) := by
  rw [inst6H_with]
  unfold inst6G
  rfl

/-- **Positive** (`Stmt.node6VH_final`): its body, S9′'s `Stmt.node6VH` at the deployed H(0) base. -/
theorem node6VH_final_def : Stmt.node6VH_final =
    ∀ h : guard6H = true,
      Stmt.node6VH
        (fun _ ↦ Multiproof.SmallCaps.layeredVSH (V.typedV (inst6H base6H (guard6H_ok h))) ringPhase6 V.whirV)
        (rest6H base6H (guard6H_ok h))
        (fun q ↦ Multiproof.SmallCaps.childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q)) Node.Asm.σlOfS := by
  unfold Stmt.node6VH_final Stmt.node6VH_deployed
  with_reducible rfl

/-- **Positive** (`Stmt.node6VH_final`): it is S9′ at R-A's guard-generic instance and relation at the H(0) guard
`guard6HG` and rows `contRows6H`. -/
theorem node6VH_final_G : Stmt.node6VH_final ↔
    ∀ h : guard6H = true,
      Stmt.node6VH_deployed (inst6G guard6HG guard6HG_ok base6H (guard6H_G ▸ h))
        (rest6G SP.contRows6H guard6HG guard6HG_ok base6H (guard6H_G ▸ h)) := by
  unfold Stmt.node6VH_final
  refine forall_congr' fun h ↦ ?_
  rw [inst6H_deployed h, rest6H_deployed h]

end Lvm6

/-! ## R-B2: the generic node theorem's statement at its two instances -/

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open Lvm6.Node.Dep Lvm6.V

/-- **Positive** (the reader): the leader's stack reader `trOfS` is `physicalTrace` of the stack's words, the form
`Stmt.nodeFactsG` concludes with. -/
theorem trOfS_reader : trOfS = fun q ↦ physicalTrace (wsS q) := by
  funext q
  rw [trOfS, physicalPlan_eq]
  rfl

/-- **Positive** (`Stmt.nodeFactsG` at H(0)): the generic statement at the deployed H(0) guard's facts, slots
(`slotsCoh6H`) and program (`progTie6H`) gives `NodeFacts6H` with the H(0) reader `trOfSH`, from the two step-4
obligations `PlanFacts6H` and `LeafCopy6H`. -/
theorem nodeFactsG_H (hG : Stmt.nodeFactsG) (hF : PlanFacts6H) (hL : LeafCopy6H)
    (typed : Lvm6.Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (h : guard6H = true)
    (x : Hdr) (q : Stack) (hb : x.b = 1) (hr : rest6H base6H (guard6H_ok h) x q)
    (hdec : DecAtH typed ring whir base6H x q) :
    NodeFacts6H typed ring whir trOfSH σOfS σlOfS x q := by
  have htr : trOfSH = fun q ↦ physicalTraceH (wsS q) := funext trOfSH_eq
  rw [nodeFacts6H_at, htr]
  rw [rest6H_with] at hr
  rw [decAtH_with] at hdec
  have hS := slotsCoh6H
  have hP := progTie6H
  unfold Stmt.nodeFactsG at hG
  unfold SlotsCoh6H at hS
  unfold ProgTie6H at hP
  unfold PlanFacts6H at hF
  unfold LeafCopy6H at hL
  with_reducible exact (hG base6H ((staticOk6H_at base6H).mp (guard6H_ok h)) hS hP hF hL
    (F6H typed ring whir P17H) (accOfH P17H) semanticTraceH physicalTraceH x q hb hr hdec)

end Lvm6.Node.Asm
