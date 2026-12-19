-- New for every H(0) (Δ6 R-A): controls of the guard-generic R-A objects (`Lvm6VGuardAt`) and their H(0)
-- instances (`Lvm6VGuardAtH`): the leader's objects and the H(0) ones are each an instance of one template.
import Lvm6VGuardAtH
import Lvm6ControlsGuardH
import Lvm6ControlsHeadH
import Lvm6LayP
import Lvm6NodeAsmR
import Lvm6NodeAux
import Lvm6NodeBitsSound
import Lvm6NodeCells
import Lvm6NodeLayF
import Lvm6NodeReaders
import Lvm6NodeV
import Lvm6P17MemoS
import Lvm6SpPhase
import Lvm6TyFollows
import Lvm6TyStmt
import Lvm6VGuard
import Lvm6VQueries
import Lvm6WhirBack
import Lvm6WhirCommit
import Lvm6WhirFollow
import Lvm6XCorrect
import SmallCapsCertPfH

/-!
# Controls of the R-A templates (Δ6 R-A)

Each template was instantiated twice, at the leader's slots and at the H(0) slots; at the Δ6 swap the leader's
definitions went, and their instances with them (the H(0) instances stay). Both are proved by
`unfold; with_reducible rfl`, or field by field for the structures. The negatives are the slots' own `≠ leader` facts.

* **`StaticOk6At`**: `staticOk6H_at` (`Lvm6VGuardAtH`); `Deployed6At`:
  `deployed6H_at` (`Lvm6ControlsGuardH`). Negatives for the slots: `P6H_ne` (plan),
  `ksAlias_not_H` (`KS` alias row), `projectionSpecs6H_wc_ne` and `posSpec6H_wc_ne` (`BITS` classes).
* **`inst6G`, `inst6FG`, `rest6G`** (`rest6G_rows`: it reads its rows). **`inst6Of`, `inst6FOf`, `rest6Of`**: the H(0)
  `inst6H`, `inst6FH`, `rest6H` at the facts (`inst6H_with`, `inst6FH_with`, `rest6H_with`). The deployed H(0)
  verifier's instance and relation are the guard-generic ones at `guard6HG` (`inst6FH_deployed`, `rest6H_deployed`).
* **`SGood6At`**: `sGood6_with` (the leader's `SP.SGood6` at `contRows6`), `sGood6At_def` (it reads its rows).
  The H(0) relation is `SGood6H` (at `contRows6H`, by definition). Negative: `contRows6H_ne`.
* **`phasesWWith`, `PhaseSpecsWith`**: `phasesWH_with`, `phaseSpecsWH_with`, and **`phaseSpecsWH_at`**: the H(0)
  instance of the statement template holds (step 5's `phaseSpecsWH_proof`), so the template is satisfiable. The tree
  programs differ (`treeOpsH_ne`), and so do the rows (`contRows6H_ne`). Known limit: `Stmt.phaseSpecsWH` has no
  negative of its own (no wrong slot is shown to fail it); its slots are pinned by `phaseSpecsWH_with`, and its `rows`
  reading by `sGood6At_def`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Typed Lvm6.Node.Dep

/-! ## The guard's facts -/

/-! ## The instance and `rest` -/

/-- **Positive** (template): the leader's sponge relation is `SGood6At` at the leader's rows `contRows6`. -/
theorem sGood6_with : SP.SGood6 = SGood6At SP.contRows6 := by
  funext q
  unfold SP.SGood6 SP.LinkRel SGood6At
  with_reducible rfl

/-- **Positive** (`inst6H`): the H(0) instance is `inst6Of` at the H(0) facts. -/
theorem inst6H_with (B : TyBase6) (o : StaticOk6H B) : inst6H B o = inst6Of B ((staticOk6H_at B).mp o) := by
  unfold inst6H inst6Of
  with_reducible rfl

/-- **Positive** (`inst6FH`): the H(0) array-read instance is `inst6FOf` at the H(0) facts. -/
theorem inst6FH_with (B : TyBase6) (o : StaticOk6H B) : inst6FH B o = inst6FOf B ((staticOk6H_at B).mp o) := by
  unfold inst6FH inst6FOf inst6H inst6Of
  with_reducible rfl

/-- **Positive** (`rest6H`): the H(0) `rest` is `rest6Of` at the H(0) rows and facts. -/
theorem rest6H_with (B : TyBase6) (o : StaticOk6H B) :
    rest6H B o = rest6Of SP.contRows6H B ((staticOk6H_at B).mp o) := by
  unfold rest6H SGood6H rest6Of
  rw [inst6H_with]

/-- **Positive** (deployed H(0) guard): `guard6H` is `guard6HG` at the deployed base. -/
theorem guard6H_G : guard6H = guard6HG base6H := by
  unfold guard6H guard6HG
  with_reducible rfl

/-- **Positive** (deployed H(0) instance): the H(0) instance `inst6FH` is the guard-generic one at the
H(0) guard. -/
theorem inst6FH_deployed (h : guard6H = true) :
    inst6FH base6H (guard6H_ok h) = inst6FG guard6HG guard6HG_ok base6H (guard6H_G ▸ h) := by
  rw [inst6FH_with]
  unfold inst6FG
  rfl

/-- **Positive** (deployed H(0) relation; RA-r1, A's S1 and B's S1): the relation at the deployed H(0) base is the
guard-generic one at the H(0) guard and the H(0) rows `contRows6H`. This pins `rest6G`'s rows slot at H(0); with
`rest6_with` (rows `contRows6`) and `contRows6H_ne`, a `rest6G` that ignores its rows fails one of the two. -/
theorem rest6H_deployed (h : guard6H = true) :
    rest6H base6H (guard6H_ok h) = rest6G SP.contRows6H guard6HG guard6HG_ok base6H (guard6H_G ▸ h) := by
  rw [rest6H_with]
  unfold rest6G
  with_reducible rfl

/-- **Positive** (`rest6G` reads its rows; Δ6 swap, replacing the leader instance `rest6_with`): the relation behind
the guard is the sponge relation over `rows` and the typed relation, so with `sGood6At_def`, `rest6H_deployed` (rows
`contRows6H`) and `contRows6H_ne`, a `rest6G` that ignores its rows or reads the leader's is caught. -/
theorem rest6G_rows (rows : List ℕ) (g : TyBase6 → Bool)
    (ok : ∀ B, g B = true → StaticOk6At powAnsH (Lvm6.Q.planOfH Lvm6.P17H) bitsSpecs6H regsOfH KSAliasOkH B)
    (B : TyBase6) (h : g B = true) (x : Hdr) (q : Stack) :
    rest6G rows g ok B h x q ↔ SGood6At rows q ∧ Ty.TGood6 (inst6Of B (ok B h) x) q :=
  Iff.rfl

/-- **Positive** (`SGood6At` reads its rows): the sponge link of `SGood6At rows` continues over `rows`, not over a
fixed row list. -/
theorem sGood6At_def (rows : List ℕ) (q : Stack) :
    SGood6At rows q ↔ KB.RegionValidB 12 (SP.spOf q) ∧ Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) ∧
      Lvm.KG.SpongeLink 12 rows (SP.spOf q) (fun i l ↦ SP.yOf q l i)
        (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (SP.mOf q) (SP.xOf q)) := by
  unfold SGood6At
  with_reducible exact Iff.rfl

/-- **Negative** (the rows): H(0)'s continuation rows are not the leader's (`2,966 + 62` against `3,020 + 62`). -/
theorem contRows6H_ne : SP.contRows6H ≠ SP.contRows6 := by
  intro h
  have := congrArg List.length h
  simp [SP.contRows6H, SP.contRows6] at this

/-! ## The phases -/

/-- **Positive** (`phasesWH`): the H(0) certificate phases are `phasesWWith` at `treeProgS6H`, `spongePhaseH`. -/
theorem phasesWH_with (inst : Hdr → Ty.TyInst6) :
    phasesWH inst = phasesWWith K.treeProgS6H SP.spongePhaseH inst := by
  unfold phasesWH phases6H phasesWWith
  with_reducible rfl

/-- **Positive** (`Stmt.phaseSpecsWH`): the H(0) statement is `PhaseSpecsWith` at the H(0) programs and rows. -/
theorem phaseSpecsWH_with (inst : Hdr → Ty.TyInst6) :
    Stmt.phaseSpecsWH inst = PhaseSpecsWith K.treeProgS6H SP.spongePhaseH SP.contRows6H inst := by
  unfold Stmt.phaseSpecsWH PhaseSpecsWith SGood6H
  rw [phasesWH_with]

/-- **Positive** (satisfiable; Δ6 swap, replacing the leader instance `phaseSpecsW_at`): the H(0) instance of the
statement template holds (it is step 5's `phaseSpecsWH_proof`), so the template is satisfiable. -/
theorem phaseSpecsWH_at (inst : Hdr → Ty.TyInst6) :
    PhaseSpecsWith K.treeProgS6H SP.spongePhaseH SP.contRows6H inst := by
  rw [← phaseSpecsWH_with]
  exact phaseSpecsWH_proof inst

end Lvm6.V
