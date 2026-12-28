-- New for every H(0) (Δ6 R-C, statements only): the deployed H(0) wiring and the leader's certificate route
-- (route (b)) at H(0), as instances of the generic R-C templates (`SmallCapsVerifierAt`): the H(0) verifier, its
-- bridge to S9′'s verifier, the route's statements at H(0), the named obligations on the H(0) extractor IR and the
-- ship's submission and certificate. Prop-valued
-- definitions: no proof here. Additive: no existing definition changes; `Solution` is untouched.
import SmallCapsVerifierAt
import Lvm6VGuardAtH
import Lvm6NodeFactsAtH
import Lvm6StmtH
import Lvm6VPhiP6H

/-!
# The deployed H(0) wiring and certificate route (Δ6 R-C, route (b))

* **`fastVerifierH`**: behind the closed H(0) guard `guard6H`, the decoder at `layoutH`, deciding by `FBH` at the
  deployed instance; it is `fastVerifierAt` at the H(0) slots (layout `layoutH`, schedule map `sched6H`, decision
  `FBH`, guard `guard6HG` with `guard6HG_ok`, base `base6H`, class table `phiFast6H`, shape `P17H`), proved
  (`fastVerifierH_at`). It is written out, not defined as the template, because the compiled template evaluates its
  guard `g B` on every call; `guard6H` is an arity-0 constant, evaluated once at start-up.
* **`Stmt.fastVerifierH_on`** (← `fastVerifier_on`), **`Stmt.deployedBridgeH`**: behind `guard6H`, `fastVerifierH`
  is S9′'s `layeredVSH (V.typedV (inst6H base6H _)) ringPhase6 V.whirV`, and `VwithS fastVerifierH` its `Vwith`.
* **The route at H(0)**, each the template at the H(0) slots: **`Stmt.expanded_acceptsH`** (wire `fastVerifierH`,
  raw `VSasmH` at the deployed instance, `RawOfAt layoutH`), **`layeredWitnessH`** and **`LayeredEdenLawH irH`**
  (`sched6H`, `P17H`, `PhasesFollowH`, the H(0) child reader `childFromPhysicalH (trOfSH q) (σOfS q)`),
  **`Stmt.layered_final_onH irH K`** (for the H(0) knowledge certificate `K` of the raw program's scheme, step 5's),
  **`Stmt.layered_final_offH`**, **`Stmt.layered_queriesH`** (`qVlvm`, as `runSmallCaps_cost`), and
  **`Stmt.layeredCertifiedH`** (← `layeredCertifiedWith`).
* **`extractLayeredH irH`**, **`IrOkH irH`**, **`ShipObligH irH`**: the H(0) extractor at step 6's IR `irH` (a
  parameter) and the named obligations on `irH`, discharged before the ship: `IrOkH` (`dispatch`, `size`,
  `computes`) and the extraction law `LayeredEdenLawH irH`.
* **`submissionShipH irH`**, **`Stmt.shipCertifiedH irH`**: what the swapped `Solution` deploys and its certificate.

C4's dev-only `submissionHQ` (`SmallCapsHQ`, removed in the swap) kept the leader's extractor `extractLayered`,
whose search read the leader's `fastVerifier` and whose program dispatched at the leader's packed size, so no
soundness statement about it was provable at H(0). The ship is `submissionShipH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The H(0) verifier shape** (`shV6` at H(0)): `toVAt sched6H P17H`, an arity-0 constant, so the compiled
verifier computes it once. -/
def shVH : V.VShape := toVAt sched6H P17H

/-- **The H(0) verifier**: behind the H(0) guard `guard6H` (an arity-0 constant, evaluated once at start-up), the
SmallCaps decoder at the layout `layoutH` over the verifier shape `shVH` (`toVAt sched6H P17H`), deciding by `FBH`
at the deployed instance `inst6FH base6H _`, the class table `phiFast6H` and the shape `P17H`; without the guard it
rejects.
It is the template `fastVerifierAt` at the H(0) slots (`fastVerifierH_at`). -/
def fastVerifierH : SProg := fun vk c p ↦
  if h : guard6H = true then
    runSmallCapsFastL layoutH shVH (FBH (inst6FH base6H (guard6H_ok h)) phiFast6H P17H) vk c p
  else .ret false

/-- **`fastVerifierH` is the template at the H(0) slots**: the layout `layoutH`, the schedule map `sched6H`, the
decision `FBH`, the guard `guard6HG` (`guard6H` is `guard6HG base6H`) with its facts `guard6HG_ok`, the base `base6H`,
the class table `phiFast6H` and the shape `P17H`. -/
theorem fastVerifierH_at :
    fastVerifierH = fastVerifierAt layoutH sched6H FBH guard6HG guard6HG_ok base6H phiFast6H P17H := by
  have hg : guard6H = guard6HG base6H := by
    unfold guard6H guard6HG
    rfl
  funext vk c p
  unfold fastVerifierH shVH fastVerifierAt
  by_cases h : guard6H = true
  · have hG : guard6HG base6H = true := hg ▸ h
    have hi : inst6FG guard6HG guard6HG_ok base6H hG = inst6FH base6H (guard6H_ok h) := by
      unfold inst6FG inst6FH inst6FOf inst6H inst6Of
      rfl
    rw [dite_eq_left h, dite_eq_left hG, hi]
  · rw [dite_eq_right h, dite_eq_right (hg ▸ h)]

/-- **R-C, the H(0) verifier is S9′'s** (statement; `fastVerifier_on` at H(0)): behind the H(0) guard, `fastVerifierH`
is `layeredVSH` at V's typed phase of the deployed instance `inst6H base6H _`, ring switching and V's opening. -/
def Stmt.fastVerifierH_on : Prop :=
  ∀ h : guard6H = true, fastVerifierH = layeredVSH (V.typedV (inst6H base6H (guard6H_ok h))) ringPhase6 V.whirV

/-- **R-C, the deployed bridge** (statement): behind the H(0) guard, the deployed verifier `VwithS fastVerifierH` is
the contract's `Vwith` of S9′'s verifier at the deployed instance. -/
def Stmt.deployedBridgeH : Prop :=
  ∀ h : guard6H = true,
    VTw.VwithS fastVerifierH = Vwith (layeredVSH (V.typedV (inst6H base6H (guard6H_ok h))) ringPhase6 V.whirV)

/-- **The H(0) extractor** at the H(0) extractor IR `irH`: `extractLayeredWith` at the H(0) verifier and `irH`'s
denotation (the leader's `extractLayered` at the H(0) slots). -/
def extractLayeredH (irH : XIR) : Digest → Proof → Log → Option Wit :=
  extractLayeredWith fastVerifierH (Eden mem6 mpwX irH)

/-- **The named hypotheses on the H(0) extractor IR** (`IrOk` at the H(0) layout and verifier). -/
abbrev IrOkH (irH : XIR) : Prop := IrOk layoutH fastVerifierH irH

/-! ## The leader's route at H(0) -/

/-- **R-C, `expanded_accepts` at H(0)** (statement): behind the H(0) guard, a proof `fastVerifierH` accepts on a log
has a raw proof at the H(0) layout (`RawOfAt layoutH`) that the raw verifier `VSasmH` at the deployed instance, ring
switching and the certificate's opening accepts at `P17H` on the same log. -/
def Stmt.expanded_acceptsH : Prop :=
  Stmt.expanded_acceptsAt (RawOfAt layoutH) (guard6H = true) fastVerifierH
    (fun g ↦ VSasmH (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP) P17H)

/-- **The H(0) extraction witness** (`layeredWitness` at H(0)): `layeredWitnessAt` at `P17H` and the H(0) child read
off the stack (`childFromPhysicalH (trOfSH q) (σOfS q)`, S9′'s child reader). -/
noncomputable def layeredWitnessH : OpeningIface → Digest → List UInt8 → List Ev → Wit :=
  layeredWitnessAt P17H fun q ↦ childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q)

/-- **R-C, `LayeredEdenLaw` at H(0)** (the extraction law of the H(0) extractor IR `irH`): `LayeredEdenLawAt` at
`RawOfAt layoutH`, the H(0) schedule map and shape, phases following H(0) (`PhasesFollowH _ P17H`) and
`layeredWitnessH`. -/
def LayeredEdenLawH (irH : XIR) : Prop :=
  LayeredEdenLawAt (RawOfAt layoutH) sched6H P17H (fun Φ ↦ PhasesFollowH Φ P17H) layeredWitnessH irH

/-- **R-C, `layered_final_on` at H(0)** (statement): under `LayeredEdenLawH irH`, behind the H(0) guard, the canonical
H(0) submission extracts every proof it accepts on a log within `logCap` of potential below `1` under `K`. `K` is the
H(0) knowledge certificate of the raw program's scheme (`layeredCert` at H(0), built from the H(0) phase facts in the
proof step that discharges this statement). -/
def Stmt.layered_final_onH (irH : XIR)
    (K : ∀ (vk : Digest) (g : guard6H = true), Lvm.FS.KCert
      (schemeOfH (prog6H (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP)) P17H vk)
      (Rel (accV fastVerifierH vk))) : Prop :=
  Stmt.layered_final_onAt K (LayeredEdenLawH irH) (canonicalLayeredAt fastVerifierH irH)

/-- **R-C, `layered_final_off` at H(0)** (statement): without the H(0) guard, the canonical H(0) submission at every
extractor IR extracts every proof it accepts. -/
def Stmt.layered_final_offH : Prop :=
  ∀ irH : XIR, Stmt.layered_final_offAt (guard6H = true) (canonicalLayeredAt fastVerifierH irH)

/-- **R-C, `layered_queries` at H(0)** (statement): `fastVerifierH` asks at most `qVlvm` queries (the contract's
bound, as the leader's `runSmallCaps_cost`; not `P17H.qS`). -/
def Stmt.layered_queriesH : Prop := Stmt.layered_queriesAt fastVerifierH

/-- **What the ship needs of the H(0) extractor IR**, discharged before the ship: the named hypotheses `IrOkH irH`
and the extraction law `LayeredEdenLawH irH`. -/
def ShipObligH (irH : XIR) : Prop :=
  IrOkH irH ∧ LayeredEdenLawH irH

/-- **The ship's submission** (what the swapped `Solution` deploys): `submissionLayeredAt` at the H(0) verifier and
the H(0) extractor IR `irH`. -/
def submissionShipH (irH : XIR) : Submission := submissionLayeredAt fastVerifierH irH

/-- **R-C, the ship's certificate** (statement; `layeredCertified` at H(0)): the certificate of `submissionShipH irH`
against `declared6` (the rendered claim, `Solution.declared_eq`). -/
def Stmt.shipCertifiedH (irH : XIR) : Prop := CertificateR declared6 (submissionShipH irH)

/-- **R-C, `layeredCertifiedWith` at H(0)** (statement): for every extractor IR meeting the named hypotheses `IrOkH`,
its extraction law gives the certificate of the ship's submission (`Stmt.layeredCertifiedAt` at H(0)). -/
def Stmt.layeredCertifiedH : Prop :=
  ∀ irH : XIR, IrOkH irH → Stmt.layeredCertifiedAt (LayeredEdenLawH irH) fastVerifierH irH

end Multiproof.SmallCaps
