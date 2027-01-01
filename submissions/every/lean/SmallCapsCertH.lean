-- Wave 1A deployed wiring and certificate route over generic `SmallCapsVerifierAt` (ZERO edits to `SmallCapsVerifierAt`).
import SmallCapsVerifierAt
import Lvm6VGuardAtH
import Lvm6NodeFactsAtH
import Lvm6StmtH
import Lvm6VPhiP6H
import Lvm6VM2KH

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The Wave 1A verifier shape** (`toVAt sched6H P17H`, arity-0 constant). -/
def shVH : V.VShape := toVAt sched6H P17H

/-- **The deployed Wave 1A verifier**: behind `guard6H` and `regsOk6H` (arity-0 constants), `runSmallCapsFastL layoutH shVH`
deciding by `FBHX` (factored regions + `m2B` kernels) at `inst6FH base6H _`, `phiFast6H`, `P17H`. -/
def fastVerifierH : SProg := fun vk c p ↦
  if h : guard6H = true then
    if regsOk6H = true then
      runSmallCapsFastL layoutH shVH (FBHX (inst6FH base6H (guard6H_ok h)) phiFast6H P17H) vk c p
    else
      runSmallCapsFastL layoutH shVH (FBH (inst6FH base6H (guard6H_ok h)) phiFast6H P17H) vk c p
  else .ret false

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
    by_cases hr : regsOk6H = true
    · rw [if_pos hr, FBHX_eq (inst6FH base6H (guard6H_ok h)) (fun _ => hr)]
    · rw [if_neg hr]
  · rw [dite_eq_right h, dite_eq_right (hg ▸ h)]

def Stmt.fastVerifierH_on : Prop :=
  ∀ h : guard6H = true, fastVerifierH = layeredVSH (inst6H base6H (guard6H_ok h)) V.whirV

def Stmt.deployedBridgeH : Prop :=
  ∀ h : guard6H = true,
    VTw.VwithS fastVerifierH = Vwith (layeredVSH (inst6H base6H (guard6H_ok h)) V.whirV)

def extractLayeredH (irH : XIR) : Digest → Proof → Log → Option Wit :=
  extractLayeredWith fastVerifierH (Eden mem6 mpwX irH)

abbrev IrOkH (irH : XIR) : Prop := IrOk layoutH fastVerifierH irH

def Stmt.expanded_acceptsH : Prop :=
  Stmt.expanded_acceptsAt (RawOfAt layoutH) (guard6H = true) fastVerifierH
    (fun g ↦ VSasmH (inst6H base6H (guard6H_ok g)) (whirAt Whir.whirP) P17H)

noncomputable def layeredWitnessH : OpeningIface → Digest → List UInt8 → List Ev → Wit :=
  layeredWitnessAt P17H fun q ↦ childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q)

def LayeredEdenLawH (irH : XIR) : Prop :=
  LayeredEdenLawAt (RawOfAt layoutH) sched6H P17H (fun Φ ↦ PhasesFollowH Φ P17H) layeredWitnessH irH

def Stmt.layered_final_onH (irH : XIR)
    (K : ∀ (vk : Digest) (g : guard6H = true), Lvm.FS.KCert
      (schemeOfH (prog6H (inst6H base6H (guard6H_ok g)) (whirAt Whir.whirP)) P17H vk)
      (Rel (accV fastVerifierH vk))) : Prop :=
  Stmt.layered_final_onAt K (LayeredEdenLawH irH) (canonicalLayeredAt fastVerifierH irH)

def Stmt.layered_final_offH : Prop :=
  ∀ irH : XIR, Stmt.layered_final_offAt (guard6H = true) (canonicalLayeredAt fastVerifierH irH)

def Stmt.layered_queriesH : Prop := Stmt.layered_queriesAt fastVerifierH

def ShipObligH (irH : XIR) : Prop :=
  IrOkH irH ∧ LayeredEdenLawH irH

def submissionShipH (irH : XIR) : Submission := submissionLayeredAt fastVerifierH irH

def Stmt.shipCertifiedH (irH : XIR) : Prop := CertificateR declared6 (submissionShipH irH)

def Stmt.layeredCertifiedH : Prop :=
  ∀ irH : XIR, IrOkH irH → Stmt.layeredCertifiedAt (LayeredEdenLawH irH) fastVerifierH irH

end Multiproof.SmallCaps
