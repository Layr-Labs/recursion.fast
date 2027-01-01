-- Wave 1A (RideH1 + FROB6 + P17 WHIR): specification-level H(0) head embedded cleanly in `Phases`.
import Lvm6KLayerH
import Lvm6KProgS6
import Lvm6RideH1Prog
import Lvm6AsmFrob6
import Lvm6SpH
import Lvm6AsmSpec
import Lvm6QDriveV
import SmallCapsLayoutH

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack

/-- Rows 6–8 at H(0) (kept for `Lvm6KTreeSpecH` / `Lvm6RideH1Spec` helper lemmas). -/
def kHead6H (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  treeLayersH (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output) >>= fun claim ↦
  pure ⟨lanes, claim⟩

def treeProgH (κ : ℕ) : VerifierProgram TreeOut :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (κ - 2) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  kHead6H (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 κ hd.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩

def treeProgS6H (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if TreeShapeOK sh then
    if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
      treeProgH (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
    else VerifierProgram.fail
  else VerifierProgram.fail

end Lvm6.K

namespace Lvm6.QK

def treeItemsH (κ : ℕ) : List Lvm6.Item :=
  Lvm6.Shape.treePartH { Lvm6.P18 with logN := κ - 1, κ := κ, layers := 24, treeNoRmfe := true }

end Lvm6.QK

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier RecursionFast Lvm.T Lvm.E2V

/-- **Wave 1A batch-only ring phase** over already-placed claims (`c0 :: fcl :: st = placeCFrob fcl (c0 :: st)`). -/
noncomputable def batchOnly6L (sh : Shape) (_sl : List SliceClaim) (cs : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (Lvm6.AsmFrob6.batchOK sh) >>= fun _ ↦
    e2Sep >>= fun _ ↦ e2Sample sh.gRing >>= fun lam ↦ pure (Ring.batch lam cs)

theorem batchOnly6L_eq_S (sh : Shape) (sl : List SliceClaim) (c0 fcl : StackClaim6) (st : List StackClaim6) :
    batchOnly6L sh sl (c0 :: fcl :: st) = Lvm6.AsmFrob6.batchOnly6S sh fcl (c0 :: st) := by
  unfold batchOnly6L Lvm6.AsmFrob6.batchOnly6S
  rw [Lvm6.AsmFrob6.batchOnly6_eq]
  simp only [bind_assoc, pure_bind, Lvm6.QC.Frob6.placeCFrob]
  rfl

/-- **Wave 1A unified middle phase** (`rideBodyH1` wrapped as `TreeOut`, returning `fcl :: st`). -/
noncomputable def treePhaseH1 (inst : Hdr → Ty.TyInst6) (sh : Shape) (x : Hdr) : VerifierProgram TreeOut :=
  if sh.M = 22 ∧ sh.logN = 17 then
    Lvm6.RideH1.rideBodyH1 (inst x).Ti (inst x).pw (inst x).acc SP.contRows6H x.h >>= fun out ↦
      pure ⟨⟨[], 0⟩, out.1 :: out.2⟩
  else VerifierProgram.fail

/-- **The Wave 1A phases** embedded in `Phases`:
`commit6`, `treePhaseH1 inst`, trivial `sponge` & `typed`, `batchOnly6L`, and `whir`. -/
noncomputable def phases6H (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) : Phases :=
  ⟨commit6, treePhaseH1 inst, fun _ _ ↦ pure ⟨⟨[], 0⟩, []⟩, fun _ _ ↦ pure [], batchOnly6L, whir⟩

/-- **The composed Wave 1A verifier program** of header bytes `x`: `prog6` of `phases6H`. -/
noncomputable def prog6H (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (vk : Digest) (x : List UInt8) :
    VerifierProgram Bool :=
  prog6 (phases6H inst whir) sh vk x

/-- **V1's decision for `prog6H`**: replay `prog6H` on the transcript read off `π` (`F6` at `toVH`). -/
noncomputable def F6H (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (vk : Digest) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (prog6H inst whir sh vk ((Lvm.Replay.bl π).take (V.hdrLen (toVH sh))))
    (acc.map (V.NV.val π)).reverse

/-- **`V_S` for `prog6H`**: V1's front over the Wave 1A schedule (`toVH`) with the decision `F6H`. -/
noncomputable def VSasmH (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) : SProg :=
  fun vk c π ↦ V.VS6 (toVH sh) (F6H inst whir sh vk) vk c π

/-- **Each phase follows its part of `sched6H sh`** (Wave 1A: `commitPart`, `midItemsH1`, `[]`, `[]`,
`[.B, .G sh.gRing]`, `openPart`). -/
structure PhasesFollowH (Φ : Phases) (sh : Shape) : Prop where
  commit : Follows (Φ.commit sh) (opsOf sh.levs sh.commitPart)
  tree : ∀ x, Follows (Φ.tree sh x) (opsOf sh.levs Lvm6.RideH1.midItemsH1)
  sponge : ∀ x, Follows (Φ.sponge sh x) []
  typed : ∀ x, Follows (Φ.typed sh x) []
  ring : ∀ sl st, Follows (Φ.ring sh sl st) (opsOf sh.levs [.B, .G sh.gRing])
  whir : ∀ cl, Follows (Φ.whir sh cl) (opsOf sh.levs sh.openPart)

end Lvm6

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-- **The transcript `VS6`'s decision reads** of a Wave 1A proof (`accOf` over `sched6H sh`). -/
def accOfH (sh : Lvm6.Shape) (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π sh.levs tr).walk sh.levs (Lvm6.sched6H sh) (ns0 sh (aOf tr 1), 2)).1.acc

end Lvm6.Q
