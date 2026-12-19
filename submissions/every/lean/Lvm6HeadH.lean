-- New for every H(0) (Δ5 C1): the specification-level H(0) head: the tree program over `treeLayersH`, the
-- phases and the composed program with the H(0) tree and sponge, V1's decision and front at `toVH`, the trace's
-- decision reads over `sched6H`.
import Lvm6KLayerH
import Lvm6SpH
import Lvm6KProgS6
import Lvm6AsmSpec
import Lvm6QDriveV
import SmallCapsLayoutH

/-!
# The specification-level H(0) head

Δ4 gave the H(0) layer (`layer6H`, `treeLayersH`) and the fast decision (`FBH`); this module gives the
specification between them, each definition the leader's with the H(0) part substituted:

* **`kHead6H`**, **`treeProgH`**: `kHead6`, `treeProg` (`Lvm6KProg`) with `treeLayersH` for layer 0 + `layers6`;
  **`treeProgS6H`**: `treeProgS6` (`Lvm6KProgS6`, with `treeProgS29`'s guard `logN ≤ 25`) over `treeProgH`,
  with the same guards (`TreeShapeOK` still pins `posRounds = 11`: layer 0 is the leader's `layerTape`).
* **`treeItemsH κ`**: `QK.treeItems κ` with `Shape.treePartH` (`treeItemsH 18 = P17H.treePartH`).
* **`phases6H typed ring whir`**: `phases6` with the H(0) tree phase `treeProgS6H` and the H(0) sponge phase
  `SP.spongePhaseH` (Δ4: the link over `contRows6H`, `B = 2,967`); **`prog6H`** is `prog6` of those phases.
* **`F6H`**, **`VSasmH`**: `F6`, `VSasm` (`Lvm6AsmSpec`) of `prog6H`, at `toVH sh` (the H(0) schedule).
* **`Q.accOfH`**: `Q.accOf` (`Lvm6QDriveV`) walking `sched6H` (the trace's decision reads of an H(0) proof).
* **`PhasesFollowH`**: `PhasesFollow` (`Lvm6AsmProg`) with the tree phase following `treePartH`.

Proofs about these (their twins down to `FBH`, `prog6H`'s `PhasesFollowH`) are Δ6; the controls are in
`Lvm6ControlsHeadH`.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack

/-- **Rows 6–8 at H(0)**: `kHead6` with the tree's 24 layers `treeLayersH` (layer 0 `layer6K`, then 23 `layer6H`). -/
def kHead6H (κ : ℕ) (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  treeLayersH κ (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output) >>= fun claim ↦
  pure ⟨lanes, claim⟩

/-- **The H(0) tree batch** for `2^κ` heap rows: `treeProg` with `kHead6H`. -/
def treeProgH (κ : ℕ) : VerifierProgram TreeOut :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (κ - 2) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  kHead6H κ (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 κ hd.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩

/-- **The H(0) tree phase of `prog6H`**: `treeProgS6`'s guards, then `treeProgH (logN + 1)` mapped by `toS`. -/
def treeProgS6H (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if TreeShapeOK sh then
    if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
      treeProgH (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
    else VerifierProgram.fail
  else VerifierProgram.fail

end Lvm6.K

namespace Lvm6.QK

/-- **The H(0) tree batch's items** for `2^κ` rows: `treeItems κ` with `Shape.treePartH`. -/
def treeItemsH (κ : ℕ) : List Lvm6.Item :=
  Lvm6.Shape.treePartH { Lvm6.P18 with logN := κ - 1, κ := κ, layers := 24, treeTape := true }

end Lvm6.QK

namespace Lvm6

open LeanVM.Protocol.Compile RecursionFast Lvm.T

/-- **The H(0) phases**: `phases6` with the H(0) tree phase (`K.treeProgS6H`) and sponge phase
(`SP.spongePhaseH`); the typed, ring and opening programs are the owners', unchanged. -/
def phases6H (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) : Phases :=
  ⟨commit6, K.treeProgS6H, SP.spongePhaseH, typed, ring, whir⟩

/-- **The composed H(0) verifier program** of header bytes `x`: `prog6` of `phases6H`. -/
def prog6H (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (vk : Digest) (x : List UInt8) :
    VerifierProgram Bool :=
  prog6 (phases6H typed ring whir) sh vk x

/-- **V1's decision for `prog6H`**: replay `prog6H` on the transcript read off `π` (`F6` at `toVH`). -/
def F6H (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (vk : Digest) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (prog6H typed ring whir sh vk ((Lvm.Replay.bl π).take (V.hdrLen (toVH sh))))
    (acc.map (V.NV.val π)).reverse

/-- **`V_S` for `prog6H`**: V1's front over the H(0) schedule (`toVH`) with the decision `F6H`. -/
def VSasmH (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) : SProg :=
  fun vk c π ↦ V.VS6 (toVH sh) (F6H typed ring whir sh vk) vk c π

/-- **Each phase follows its part of `sched6H sh`** (`PhasesFollow` with the tree phase on `treePartH`). -/
structure PhasesFollowH (Φ : Phases) (sh : Shape) : Prop where
  /-- The commit phase follows the commit part. -/
  commit : Follows (Φ.commit sh) (opsOf sh.levs sh.commitPart)
  /-- The tree phase follows the H(0) tree part `treePartH`. -/
  tree : ∀ x, Follows (Φ.tree sh x) (opsOf sh.levs sh.treePartH)
  /-- The sponge phase follows the sponge part. -/
  sponge : ∀ x, Follows (Φ.sponge sh x) (opsOf sh.levs sh.spongePart)
  /-- The typed phase follows the typed and bus parts. -/
  typed : ∀ x, Follows (Φ.typed sh x) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus))
  /-- The ring phase follows the ring part. -/
  ring : ∀ sl st, Follows (Φ.ring sh sl st) (opsOf sh.levs sh.ringPart)
  /-- The opening phase follows the opening part. -/
  whir : ∀ cl, Follows (Φ.whir sh cl) (opsOf sh.levs sh.openPart)

end Lvm6

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-- **The transcript `VS6`'s decision reads** of an H(0) proof (`accOf` over `sched6H sh`). -/
def accOfH (sh : Lvm6.Shape) (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π sh.levs tr).walk sh.levs (Lvm6.sched6H sh) (ns0 sh (aOf tr 1), 2)).1.acc

end Lvm6.Q
