-- New for every H(0) (Δ4): the sponge phase over the H(0) trace's continuation rows (beside `Lvm6SpProg`,
-- `Lvm6VTwC`, `Lvm6VM2K`).
import Lvm6VM2K

/-!
# The H(0) sponge phase

The sponge link (check L3) continues the trace digest over rows `1 … B−1` and the two key leaves' 31 rows each.
H(0)'s shorter transcript hashes `403,456` bytes in `B = 2,967` sponge blocks (`Lvm6.Q.blocks_P17H`) against the
leader's `3,021`; the key leaves `K₁ = 3,471`, `K₂ = 3,936` (rows of the stack's split, not of the trace) stay.

* **`SP.contRows6H`**, the H(0) rows (`Lvm6.Q.contRows6H_derived` in `SmallCapsLayoutH`: `rowsBK2` of the derived
  block count);
* **`SP.spongeBodyH`**, **`SP.spongePhaseH`**: `spongeBody`, `spongePhase6` over `contRows6H`;
* **`fSpongePhaseH`** with **`tw_spongePhaseH`** (its twin), and **`fSpongePhaseHB`** (`m2B`) with `_eq`.
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V

/-- **The continuation rows of check L3 at H(0)** (`B = 2,967`, `K₁ = 3,471`, `K₂ = 3,936`): `[1, B) ∪ [K₁+1, K₁+32)
∪ [K₂+1, K₂+32)`, the H(0) prover's `cont_rows` (`r3sponge::witness`, `TRACE_ROWS = 2,967`). -/
def contRows6H : List ℕ :=
  ((List.range (2967 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
    (List.range 31).map (3936 + 1 + ·)

/-- `spongeBody` over `contRows6H`: the multi-segment caller and core, then the link over the H(0) rows. -/
def spongeBodyH : VerifierProgram TreeOut :=
  KB.spCaller6Multi 12 >>= fun o ↦ ksLinkProgE2 12 10 contRows6H >>= fun lk ↦ pure (spS o lk)

/-- **The sponge phase of the H(0) program**: `spongePhase6` with `spongeBodyH`. -/
def spongePhaseH (sh : Shape) (_x : Hdr) : VerifierProgram TreeOut :=
  if SpShapeOK sh then spongeBodyH else VerifierProgram.fail

end Lvm6.SP

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **Fast `spongePhaseH sh`**: `fSpongePhase6` over `contRows6H`. -/
def fSpongePhaseH (sh : Lvm6.Shape) : VF PhF :=
  if SP.SpShapeOK sh then
    VF.bind (fSpCaller6Multi 12) fun o => VF.bind (fKsLink 12 10 SP.contRows6H) fun lk => VF.pure (spSF o lk)
  else fun _ _ => none

theorem tw_spongePhaseH (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    TwinF PhF.dec (SP.spongePhaseH sh x) (fSpongePhaseH sh) := by
  unfold SP.spongePhaseH fSpongePhaseH SP.spongeBodyH
  split
  · exact tw_bind (tw_spCaller6Multi 12) fun o => tw_bind (tw_ksLink 12 10 SP.contRows6H) fun lk =>
      tw_pure (spSF_dec o lk)
  · intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

/-- `fSpongePhaseH` over `fSpCaller6MultiB`, `fKsLinkB`, `spSFB` (`fSpongePhase6B` over `contRows6H`). -/
def fSpongePhaseHB (sh : Lvm6.Shape) : VF PhF :=
  if SP.SpShapeOK sh then
    VF.bind (fSpCaller6MultiB 12) fun o => VF.bind (fKsLinkB 12 10 SP.contRows6H) fun lk => VF.pure (spSFB o lk)
  else fun _ _ => none

theorem fSpongePhaseHB_eq : fSpongePhaseHB = fSpongePhaseH := by
  funext sh
  simp only [fSpongePhaseHB, fSpongePhaseH, fSpCaller6MultiB_eq, fKsLinkB_eq, fKsLinkH_eq, spSFB_eq]

end Lvm6.V
