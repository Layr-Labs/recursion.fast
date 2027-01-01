-- Wave 1A fast compiled decision `FBH` over `fCommit6B`, `fRideBodyH1`, `fBatchOnly6B`, `fWhirB`.
import Lvm6VM2F
import Lvm6RideH1Tw
import Lvm6SpH

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **Fast Wave 1A program after the commitment**: `fRideBodyH1` + `J₀` guard + `fBatchOnly6B` + `fWhirB`. -/
def fRest6HB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  if sh.M = 22 ∧ sh.logN = 17 then
    VF.bind (Lvm6.RideH1.fRideBodyH1 (inst x).Ti (inst x).pw ev
        ((inst x).acc.1.map FE2.ofE2) (FE2.ofE2 (inst x).acc.2) SP.contRows6H x.h) fun r =>
      VF.guard (decide (2 + (c0 :: r.1 :: r.2).length ≤ sh.J₀))
        (VF.bind (Lvm6.V.Frob6.fBatchOnly6B sh r.1 (c0 :: r.2)) fun cl => fWhirB cl.f cl.v)
  else fun _ _ => none

/-- **Fast Wave 1A program** on the header view `x`. -/
def fProg6HB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6HB inst ev sh x c0

/-- **The Wave 1A fast decision** (`FBH`). -/
def FBH (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6HB inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false


/-- **Fast Wave 1A program after the commitment with factored region claims and `m2B` kernels.** -/
def fRest6HBX (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  if sh.M = 22 ∧ sh.logN = 17 then
    VF.bind (Lvm6.RideH1.fRideBodyH1X (inst x).Ti (inst x).pw ev
        ((inst x).acc.1.map FE2.ofE2) (FE2.ofE2 (inst x).acc.2) SP.contRows6H x.h) fun r =>
      VF.guard (decide (2 + (c0 :: r.1 :: r.2).length ≤ sh.J₀))
        (VF.bind (Lvm6.V.Frob6.fBatchOnly6B sh r.1 (c0 :: r.2)) fun cl => fWhirB cl.f cl.v)
  else fun _ _ => none

/-- **Fast Wave 1A program (`FBHX`)** on the header view `x`. -/
def fProg6HBX (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6HBX inst ev sh x c0

/-- **The Wave 1A fast decision with factored region claims and `m2B` kernels (`FBHX`).** -/
def FBHX (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6HBX inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBHX_eq (inst : Hdr → Ty.TyInst6) (hregs : ∀ x, regsOkB (inst x).Ti = true)
    (ev : List FE2 → FE2) (sh : Lvm6.Shape) : FBHX inst ev sh = FBH inst ev sh := by
  funext π acc
  unfold FBHX FBH fProg6HBX fProg6HB fRest6HBX fRest6HB
  rw [Lvm6.RideH1.fRideBodyH1X_eq _ (hregs _)]

end Lvm6.V
