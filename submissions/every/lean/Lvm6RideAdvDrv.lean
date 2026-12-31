-- New for M-c9 (stage-2 verifier speed): the riders' fast driver for the ADVICE only (untrusted; nothing is proved
-- about it, and nothing needs to be). It is `drvF` with the wiring rider's accumulator check `fAcc` (one evaluation
-- of `Φ_Q`, about 14 ms) replaced by reading the same transcript entries: the advice needs the riders' points and
-- values, not the check, which the decision makes.
import Lvm6RideTwinD

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (gKappa gT selBitsE phiVarsE)

/-- What `fAcc` reads, without its check. -/
def fAccSkip : VF Unit :=
  VF.bind (fE2Samples gKappa selBitsE) fun _ => VF.bind (fE2Reads (phiVarsE + 1)) fun _ =>
  VF.bind (fE2Sample gT) fun _ => VF.pure ()

end Lvm6.V

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

/-- `drvEndF` without the wiring rider's accumulator check. -/
def drvEndFA (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) :
    Ride.Rider → List FE2 → RStF → VF (FE2 × RStF)
  | .wire, pt, d => VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv =>
      VF.bind fAccSkip fun _ =>
      VF.pure (wGF d.γ vs * (sumF rv + virtW Ti pw pt), { d with ry := pt, vs := vs, rv := rv })
  | r, pt, d => drvEndF Ti pw ev acc r pt d

/-- **The advice's driver**: `drvF` with `drvEndFA`. -/
def drvFA (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) : DriverF RStF :=
  ⟨drvPreF, drvStartF, drvEndFA Ti pw ev acc⟩

end Lvm6.K.RideP
