-- New for M-c9 (stage-2 verifier speed): the deployed stage-2 decision with the typed phase's region claims in the
-- factored form (`typedClaimsFX`, `regClaimFF`), as stage 1's decision has them. `FR` reaches the typed claims through
-- `K.RideP.tyStackF` (`typedClaimsF`, `regClaimF`), whose weight sums over every cell of each region: about 4 s for
-- the one evaluation of the final weight. `FRX = FR` when every instance passes the region checks `regsOkB`.
import Lvm6VTwFR
import Lvm6VPhiReg

/-!
# The fast stage-2 decision with factored region claims

* **`tyStackFX`**: `K.RideP.tyStackF` on `typedClaimsFX`; **`tyStackFX_eq`** under `regsOkB Ti`.
* **`fRideProgX`**, **`fRideProgSX`**, **`fRest6RBX`**, **`fProg6RBX`**, **`FRX`**: copies of `K.RideP.fRideProg`,
  `K.RideP.fRideProgS`, `fRest6RB`, `fProg6RB`, `FR` on `tyStackFX`.
* **`FRX_eq`**: `FRX inst ev v sh = FR inst ev v sh` when `∀ x, regsOkB (inst x).Ti = true`. `FRX` reads the header
  off `π.extract` (not the whole proof as a list, `bl_extract`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- The typed claims on the stack with the factored region claims. -/
def tyStackFX (Ti : Ty.TInst6) (ry rv : List FE2) : List FClaim :=
  (typedClaimsFX Ti ry rv).1.map recClaimF ++ (typedClaimsFX Ti ry rv).2

theorem tyStackFX_eq (Ti : Ty.TInst6) (h : regsOkB Ti = true) (ry rv : List FE2) :
    tyStackFX Ti ry rv = K.RideP.tyStackF Ti ry rv := by
  unfold tyStackFX K.RideP.tyStackF
  rw [typedClaimsFX_eq Ti h]

/-- `K.RideP.fRideProg` on `tyStackFX`. -/
def fRideProgX (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) (κ : ℕ) :
    VF (TreeOutF × PhF × List FClaim) :=
  VF.bind (K.RideP.fTreeProgRK Lvm6.Ride.kdH (K.RideP.drvF Ti pw ev acc) Lvm6.Ride.PH κ) fun r =>
  VF.pure (r.1, spSF (r.2.r, r.2.v, (⟨r.2.sl, r.2.cst, r.2.cl, r.2.ϱm, r.2.cout⟩, r.2.en))
    (r.2.kchal, (r.2.lpt, r.2.lfin), r.2.vals), tyStackFX Ti r.2.ry r.2.rv)

theorem fRideProgX_eq (Ti : Ty.TInst6) (h : regsOkB Ti = true) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (acc : List E2 × E2) (κ : ℕ) : fRideProgX Ti pw ev acc κ = K.RideP.fRideProg Ti pw ev acc κ := by
  unfold fRideProgX K.RideP.fRideProg
  simp only [tyStackFX_eq Ti h]

/-- `K.RideP.fRideProgS` on `fRideProgX`. -/
def fRideProgSX (inst : Hdr → Ty.TyInst6) (evOf : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) :
    VF (TreeSF × PhF × List FClaim) :=
  if K.RideP.RideShapeOK sh then
    VF.bind (fRideProgX (inst x).Ti (inst x).pw (evOf x) (inst x).acc (sh.logN + 1)) fun o =>
      VF.pure (toSF (sh.logN + 1) x.h o.1, o.2.1, o.2.2)
  else fun _ _ => none

theorem fRideProgSX_eq (inst : Hdr → Ty.TyInst6) (h : ∀ x, regsOkB (inst x).Ti = true)
    (evOf : Hdr → List FE2 → FE2) : fRideProgSX inst evOf = K.RideP.fRideProgS inst evOf := by
  funext sh x
  unfold fRideProgSX K.RideP.fRideProgS
  rw [fRideProgX_eq _ (h x)]

/-- `fRest6RB` on `fRideProgSX`. -/
def fRest6RBX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  VF.bind (fRideProgSX inst ev sh x) fun o =>
  VF.guard (decide ([(treePhF o.1).1, o.2.1.1].length + (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))).length
      ≤ sh.J₀))
    (VF.bind (fRingPhase6B sh [(treePhF o.1).1, o.2.1.1] (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))))
      fun cl => fWhirB cl.f cl.v)

/-- `fProg6RB` on `fRest6RBX`. -/
def fProg6RBX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6RBX inst ev sh x c0

/-- **The fast stage-2 decision with factored region claims.** -/
def FRX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (v : VShape) (sh : Lvm6.Shape) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProg6RBX inst ev sh (hdrView sh (bl (π.extract 0 (hdrLen v)))) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FRX` is `FR`** when every instance passes the region checks. -/
theorem FRX_eq (inst : Hdr → Ty.TyInst6) (h : ∀ x, regsOkB (inst x).Ti = true) (ev : Hdr → List FE2 → FE2)
    (v : VShape) (sh : Lvm6.Shape) : FRX inst ev v sh = FR inst ev v sh := by
  funext π acc
  have e : bl (π.extract 0 (hdrLen v)) = (bl π).take (hdrLen v) := by
    rw [bl_extract, List.drop_zero, Nat.sub_zero]
  unfold FRX FR fProg6RBX fProg6RB fRest6RBX fRest6RB
  rw [fRideProgSX_eq inst h ev, e]
  rfl

end Lvm6.V

#print axioms Lvm6.V.FRX_eq
