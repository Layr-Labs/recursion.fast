import Lvm6PhBSpecTy
import Lvm6Fold3
import Lvm6TyFollows
import Lvm6TyNoCommit
import Lvm6MultiaffSponge

section
-- Lvm6Fold3F
-- Shape B direct accumulator check follows empty schedule `[]` and commits nothing.

set_option autoImplicit false

namespace Lvm6.Fold3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Ty
open Lvm6 (Op Follows opsOf)

/-- The program's operations: none (pure deterministic check of `Φ_Q(a) = y_A`). -/
def accOpsB : List Op := []

theorem follows_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (yA : E2) (a pB : List E2) :
    Follows (accProgB Q lay yA a pB) accOpsB :=
  (FollowsP.bind (Q := fun _ ↦ True) (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial)).follows

theorem nc_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (yA : E2) (a pB : List E2) :
    (accProgB Q lay yA a pB).NoCommit :=
  nc_bind (nc_require _) fun _ ↦ trivial

end Lvm6.Fold3

end

-- Shape B typed end (`rf7`) schedule, no-commit, and multiaffinity facts (`M = 22`, zero Hotwire, zero mini-bus).

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Typed (xVars yVars)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Reads
  fp_e2Samples fp_e2Sample fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)

/-! ## The operations -/

/-- **The shape-B typed end's operations** (`subTB.typed`: `E(1)`, the planes' value `v_W`; the `bus` is the
Frobenius switch's, `ProgB.frobEndB`; `rf7`: the zerocheck's and the wiring's rounds are in the sponge core's part). -/
def typedOpsB : List Op := [.rd] ++ Fold3.accOpsB

theorem typedOpsB_eq0 : typedOpsB = opsOf [] subTB.typed := by decide +kernel

theorem subTB_noLev : ∀ it ∈ subTB.typed ++ subTB.bus, NoLev it = true := by decide +kernel

/-- **They are `subTB.typed`'s.** -/
theorem typedOpsB_eq (levs : List Lvm6.V.Lev) : typedOpsB = opsOf levs subTB.typed :=
  typedOpsB_eq0.trans (opsOf_noLev [] levs _ fun it hit ↦ subTB_noLev it (List.mem_append_left _ hit))

/-! ## The typed end -/

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (acc : List E2 × E2) (pB : List E2)
  (ro : Lvm6.Ride.RideOut)

/-- **`typedEndB` follows `subTB.typed`.** -/
theorem typedEndB_fp :
    FollowsP (fun _ : OutB ↦ True) (typedEndB Ti pwA pwB acc pB ro) typedOpsB := by
  unfold typedEndB typedOpsB
  refine FollowsP.bind_eq Lvm6.Ty.fp_e2Read (fun vW _ ↦ ?_) rfl
  have hacc := FollowsP.ofFollows (Fold3.follows_accProgB Ti.Q Ti.lay acc.2 acc.1 pB)
  generalize Fold3.accProgB Ti.Q Ti.lay acc.2 acc.1 pB = p at hacc ⊢
  refine FollowsP.bind_eq hacc (fun yB _ ↦ ?_) (List.append_nil _)
  extract_lets rx tx ry d virt rv0
  have hreq : FollowsP (fun _ : PUnit ↦ True) (VerifierProgram.require (ro.wfin = d * (rv0 + vW + virt))) [] :=
    fp_require _
  generalize VerifierProgram.require (ro.wfin = d * (rv0 + vW + virt)) = q at hreq ⊢
  exact FollowsP.bind_eq hreq (fun _ _ ↦ fp_ret (P := fun _ : OutB ↦ True) _ trivial) rfl

theorem typedEndB_follows (levs : List Lvm6.V.Lev) :
    Follows (typedEndB Ti pwA pwB acc pB ro) (opsOf levs subTB.typed) := by
  rw [← typedOpsB_eq levs]
  exact (typedEndB_fp Ti pwA pwB acc pB ro).follows

theorem nc_typedEndB : (typedEndB Ti pwA pwB acc pB ro).NoCommit := by
  unfold typedEndB
  refine Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun vW ↦ ?_
  have hacc := Fold3.nc_accProgB Ti.Q Ti.lay acc.2 acc.1 pB
  generalize Fold3.accProgB Ti.Q Ti.lay acc.2 acc.1 pB = p at hacc ⊢
  refine Lvm6.Ty.nc_bind hacc fun yB ↦ ?_
  extract_lets rx tx ry d virt rv0
  have hreq : (VerifierProgram.require (ro.wfin = d * (rv0 + vW + virt))).NoCommit :=
    Lvm6.Ty.nc_require _
  generalize VerifierProgram.require (ro.wfin = d * (rv0 + vW + virt)) = q at hreq ⊢
  exact Lvm6.Ty.nc_bind hreq fun _ ↦ trivial

/-- **`typedEndB` commits nothing.** -/
theorem typedEndB_nc : Lvm6.Stmt.noCommit (typedEndB Ti pwA pwB acc pB ro) :=
  fun _ _ hl ↦ (nc_typedEndB Ti pwA pwB acc pB ro).reach_commits hl

/-! ## Multiaffinity -/

/-- **The typed stack claim of shape B is multiaffine.** -/
theorem typedEndB_ma (μ : ℕ) :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti o, c.Multiaffine μ) (typedEndB Ti pwA pwB acc pB ro) := by
  unfold typedEndB
  refine RetAll.bind (RetAll.of_forall (fun vW ↦ ?_) _)
  generalize Fold3.accProgB Ti.Q Ti.lay acc.2 acc.1 pB = p
  refine RetAll.bind (RetAll.of_forall (fun yB ↦ ?_) _)
  extract_lets rx tx ry d virt rv0
  generalize VerifierProgram.require (ro.wfin = d * (rv0 + vW + virt)) = q
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [claimsOnStackB, List.mem_singleton] at hc
  subst hc
  exact (((isMA_regClaimB Ti .com _ 0 μ).add (isMA_regClaimB Ti .sflat _ 0 μ)).add
    (isMA_regClaimB Ti .sigma _ 0 μ) |>.add (isMA_regClaimB Ti .ks _ 0 μ)).multiaffine

end Lvm6.PhB
