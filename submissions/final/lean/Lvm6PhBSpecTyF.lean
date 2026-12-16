-- Shape B typed phase schedule, no-commit, and multiaffinity facts (`A3b`: `M_32 = 22`, `Phi_two`, `E(13)`, `liftTower`).
import Lvm6PhBSpecTy
import Lvm6Fold3F
import Lvm6MultiaffSponge

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Typed (xVars yVars)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Read fp_e2Reads
  fp_e2Samples fp_e2Sample fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)
open Lvm6.Tower32 (liftTower_multiaffine)

/-! ## The operations -/

/-- The doubled zerocheck's operations. -/
def zeroOpsQ2 : List Op :=
  (List.replicate xVars2 gOps).flatten ++ ((List.replicate xVars2 (rdOps 3)).flatten ++ List.replicate 2 .rd)

/-- The wiring over `Q_two`'s operations (`W = h31` `E(1)` merged, no `vs`): `G(2)` (`γ`), 21 plain rounds, `E(1)`. -/
def wireOpsQ2 : List Op :=
  gOps ++ ((List.replicate yVars (rdOps 3)).flatten ++ [.rd])

/-- **The shape-B typed phases' operations** (`subTB.typed`; `subTB.bus = [.G 1, .E 31]` is `frobEndB`). -/
def typedOpsB : List Op :=
  zeroOpsQ2 ++ (wireOpsQ2 ++ Fold3.accOpsB)

theorem typedOpsB_eq0 : typedOpsB = opsOf [] subTB.typed := by decide +kernel

theorem subTB_noLev : ∀ it ∈ subTB.typed, NoLev it = true := by decide +kernel

/-- **They are `subTB.typed`'s.** -/
theorem typedOpsB_eq (levs : List Lvm6.V.Lev) : typedOpsB = opsOf levs subTB.typed :=
  typedOpsB_eq0.trans (opsOf_noLev [] levs _ subTB_noLev)

/-! ## The phases -/

theorem fp_zeroProgQ2 : FollowsP (fun _ ↦ True) zeroProgQ2 zeroOpsQ2 := by
  unfold zeroProgQ2 zeroOpsQ2
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Samples gTau xVars2) (fun τ hτ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gZero 3 (by norm_num) (τ.map some) 0
  rw [List.length_map, hτ] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 2) (fun v _ ↦ FollowsP.bind_eq (fp_require _)
    (fun _ _ ↦ fp_ret (P := fun _ ↦ True) (rf.1, abc3 rf.2 v) trivial) rfl) (List.append_nil _)) rfl

theorem fp_wireSumQ2 (v : List E2) : FollowsP (fun _ ↦ True) (wireSumQ2 v) wireOpsQ2 := by
  unfold wireSumQ2 wireOpsQ2
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Sample gGamma) (fun γ _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate yVars none) (Lvm6.Ty.wBatchE γ v)
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq fp_e2Read
    (fun wEval _ ↦ fp_ret (P := fun _ ↦ True) (γ, rf, wEval) trivial) (List.append_nil _)) rfl

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

/-- **`typedProgB` follows `subTB.typed`.** -/
theorem typedProgB_fp :
    FollowsP (fun _ : OutB ↦ True) (typedProgB Ti0 Ti1 pwA pwB acc) typedOpsB := by
  unfold typedProgB typedOpsB
  refine FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ ?_) rfl
  refine FollowsP.bind_eq (fp_wireSumQ2 z.2) (fun w _ ↦ ?_) rfl
  have hacc := FollowsP.ofFollows (Fold3.follows_accProgB Ti0.Q Ti0.lay acc.2 acc.1)
  generalize Fold3.accProgB Ti0.Q Ti0.lay acc.2 acc.1 = p at hacc ⊢
  refine FollowsP.bind_eq hacc (fun _ _ ↦ ?_) (List.append_nil _)
  exact fp_ret (P := fun _ : OutB ↦ True) _ trivial

theorem typedProgB_follows (levs : List Lvm6.V.Lev) :
    Follows (typedProgB Ti0 Ti1 pwA pwB acc) (opsOf levs subTB.typed) := by
  rw [← typedOpsB_eq levs]
  exact (typedProgB_fp Ti0 Ti1 pwA pwB acc).follows

theorem nc_zeroProgQ2 : zeroProgQ2.NoCommit := by
  unfold zeroProgQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Samples _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_wireSumQ2 (v : List E2) : (wireSumQ2 v).NoCommit := by
  unfold wireSumQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ trivial

theorem nc_typedProgB : (typedProgB Ti0 Ti1 pwA pwB acc).NoCommit := by
  unfold typedProgB
  refine Lvm6.Ty.nc_bind nc_zeroProgQ2 fun z ↦ Lvm6.Ty.nc_bind (nc_wireSumQ2 z.2) fun w ↦ ?_
  have hacc := Fold3.nc_accProgB Ti0.Q Ti0.lay acc.2 acc.1
  generalize Fold3.accProgB Ti0.Q Ti0.lay acc.2 acc.1 = p at hacc ⊢
  exact Lvm6.Ty.nc_bind hacc fun _ ↦ trivial

/-- **`typedProgB` commits nothing.** -/
theorem typedProgB_nc : Lvm6.Stmt.noCommit (typedProgB Ti0 Ti1 pwA pwB acc) :=
  fun _ _ hl ↦ (nc_typedProgB Ti0 Ti1 pwA pwB acc).reach_commits hl

/-! ## Multiaffinity (`M_32 = 22 = 21 + 1` via `liftTower_multiaffine 21`) -/

/-- **The typed stack claim of shape B is multiaffine on `M_32 = 22` vars.** -/
theorem typedProgB_ma :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti0 Ti1 o, c.Multiaffine 22) (typedProgB Ti0 Ti1 pwA pwB acc) := by
  unfold typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [claimsOnStackB, List.mem_singleton] at hc
  subst hc
  exact liftTower_multiaffine 21 _
    ((((isMA_regClaimB Ti0 Ti1 .com _ _ _ 0 21).add (isMA_regClaimB Ti0 Ti1 .sflat _ _ _ 0 21)).add
      (isMA_regClaimB Ti0 Ti1 .sigma _ _ _ 0 21) |>.add (isMA_regClaimB Ti0 Ti1 .ks _ _ _ 0 21)).multiaffine)

end Lvm6.PhB
