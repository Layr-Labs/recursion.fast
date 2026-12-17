-- Shape B typed phase schedule, no-commit, and multiaffinity facts (`1-SP` `T0-3L-S6D4`: `M_32 = 21`,
-- `Φ_both` 44-var acc check, folded 21-rd wiring, `W` `E(1)` merged, `liftTower_multiaffine 20`).
import Lvm6PhBSpecTy
import Lvm6MultiaffSponge

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Loop (Program)
open Lvm.Typed (xVars yVars Lay)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Read fp_e2Reads
  fp_e2Samples fp_e2Sample fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)
open Lvm6.Tower32 (liftTower_multiaffine)

/-! ## The operations -/

/-- The doubled zerocheck's operations. -/
def zeroOpsQ2 : List Op :=
  (List.replicate xVars2 gOps).flatten ++ ((List.replicate xVars2 (rdOps 3)).flatten ++ List.replicate 2 .rd)

/-- The folded 21-round wiring over `Q0 ⊕ Q1`'s operations: `G(2)` (`γ`), 21 plain rounds, `E(1)` (`wEval`). -/
def wireOpsQ2B : List Op :=
  gOps ++ ((List.replicate yVars (rdOps 3)).flatten ++ [.rd])

/-- The direct `Φ_both` accumulator check's operations: empty (pure deterministic check). -/
def accOpsBoth : List Op := []

/-- **The Step-16 `1-SP` typed phases' operations** (`subTB.typed`). -/
def typedOpsB : List Op :=
  zeroOpsQ2 ++ (wireOpsQ2B ++ accOpsBoth)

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

theorem fp_wireSumQ2B (v : List E2) : FollowsP (fun _ ↦ True) (wireSumQ2B v) wireOpsQ2B := by
  unfold wireSumQ2B wireOpsQ2B
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Sample gGamma) (fun γ _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate yVars none) (Lvm6.Ty.wBatchE γ v)
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq fp_e2Read
    (fun wEval _ ↦ fp_ret (P := fun _ ↦ True) (γ, rf, wEval) trivial) (List.append_nil _)) rfl

theorem follows_accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    Follows (accProgBoth Q0 lay0 Q1 lay1 acc) accOpsBoth := by
  unfold accProgBoth accOpsBoth
  exact (FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) () trivial) rfl).follows

theorem nc_accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    (accProgBoth Q0 lay0 Q1 lay1 acc).NoCommit := by
  unfold accProgBoth
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

/-- **`typedProgB` follows `subTB.typed`.** -/
theorem typedProgB_fp :
    FollowsP (fun _ : OutB ↦ True) (typedProgB Ti0 Ti1 pwA pwB acc) typedOpsB := by
  unfold typedProgB typedOpsB
  refine FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ ?_) rfl
  refine FollowsP.bind_eq (fp_wireSumQ2B z.2) (fun w _ ↦ ?_) rfl
  have hacc := FollowsP.ofFollows (follows_accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc)
  generalize accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc = p at hacc ⊢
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

theorem nc_wireSumQ2B (v : List E2) : (wireSumQ2B v).NoCommit := by
  unfold wireSumQ2B
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ trivial

theorem nc_typedProgB : (typedProgB Ti0 Ti1 pwA pwB acc).NoCommit := by
  unfold typedProgB
  refine Lvm6.Ty.nc_bind nc_zeroProgQ2 fun z ↦ Lvm6.Ty.nc_bind (nc_wireSumQ2B z.2) fun w ↦ ?_
  have hacc := nc_accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc
  generalize accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc = p at hacc ⊢
  exact Lvm6.Ty.nc_bind hacc fun _ ↦ trivial

/-- **`typedProgB` commits nothing.** -/
theorem typedProgB_nc : Lvm6.Stmt.noCommit (typedProgB Ti0 Ti1 pwA pwB acc) :=
  fun _ _ hl ↦ (nc_typedProgB Ti0 Ti1 pwA pwB acc).reach_commits hl

/-! ## Multiaffinity (`M_32 = 21 = 20 + 1` via `liftTower_multiaffine 20`) -/

/-- **The typed stack claim of shape B is multiaffine on `M_32 = 21` vars.** -/
theorem typedProgB_ma :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti0 Ti1 o, c.Multiaffine 21) (typedProgB Ti0 Ti1 pwA pwB acc) := by
  unfold typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [claimsOnStackB, List.mem_singleton] at hc
  subst hc
  exact liftTower_multiaffine 20 _
    ((((isMA_regClaimB Ti0 Ti1 .com _ _ _ 0 20).add (isMA_regClaimB Ti0 Ti1 .sflat _ _ _ 0 20)).add
      (isMA_regClaimB Ti0 Ti1 .sigma _ _ _ 0 20) |>.add (isMA_regClaimB Ti0 Ti1 .ks _ _ _ 0 20)).multiaffine)

end Lvm6.PhB
