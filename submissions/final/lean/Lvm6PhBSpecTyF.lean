-- Shape B typed phase schedule, no-commit, and multiaffinity facts (`typedProgB_follows`, `typedProgB_nc`,
-- `typedProgB_ma`; the typed part of `followsB` and `MAOKB.typed`). C12 (H+): the Hotwire lookup's link group, the
-- wiring with the index side, the derived access and the row side in place of the mini-bus; no `S_flat` relayout.
import Lvm6PhBSpecTy
import Lvm6MultiaffSponge
import Lvm6Fold3
import Lvm6TyFollows
import Lvm6TyNoCommit

/-! Merged from module `Lvm6Fold3F` (formerly its own file; content unchanged). -/
section
-- New for H6 (shape B): the three-claim check follows its part of the schedule (`G(1), G(1)`: SPEC-B §2 row 6's
-- tail, `no-fold`) and commits nothing.
/-!
# `accProgB` follows `accOpsB` and commits nothing

* `accOpsB`: `κ` (two ground groups); the checks and `y_B = Φ_Q(p_B)` read nothing.
* **`follows_accProgB`**, **`nc_accProgB`**.
-/

set_option autoImplicit false

namespace Lvm6.Fold3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Ty
open Lvm6 (Op Follows opsOf)

/-- The program's operations: `κ` only. -/
def accOpsB : List Op := (List.replicate selBitsE gOps).flatten ++ ([] ++ [])

theorem follows_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (F yA : E2) (a pB rxy vs : List E2) :
    Follows (accProgB Q lay F yA a pB rxy vs) accOpsB :=
  (FollowsP.bind (Q := fun _ ↦ True) (fp_e2Samples gKappa selBitsE) (fun _ _ ↦
    FollowsP.bind (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial))).follows

theorem nc_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (F yA : E2) (a pB rxy vs : List E2) :
    (accProgB Q lay F yA a pB rxy vs).NoCommit :=
  nc_bind (nc_e2Samples _ _) fun _ ↦ nc_bind (nc_require _) fun _ ↦ trivial

end Lvm6.Fold3
end
/-! End of merged module `Lvm6Fold3F`. -/

/-!
# `typedProgB`: schedule, returns, commitments

* `zeroOpsQ2`, `hotLinkOps`, `wireOpsH`, `hotRowsOps`, `typedOpsB`; **`typedOpsB_eq : typedOpsB =
  opsOf L (subTB.typed ++ subTB.bus)`**.
* `fp_zeroProgQ2`, `fp_hotLinkB`, `fp_wireSumQ2H`, `fp_hotAccessB`, `fp_hotRowsB`; **`typedProgB_fp`**,
  **`typedProgB_follows`**.
* `nc_zeroProgQ2`, `nc_hotLinkB`, `nc_wireSumQ2H`, `nc_hotAccessB`, `nc_hotRowsB`;
  **`typedProgB_nc`** (commits nothing).
* `isMA_readClaimB`, `isMA_seedClaimB` (the lookup's stack claims are multiaffine at every `ν`); **`typedProgB_ma`**
  (the typed stack claims are multiaffine).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Typed (xVars yVars)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Reads
  fp_e2Samples fp_e2SampleN fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)
open Lvm6.PhBTab (hotLinkB hotAccessB hotRowsB rowsStart readClaimB seedClaimB hotM hotW hotD gHotL gHotA gHotR)
open Lvm.M3 (Tab)

/-! ## The operations -/

/-- The doubled zerocheck's operations. -/
def zeroOpsQ2 : List Op :=
  (List.replicate xVars2 gOps).flatten ++ ((List.replicate xVars2 (rdOps 3)).flatten ++ List.replicate 2 .rd)

/-- The link group's operations: `G(4) D(13)`, then `E(1)` (`S_com`). -/
def hotLinkOps : List Op := (gOps ++ List.replicate (hotM + 1) .smp) ++ List.replicate 1 .rd

/-- The wiring with the index side's operations: `G(2) D(1)` (`γ`, `ρ`), 22 rounds, `E(4) E(1) E(1)`. -/
def wireOpsH : List Op :=
  (gOps ++ List.replicate 1 .smp) ++ ((List.replicate (yVars + 1) (rdOps 3)).flatten ++
    (List.replicate 4 .rd ++ (List.replicate 1 .rd ++ List.replicate 1 .rd)))

/-- The row side's operations: `G(1) D(3)` (`α`), 12 equality rounds `R(4, 3)`, `E(28)`. -/
def hotRowsOps : List Op :=
  (gOps ++ List.replicate (hotD - 1) .smp) ++ ((List.replicate hotM (rdOps (hotD + 1))).flatten ++
    List.replicate 28 .rd)

/-- **The shape-B typed phases' and the lookup row side's operations.** -/
def typedOpsB : List Op :=
  zeroOpsQ2 ++ (hotLinkOps ++ (wireOpsH ++ (Fold3.accOpsB ++ hotRowsOps)))

theorem typedOpsB_eq0 : typedOpsB = opsOf [] (subTB.typed ++ subTB.bus) := by decide +kernel

theorem subTB_noLev : ∀ it ∈ subTB.typed ++ subTB.bus, NoLev it = true := by decide +kernel

/-- **They are SPEC-B's** (`subTB`). -/
theorem typedOpsB_eq (levs : List Lvm6.V.Lev) : typedOpsB = opsOf levs (subTB.typed ++ subTB.bus) :=
  typedOpsB_eq0.trans (opsOf_noLev [] levs _ subTB_noLev)

/-! ## The phases -/

theorem fp_zeroProgQ2 : FollowsP (fun _ ↦ True) zeroProgQ2 zeroOpsQ2 := by
  unfold zeroProgQ2 zeroOpsQ2
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Samples gTau xVars2) (fun τ hτ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gZero 3 (by norm_num) (τ.map some) 0
  rw [List.length_map, hτ] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 2) (fun v _ ↦ FollowsP.bind_eq (fp_require _)
    (fun _ _ ↦ fp_ret (P := fun _ ↦ True) (rf.1, abc3 rf.2 v) trivial) rfl) (List.append_nil _)) rfl

/-- The link group returns `τ ‖ γ_h ‖ γ₂` (14 draws). -/
theorem fp_hotLinkB :
    FollowsP (fun lk : List E2 × E2 ↦ lk.1.length = hotM + 2) hotLinkB hotLinkOps := by
  unfold hotLinkB hotLinkOps
  exact FollowsP.bind_eq (fp_e2SampleN gHotL (hotM + 1)) (fun l hl ↦ FollowsP.bind_eq (fp_e2Reads 1)
    (fun s _ ↦ fp_ret (P := fun lk : List E2 × E2 ↦ lk.1.length = hotM + 2) (l, s.getD 0 0) hl)
    (List.append_nil _)) rfl

theorem fp_wireSumQ2H (v : List E2) (S : E2) : FollowsP (fun _ ↦ True) (wireSumQ2H v S) wireOpsH := by
  unfold wireSumQ2H wireOpsH
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2SampleN gGamma 1) (fun gr _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate (yVars + 1) none)
    (Lvm6.Ty.wBatchE (gr.getD 0 0) v + gr.getD 1 0 * S)
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 4) (fun vs _ ↦ FollowsP.bind_eq (fp_e2Reads 1)
    (fun rv _ ↦ FollowsP.bind_eq (fp_e2Reads 1) (fun m _ ↦
      fp_ret (P := fun _ ↦ True) ((gr.getD 0 0, gr.getD 1 0), rf, vs, rv, m.getD 0 0) trivial)
      (List.append_nil _)) rfl) rfl) rfl

theorem fp_hotAccessB (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) :
    FollowsP (fun _ ↦ True) (hotAccessB l ρ fin wire m ry2) [] := by
  unfold hotAccessB
  exact FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial) rfl

theorem fp_hotRowsB (τ rj : List E2) (hτ : τ.length = hotM) (access : E2) :
    FollowsP (fun _ ↦ True) (hotRowsB τ rj access) hotRowsOps := by
  unfold hotRowsB hotRowsOps
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2SampleN gHotA (hotD - 1)) (fun α _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gHotR (hotD + 1) (by norm_num) (τ.map some) (rowsStart access α rj)
  rw [List.length_map, hτ] at hs
  exact FollowsP.bind_eq hs (fun lv _ ↦ FollowsP.bind_eq (fp_e2Reads 28) (fun sl _ ↦
    FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial) rfl)
    (List.append_nil _)) rfl

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2) (pB : List E2)

/-- **`typedProgB` follows SPEC-B's typed and row-side items.** -/
theorem typedProgB_fp :
    FollowsP (fun _ : OutB ↦ True) (typedProgB Ti pwA pwB tabs acc pB) typedOpsB := by
  unfold typedProgB typedOpsB
  refine FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ FollowsP.bind_eq fp_hotLinkB (fun lk hlk ↦
    FollowsP.bind_eq (fp_wireSumQ2H _ _) (fun w _ ↦
      FollowsP.bind_eq (FollowsP.ofFollows (Fold3.follows_accProgB _ _ _ _ _ _ _ _)) (fun yB _ ↦
        FollowsP.bind_eq (fp_hotAccessB _ _ _ _ _ _) (fun a _ ↦
          FollowsP.bind_eq (fp_hotRowsB _ _ (by simp [hlk]) a) (fun ptr _ ↦
            fp_ret (P := fun _ : OutB ↦ True) _ trivial) (List.append_nil _)) rfl) rfl) rfl) rfl) rfl

theorem typedProgB_follows (levs : List Lvm6.V.Lev) :
    Follows (typedProgB Ti pwA pwB tabs acc pB) (opsOf levs (subTB.typed ++ subTB.bus)) := by
  rw [← typedOpsB_eq levs]
  exact (typedProgB_fp Ti pwA pwB tabs acc pB).follows

theorem nc_zeroProgQ2 : zeroProgQ2.NoCommit := by
  unfold zeroProgQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Samples _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_hotLinkB : hotLinkB.NoCommit :=
  Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2SampleN _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ trivial

theorem nc_wireSumQ2H (v : List E2) (S : E2) : (wireSumQ2H v S).NoCommit := by
  unfold wireSumQ2H
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2SampleN _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦
      Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ trivial

theorem nc_hotAccessB (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) :
    (hotAccessB l ρ fin wire m ry2).NoCommit :=
  Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_hotRowsB (τ rj : List E2) (access : E2) : (hotRowsB τ rj access).NoCommit := by
  have h : (e2Reads 28).NoCommit := Lvm6.Ty.nc_e2Reads _
  unfold hotRowsB
  generalize e2Reads 28 = P at h ⊢
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2SampleN _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind h fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_typedProgB : (typedProgB Ti pwA pwB tabs acc pB).NoCommit := by
  unfold typedProgB
  exact Lvm6.Ty.nc_bind nc_zeroProgQ2 fun _ ↦ Lvm6.Ty.nc_bind nc_hotLinkB fun _ ↦
    Lvm6.Ty.nc_bind (nc_wireSumQ2H _ _) fun _ ↦
      Lvm6.Ty.nc_bind (Fold3.nc_accProgB _ _ _ _ _ _ _ _) fun _ ↦ Lvm6.Ty.nc_bind (nc_hotAccessB _ _ _ _ _ _) fun _ ↦
        Lvm6.Ty.nc_bind (nc_hotRowsB _ _ _) fun _ ↦ trivial

/-- **`typedProgB` commits nothing** (`Stmt.noCommit`'s form). -/
theorem typedProgB_nc : Lvm6.Stmt.noCommit (typedProgB Ti pwA pwB tabs acc pB) :=
  fun _ _ hl ↦ (nc_typedProgB Ti pwA pwB tabs acc pB).reach_commits hl

/-! ## Multiaffinity -/

/-- **The read claim's weight is multiaffine**: a sum of `eq(·, w)` weights. -/
theorem isMA_readClaimB (τ : List E2) (γh v : E2) (ν : ℕ) : Lvm6.IsMA ν (readClaimB τ γh v).1 := by
  refine (Lvm6.isMA_listSum (fun (r : Lvm6.PhBTab.HotRead) X ↦ ∑ x ∈ Finset.range (2 ^ r.τ),
      eqAtF τ (r.u0 + x) * (eqAtF X (r.val + x) + γh * eqAtF X (r.addr + x))) Lvm6.PhBTab.hotReads fun r _ ↦
    Lvm6.isMA_finsetSum _ _ fun x _ ↦ ((Lvm6.isMA_eqAtF ν _).add ((Lvm6.isMA_eqAtF ν _).smul γh)).smul _).congr
    fun p _ ↦ ?_
  simp only [readClaimB]

/-- **The seed claim's weight is multiaffine**: a sum of `eq(·, w)` weights over the seeded entries. -/
theorem isMA_seedClaimB (rj : List E2) (v : E2) (ν : ℕ) : Lvm6.IsMA ν (seedClaimB rj v).1 := by
  have h : ∀ j, Lvm6.IsMA ν (fun X ↦ eqAtF rj j * (Lvm6.PhBTab.entryWord j).elim 0 (eqAtF X)) := fun j ↦ by
    refine Lvm6.IsMA.smul _ ?_
    cases Lvm6.PhBTab.entryWord j with
    | none => exact Lvm6.isMA_const 0 ν
    | some w => exact Lvm6.isMA_eqAtF ν w
  refine (Lvm6.isMA_finsetSum (Finset.range (2 ^ hotW)) _ fun j _ ↦ h j).congr fun p _ ↦ ?_
  simp only [seedClaimB]

/-- **The typed stack claims of shape B are multiaffine** (`MAOKB.typed` at `tyC = claimsOnStackB`). -/
theorem typedProgB_ma (μ : ℕ) :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti o, c.Multiaffine μ) (typedProgB Ti pwA pwB tabs acc pB) := by
  unfold typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [claimsOnStackB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact (((isMA_regClaimB Ti .com _ 0 μ).add (isMA_regClaimB Ti .sflat _ 0 μ)).add
      (isMA_regClaimB Ti .sigma _ 0 μ) |>.add (isMA_regClaimB Ti .ks _ 0 μ)).multiaffine
  · exact (isMA_readClaimB _ _ _ μ).multiaffine
  · exact (isMA_seedClaimB _ _ μ).multiaffine

end Lvm6.PhB
