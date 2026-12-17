-- New for H6 (shape B, helper L1e): the schedule, the relayout length, the no-commit and multiaffinity facts of the
-- shape-B typed phase `typedProgB` (the typed part of `followsB`, `typedDoomB`'s `hr`, `MAOKB.typed`).
import Lvm6PhBSpecTy

/-!
# `typedProgB`: schedule, returns, commitments

* `zeroOpsQ2`, `wireOpsQ2`, `relayOpsQ2`, `typedOpsB`; **`typedOpsB_eq : typedOpsB = opsOf L (subTB.typed ++
  subTB.bus)`**.
* `fp_zeroProgQ2`, `fp_wireSumQ2`, `fp_relayProgQ2`, `follows_lvmBusProgGB`, `fp_miniBusLProgB`;
  **`typedProgB_fp`** (`FollowsP (|r| = 18)`), **`typedProgB_follows`**, **`typedProgB_retR`**.
* **`typedProgB_nc`** (commits nothing), **`typedProgB_ma`** (the typed stack claims are multiaffine).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Typed (xVars yVars)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire relayRounds phiVarsE FollowsP fp_ret fp_require fp_e2Reads fp_e2Read
  fp_e2Sample fp_e2Samples fp_e2SampleN fp_sumcheckE2 fp_verifyGkrG rdOps gOps busOps opsOf_noLev NoLev)
open Lvm6.MbB (miniBusLProgB lvmBusProgGB miniDepthB gABB)
open Lvm.M3 (Tab)

/-! ## The operations -/

/-- The doubled zerocheck's operations. -/
def zeroOpsQ2 : List Op :=
  (List.replicate xVars2 gOps).flatten ++ ((List.replicate xVars2 (rdOps 3)).flatten ++ List.replicate 3 .rd)

/-- The doubled wiring sumcheck's operations. -/
def wireOpsQ2 : List Op :=
  gOps ++ ((List.replicate (yVars + 1) (rdOps 3)).flatten ++ (List.replicate 4 .rd ++ List.replicate 4 .rd))

/-- The doubled relayout's operations. -/
def relayOpsQ2 : List Op := (List.replicate relayRounds (rdOps 3)).flatten ++ List.replicate 2 .rd

/-- **The shape-B typed phases' and mini-bus's operations.** -/
def typedOpsB : List Op :=
  zeroOpsQ2 ++ (wireOpsQ2 ++ (relayOpsQ2 ++ (Fold3.accOpsB ++ busOps miniDepthB)))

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
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 3) (fun v _ ↦ FollowsP.bind_eq (fp_require _)
    (fun _ _ ↦ fp_ret (P := fun _ ↦ True) (rf.1, v) trivial) rfl) (List.append_nil _)) rfl

theorem fp_wireSumQ2 (v : List E2) : FollowsP (fun _ ↦ True) (wireSumQ2 v) wireOpsQ2 := by
  unfold wireSumQ2 wireOpsQ2
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Sample gGamma) (fun γ _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate (yVars + 1) none) (Lvm6.Ty.wBatchE γ v)
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 4) (fun vs _ ↦ FollowsP.bind_eq (fp_e2Reads 4)
    (fun rv _ ↦ fp_ret (P := fun _ ↦ True) (γ, rf, vs, rv) trivial) (List.append_nil _)) rfl) rfl

theorem fp_relayProgQ2 (Ti : TInst6) (ry : List E2) (ty vS : E2) :
    FollowsP (fun r : List E2 × List E2 ↦ r.1.length = relayRounds) (relayProgQ2 Ti ry ty vS) relayOpsQ2 := by
  unfold relayProgQ2 relayOpsQ2
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate relayRounds none) vS
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf hrf ↦ FollowsP.bind_eq (fp_e2Reads 2) (fun s _ ↦ FollowsP.bind_eq (fp_require _)
    (fun _ _ ↦ fp_ret (P := fun r : List E2 × List E2 ↦ r.1.length = relayRounds) (rf.1, s) hrf) rfl)
    (List.append_nil _)) rfl

theorem follows_lvmBusProgGB (μ : ℕ) : Follows (lvmBusProgGB μ) (busOps μ) := by
  unfold lvmBusProgGB
  exact (FollowsP.bind_eq (fp_e2SampleN gABB 4) (fun ab _ ↦ FollowsP.bind_eq (fp_verifyGkrG μ) (fun r _ ↦
    FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True)
      (⟨ab.take 4, ab.getD 4 0, r.2.1, r.2.2⟩ : LBusG) trivial) rfl) (List.append_nil _))
    (by simp [busOps, List.append_assoc])).follows

theorem fp_miniBusLProgB (L : Lvm.M3.Lay) (tabs : List Tab) :
    FollowsP (fun _ ↦ True) (miniBusLProgB L tabs) (busOps miniDepthB) := by
  unfold miniBusLProgB
  exact FollowsP.bind_eq (FollowsP.ofFollows (follows_lvmBusProgGB miniDepthB)) (fun b _ ↦
    fp_ret (P := fun _ ↦ True) ((mbClaimsG L.nuMain tabs b).map (·.onStack)) trivial) (List.append_nil _)

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2) (pB : List E2)

/-- **`typedProgB` follows SPEC-B's typed items and returns an 18-coordinate relayout point.** -/
theorem typedProgB_fp :
    FollowsP (fun o : OutB ↦ o.r.1.length = relayRounds) (typedProgB Ti pwA pwB tabs acc pB) typedOpsB := by
  unfold typedProgB typedOpsB
  exact FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ FollowsP.bind_eq (fp_wireSumQ2 z.2) (fun w _ ↦
    FollowsP.bind_eq (fp_relayProgQ2 Ti _ _ _) (fun r hr ↦ FollowsP.bind_eq
      (FollowsP.ofFollows (Fold3.follows_accProgB _ _ _ _ _ _ _ _)) (fun yB _ ↦
        FollowsP.bind_eq (fp_require _) (fun _ _ ↦ FollowsP.bind_eq (fp_miniBusLProgB LB tabs) (fun cl _ ↦
          fp_ret (P := fun o : OutB ↦ o.r.1.length = relayRounds) ⟨w.2.1.1, w.2.2.2, r, cl⟩ hr)
          (List.append_nil _)) rfl) rfl) rfl) rfl) rfl

theorem typedProgB_follows (levs : List Lvm6.V.Lev) :
    Follows (typedProgB Ti pwA pwB tabs acc pB) (opsOf levs (subTB.typed ++ subTB.bus)) := by
  rw [← typedOpsB_eq levs]
  exact (typedProgB_fp Ti pwA pwB tabs acc pB).follows

theorem FollowsP.retAllB {α : Type} {P : α → Prop} :
    ∀ {p : VerifierProgram α} {os : List Op}, FollowsP P p os → RetAll P p
  | .ret _, _, h => h.2
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => fun x ↦ FollowsP.retAllB (h.2 x)
  | .sample _, _, h => fun c ↦ FollowsP.retAllB (h.2 c)
  | .commit _ _ k, _, h => FollowsP.retAllB (p := k) h.2
  | .query _ _ _, _, h => fun r ↦ FollowsP.retAllB (h.2 r)

/-- **Every run of `typedProgB` returns an 18-coordinate relayout point** (`typedDoomB`'s `hr`). -/
theorem typedProgB_retR (l : List Ev) (out : OutB)
    (h : (typedProgB Ti pwA pwB tabs acc pB).after l = some (.ret out)) : out.r.1.length = relayRounds :=
  (FollowsP.retAllB (typedProgB_fp Ti pwA pwB tabs acc pB)).ret l out h

theorem nc_zeroProgQ2 : zeroProgQ2.NoCommit := by
  unfold zeroProgQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Samples _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_wireSumQ2 (v : List E2) : (wireSumQ2 v).NoCommit := by
  unfold wireSumQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ trivial

theorem nc_relayProgQ2 (ry : List E2) (ty vS : E2) : (relayProgQ2 Ti ry ty vS).NoCommit := by
  unfold relayProgQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_lvmBusProgGB (μ : ℕ) : (lvmBusProgGB μ).NoCommit :=
  Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2SampleN _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦
      Lvm6.Ty.nc_bind (Lvm6.Ty.nc_gkrLayersG _ _) fun _ ↦ trivial) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_typedProgB : (typedProgB Ti pwA pwB tabs acc pB).NoCommit := by
  unfold typedProgB miniBusLProgB
  exact Lvm6.Ty.nc_bind nc_zeroProgQ2 fun _ ↦ Lvm6.Ty.nc_bind (nc_wireSumQ2 _) fun _ ↦ Lvm6.Ty.nc_bind (nc_relayProgQ2 Ti _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Fold3.nc_accProgB _ _ _ _ _ _ _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦
      Lvm6.Ty.nc_bind (Lvm6.Ty.nc_bind (nc_lvmBusProgGB _) fun _ ↦ trivial) fun _ ↦ trivial

/-- **`typedProgB` commits nothing** (`Stmt.noCommit`'s form). -/
theorem typedProgB_nc : Lvm6.Stmt.noCommit (typedProgB Ti pwA pwB tabs acc pB) :=
  fun _ _ hl ↦ (nc_typedProgB Ti pwA pwB tabs acc pB).reach_commits hl

/-- The mini-bus claims of shape B are multiaffine. -/
theorem miniBusLProgB_ma (L : Lvm.M3.Lay) (tabs : List Tab) :
    RetAll (fun cl : List ClaimE ↦ ∀ c ∈ cl, ∀ ν, Lvm6.IsMA ν c.1) (miniBusLProgB L tabs) := by
  unfold miniBusLProgB
  refine RetAll.bind (RetAll.of_forall (fun b ↦ ?_) _)
  show ∀ c ∈ (mbClaimsG L.nuMain tabs b).map (·.onStack), ∀ ν, Lvm6.IsMA ν c.1
  intro c hc ν
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc'
  exact Lvm6.isMA_above _ (Lvm6.isMA_sumClaimG _ _ _) ν

/-- **The typed stack claims of shape B are multiaffine** (`MAOKB.typed` at `tyC = claimsOnStackB`). -/
theorem typedProgB_ma (μ : ℕ) :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti o, c.Multiaffine μ) (typedProgB Ti pwA pwB tabs acc pB) := by
  unfold typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun r ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.mono (fun cl hcl ↦ ?_) (miniBusLProgB_ma LB tabs))
  intro c hc
  simp only [claimsOnStackB, List.cons_append, List.nil_append, List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | hc
  · exact (isMA_recClaimB 0 _ _ μ).multiaffine
  · exact (isMA_recClaimB 1 _ _ μ).multiaffine
  · exact (isMA_regClaimB Ti _ _ _ μ).multiaffine
  · exact (isMA_regClaimB Ti _ _ _ μ).multiaffine
  · exact (isMA_regClaimB Ti _ _ _ μ).multiaffine
  · exact (hcl c hc μ).multiaffine

end Lvm6.PhB
