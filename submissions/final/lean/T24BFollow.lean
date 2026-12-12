/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the T24 shape-B
  program follows shape B's operation schedule and has bounded query lengths (the `hF` and `hQ` inputs of
  PR #78's `certifiedCompactG`, at T24).

  * `PhB.R11F.fp_hotAccessB24`, `typedProgB24_fp`, **`typedProgB24_follows`**, `nc_typedProgB24`,
    `typedProgB24_nc` (PR #78's `Lvm6PhBSpecTyF` lemmas; only the access step's denominator changed).
  * `VB.R11F.progB24_follows`, **`followsP₂24`** (PR #78's `progB_follows`, `followsP₂`): the schedule is
    `opsOf (levsB P17B) (sched6B P17B)`, unchanged at T24 (same `P17B`, same op counts).
  * `qlen_spongeB24`, `qlen_typedB24`, `qlenAll_progB24`, **`qlenAll_P₂24`** (PR #78's `Lvm6VBFin`).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BReplay
import Lvm6VBFin

set_option autoImplicit false

namespace Lvm6.PhB.R11F

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Typed (xVars yVars)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Reads
  fp_e2Samples fp_e2SampleN fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)
open Lvm6.PhBTab (hotLinkB hotRowsB hotM hotW hotD)
open Lvm6.V.T24B.R11F (hotAccessB24)
open Lvm.M3 (Tab)

theorem fp_hotAccessB24 (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) :
    FollowsP (fun _ ↦ True) (hotAccessB24 l ρ fin wire m ry2) [] := by
  unfold hotAccessB24
  exact FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial) rfl

theorem nc_hotAccessB24 (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) :
    (hotAccessB24 l ρ fin wire m ry2).NoCommit :=
  Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2) (pB : List E2)

/-- **`typedProgB24` follows SPEC-B's typed and row-side items** (PR #78's `typedProgB_fp`). -/
theorem typedProgB24_fp :
    FollowsP (fun _ : OutB ↦ True) (typedProgB24 Ti pwA pwB tabs acc pB) typedOpsB := by
  unfold typedProgB24 typedOpsB
  refine FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ FollowsP.bind_eq fp_hotLinkB (fun lk hlk ↦
    FollowsP.bind_eq (fp_wireSumQ2H _ _) (fun w _ ↦
      FollowsP.bind_eq (FollowsP.ofFollows (Fold3.follows_accProgB _ _ _ _ _ _ _ _)) (fun yB _ ↦
        FollowsP.bind_eq (fp_hotAccessB24 _ _ _ _ _ _) (fun a _ ↦
          FollowsP.bind_eq (fp_hotRowsB _ _ (by simp [hlk]) a) (fun ptr _ ↦
            fp_ret (P := fun _ : OutB ↦ True) _ trivial) (List.append_nil _)) rfl) rfl) rfl) rfl) rfl

theorem typedProgB24_follows (levs : List Lvm6.V.Lev) :
    Follows (typedProgB24 Ti pwA pwB tabs acc pB) (opsOf levs (subTB.typed ++ subTB.bus)) := by
  rw [← typedOpsB_eq levs]
  exact (typedProgB24_fp Ti pwA pwB tabs acc pB).follows

theorem nc_typedProgB24 : (typedProgB24 Ti pwA pwB tabs acc pB).NoCommit := by
  unfold typedProgB24
  exact Lvm6.Ty.nc_bind nc_zeroProgQ2 fun _ ↦ Lvm6.Ty.nc_bind nc_hotLinkB fun _ ↦
    Lvm6.Ty.nc_bind (nc_wireSumQ2H _ _) fun _ ↦
      Lvm6.Ty.nc_bind (Fold3.nc_accProgB _ _ _ _ _ _ _ _) fun _ ↦ Lvm6.Ty.nc_bind (nc_hotAccessB24 _ _ _ _ _ _) fun _ ↦
        Lvm6.Ty.nc_bind (nc_hotRowsB _ _ _) fun _ ↦ trivial

/-- **`typedProgB24` commits nothing** (`Stmt.noCommit`'s form). -/
theorem typedProgB24_nc : Lvm6.Stmt.noCommit (typedProgB24 Ti pwA pwB tabs acc pB) :=
  fun _ _ hl ↦ (nc_typedProgB24 Ti pwA pwB tabs acc pB).reach_commits hl

end Lvm6.PhB.R11F

namespace Lvm6.VB.R11F

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Ty (phiVarsE)
open Lvm6.XB (tPB)

/-- **The T24 shape-B program follows shape B's schedule** (PR #78's `progB_follows`). -/
theorem progB24_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (ProgB.R11F.progB24 iB tyC x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [opsB_split, pBReads_ops]
  unfold ProgB.R11F.progB24 ProgB.R11F.restB24
  exact Follows.bind' (Ty.fp_e2Reads phiVarsE).follows fun pB ↦ Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB24_follows _) fun s ↦
      Follows.bind' (PhB.R11F.typedProgB24_follows _ _ _ _ _ _ _) fun o ↦
        Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _ _) fun cl ↦
          Whir.whirPB_follows cl

theorem followsP₂24 (Ti : Ty.TInst6) (x : List UInt8) :
    Follows (P₂24 Ti x) (opsOf (levsB P17B) (sched6B P17B)) :=
  progB24_follows _ _ x

theorem qlen_spongeB24 : QLen tPB SPB.spongeBodyB24 := by
  have h := SPB.spongeBodyB24_follows (levsB P17B)
  have ho := noOpn_partsB.2.2.1
  generalize SPB.spongeBodyB24 = p at h ⊢
  generalize opsOf (levsB P17B) (spongePartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_typedB24 (Ti : Ty.TInst6) (pwA : ℕ → Lvm.FK) (pwB : E2 → ℕ → Lvm.FK) (tabs : List Lvm.M3.Tab)
    (acc : List E2 × E2) (pB : List E2) : QLen tPB (PhB.R11F.typedProgB24 Ti pwA pwB tabs acc pB) := by
  have h := PhB.R11F.typedProgB24_follows Ti pwA pwB tabs acc pB (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) (subTB.typed ++ subTB.bus)) = true := by decide +kernel
  generalize PhB.R11F.typedProgB24 Ti pwA pwB tabs acc pB = p at h ⊢
  generalize opsOf (levsB P17B) (subTB.typed ++ subTB.bus) = os at h ho
  exact qlenOf h ho

theorem qlenAll_progB24 (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (ProgB.R11F.progB24 iB tyC) := ⟨fun x => by
  unfold ProgB.R11F.progB24 ProgB.R11F.restB24
  have hc := qlen_commitB
  have hs := qlen_spongeB24
  have ht := qlen_typedB24
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize Ty.phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _⟩

theorem qlenAll_P₂24 (Ti : Ty.TInst6) : QLenAll (P₂24 Ti) := qlenAll_progB24 _ _

end Lvm6.VB.R11F
