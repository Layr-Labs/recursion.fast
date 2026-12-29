import Lvm6FrobK
import Lvm6FSGroupT
import Lvm6AsmRing
import Lvm6PhBSpecTyF
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm6.ProgB
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE gOps FollowsP fp_ret fp_e2Read fp_e2Sample opsOf_noLev)
open Lvm6.Ring Lvm6.FrobK
open Lvm.ASM (εS)
open scoped ENNReal
def commitB:VerifierProgram (StackClaim6 × StackClaim6) :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ e2Read >>= fun y' ↦
        pure ((fun pt ↦ eqPt (z.take P17B.M) pt,y),(fun pt ↦ eqPt (z.drop P17B.M) pt,y'))
noncomputable def bundleOf (c:BitClaim):FrobB:=sliceB c.pt (fun z ↦ c.om.getD z 0) c.v
theorem bundleOf_holds (M:ℕ) (c:BitClaim) (q:Stack):(bundleOf c).Holds M q↔c.Holds M q :=
  sliceB_holds_iff M c.pt _ c.v q
theorem bundleOf_ma (M:ℕ) (c:BitClaim):(bundleOf c).MA M:=sliceB_ma M _ _ _
noncomputable def frobClaim (sp w:BitClaim) (μ:E2) (rl:List (E2 × E2)):StackClaim6 :=
  ((FrobB.merge μ (bundleOf sp).push (bundleOf w)).halves rl).claim
theorem frobClaim_ma (sp w:BitClaim) (μ:E2) (rl:List (E2 × E2)):(frobClaim sp w μ rl).Multiaffine 22 :=
  FrobB.MA.claim (FrobB.MA.halves rl (FrobB.MA.merge (FrobB.MA.push (bundleOf_ma 22 sp)) (bundleOf_ma 22 w) μ))
def frobRounds:ℕ→VerifierProgram (List (E2 × E2))
  | 0 => pure []
  | n + 1 => e2Read >>= fun R ↦ e2Sample gC1 >>= fun lam ↦ frobRounds n >>= fun rl ↦ pure ((R,lam) :: rl)
noncomputable def frobEndB (sp w:BitClaim):VerifierProgram StackClaim6 :=
  e2Sample gC1 >>= fun μ ↦ frobRounds 6 >>= fun rl ↦ pure (frobClaim sp w μ rl)
section Spec
variable {β:Type} [Finite β] {C:List Ev→Set β}
open Classical in
noncomputable def frobRoundsSpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (stk:β→Stack)
    (R:β→Prop):(n:ℕ)→(b:FrobB)→b.n=2 ^ n →
      Spec (frobRounds n) (Doomed C (fun q ↦ b.Holds 22 (stk q)∧R q))
        (fun rl h ↦ rl.length=n∧Doomed C (fun q ↦ (b.halves rl).Holds 22 (stk q)∧R q) h) εS 0 0
  | 0,b,_ =>
    (Spec.ret (Post:=fun (rl:List (E2 × E2)) h ↦ rl.length=0 ∧
        Doomed C (fun q ↦ (b.halves rl).Holds 22 (stk q)∧R q) h) []).mono
      (fun _ h ↦ ⟨rfl,h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1,b,hn =>
    (e2ReadSpec (T:=0) hst (fun q ↦ b.Holds 22 (stk q)∧R q) zero_le).bind' fun Rv ↦
      (doomE2SampleSpec (εmax:=εS) (T:=0) hst hcard (fun q ↦ b.Holds 22 (stk q)∧R q)
        (fun lam q ↦ (b.halve Rv lam).Holds 22 (stk q)∧R q) (errG gC1 1)
        (fun q hq ↦ esc_and (g:=gC1) (A:=b.Holds 22 (stk q)) (R:=R q)
          (A':=fun lam ↦ (b.halve Rv lam).Holds 22 (stk q)) (e:=errG gC1 1)
          (fun hb ↦ FrobB.halve_escape (by norm_num) 22 b
            (by rw [hn,pow_succ,Nat.mul_div_cancel _ (by norm_num:0 < 2)]; exact Nat.mul_comm _ _)
            (stk q) Rv hb) hq) errG_c1).bind' fun lam ↦
        (frobRoundsSpec hst hcard stk R n (b.halve Rv lam)
          (by rw [FrobB.halve_n,hn,pow_succ,Nat.mul_div_cancel _ (by norm_num)])).bind' fun rl ↦
          (Spec.ret (Post:=fun (rl':List (E2 × E2)) h ↦ rl'.length=n + 1 ∧
              Doomed C (fun q ↦ (b.halves rl').Holds 22 (stk q)∧R q) h) ((Rv,lam) :: rl)).mono
            (fun _ h ↦ ⟨by simp [h.1],h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
open Classical in
noncomputable def frobEndSpecB (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (stk:β→Stack)
    (R:β→Prop) (sp w:BitClaim) :
    Spec (frobEndB sp w)
      (Doomed C (fun q ↦ (sp.Holds 22 (Dup.dupS (stk q))∧w.Holds 22 (stk q))∧R q))
      (fun cl h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q)∧R q) h) εS 0 0 :=
  (doomE2SampleSpec (εmax:=εS) (T:=0) hst hcard
      (fun q ↦ (sp.Holds 22 (Dup.dupS (stk q))∧w.Holds 22 (stk q))∧R q)
      (fun μ q ↦ (FrobB.merge μ (bundleOf sp).push (bundleOf w)).Holds 22 (stk q)∧R q) (errG gC1 1)
      (fun q hq ↦ esc_and (g:=gC1) (A:=sp.Holds 22 (Dup.dupS (stk q))∧w.Holds 22 (stk q)) (R:=R q)
        (A':=fun μ ↦ (FrobB.merge μ (bundleOf sp).push (bundleOf w)).Holds 22 (stk q)) (e:=errG gC1 1)
        (fun hb ↦ FrobB.merge_escape (by norm_num) 22 (bundleOf sp).push (bundleOf w) rfl (stk q)
          (fun h ↦ hb ⟨(bundleOf_holds 22 sp _).mp ((FrobB.push_holds _ _).mp h.1),
            (bundleOf_holds 22 w _).mp h.2⟩)) hq) errG_c1).bind' fun μ ↦
    (frobRoundsSpec hst hcard stk R 6 (FrobB.merge μ (bundleOf sp).push (bundleOf w)) rfl).bind' fun rl ↦
      if hl:rl.length=6 then
        (Spec.ret (Post:=fun (cl:StackClaim6) h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q)∧R q) h)
            (frobClaim sp w μ rl)).mono
          (fun _ h ↦ Doomed.mono h.2 fun q ⟨hc,hR⟩ ↦
            ⟨(FrobB.holds_one (b:=(FrobB.merge μ (bundleOf sp).push (bundleOf w)).halves rl)
              (by rw [FrobB.halves_n,hl]; show (64:ℕ) / 2 ^ 6=1; norm_num) (stk q)).mpr hc,hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Spec
theorem frobEndDoomB (sp w:BitClaim) :
    DoomSpec (frobEndB sp w) (fun q ↦ sp.Holds 22 (Dup.dupS q)∧w.Holds 22 q) (fun cl q ↦ cl.Holds 22 q) :=
  Lvm6.K.doomSpec_of fun _ hst hcard stk R ↦ ⟨frobEndSpecB hst hcard stk R sp w⟩
def frobOpsB:List Op:=gOps ++ (List.replicate 6 (.rd :: gOps)).flatten
theorem frobOpsB_eq0:frobOpsB=opsOf [] subTB.bus:=by decide +kernel
theorem frobOpsB_eq (levs:List Lvm6.V.Lev):frobOpsB=opsOf levs subTB.bus :=
  frobOpsB_eq0.trans (opsOf_noLev [] levs _ fun it hit ↦ PhB.subTB_noLev it (List.mem_append_right _ hit))
theorem fp_frobRounds : ∀ n,FollowsP (fun _:List (E2 × E2) ↦ True) (frobRounds n)
    (List.replicate n (.rd :: gOps)).flatten
  | 0 => fp_ret (P:=fun _:List (E2 × E2) ↦ True) [] trivial
  | n + 1 => by
    unfold frobRounds
    exact FollowsP.bind_eq fp_e2Read (fun Rv _ ↦ FollowsP.bind_eq (fp_e2Sample gC1) (fun lam _ ↦
      FollowsP.bind_eq (fp_frobRounds n)
        (fun rl _ ↦ fp_ret (P:=fun _:List (E2 × E2) ↦ True) ((Rv,lam) :: rl) trivial) (List.append_nil _)) rfl)
      (by simp [List.replicate_succ])
theorem fp_frobEndB (sp w:BitClaim):FollowsP (fun _:StackClaim6 ↦ True) (frobEndB sp w) frobOpsB:=by
  unfold frobEndB frobOpsB
  exact FollowsP.bind_eq (fp_e2Sample gC1) (fun μ _ ↦ FollowsP.bind_eq (fp_frobRounds 6)
    (fun rl _ ↦ fp_ret (P:=fun _:StackClaim6 ↦ True) _ trivial) (List.append_nil _)) rfl
theorem frobEndB_follows (sp w:BitClaim) (levs:List Lvm6.V.Lev) :
    Follows (frobEndB sp w) (opsOf levs subTB.bus):=by
  rw [← frobOpsB_eq levs]
  exact (fp_frobEndB sp w).follows
theorem nc_frobRounds : ∀ n,(frobRounds n).NoCommit
  | 0 => trivial
  | n + 1 => by
    unfold frobRounds
    exact Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦
      Lvm6.Ty.nc_bind (nc_frobRounds n) fun _ ↦ trivial
theorem nc_frobEndB (sp w:BitClaim):(frobEndB sp w).NoCommit:=by
  unfold frobEndB
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (nc_frobRounds 6) fun _ ↦ trivial
theorem frobEndB_nc (sp w:BitClaim):Lvm6.Stmt.noCommit (frobEndB sp w) :=
  fun _ _ hl ↦ (nc_frobEndB sp w).reach_commits hl
theorem frobEndB_ma (sp w:BitClaim):RetAll (fun cl:StackClaim6 ↦ cl.Multiaffine 22) (frobEndB sp w):=by
  unfold frobEndB
  refine RetAll.bind (RetAll.of_forall (fun μ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun rl ↦ ?_) _)
  exact frobClaim_ma sp w μ rl
def claimOfBH (fin:StackClaim6) (st:List StackClaim6) (lam0:E2):StackClaim6 :=
  batch lam0 (st.take 2 ++ fin :: st.drop 2)
def ringOKB (sh:Shape):Prop :=
  Params17BS.admitsT ((sh.J₀ - 1) * sh.L₀) Params17BS.batchT=true∧Params17BS.batchT≤2 ^ 64
instance (sh:Shape):Decidable (ringOKB sh):=by
  unfold ringOKB; infer_instance
theorem ringOKB_ctl:ringOKB P17B ∧ ¬ ringOKB { P17B with J₀:=8 } :=
  ⟨⟨by decide +kernel,by decide +kernel⟩,fun h ↦ absurd h.1 (by decide +kernel)⟩
def ringPhaseB (sh:Shape) (fin:StackClaim6) (st:List StackClaim6):VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh) >>= fun _ ↦
    grp6T Params17BS.batchT 0 >>= fun v ↦ pure (claimOfBH fin st (v.getD 0 0))
structure InstB where
  Ti:TInst6
  pwA:ℕ→FK
  pwB:List E2→E2→ℕ→FK
  acc:List E2 × E2
end Lvm6.ProgB
