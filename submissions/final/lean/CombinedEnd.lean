import SixCheckpointChain
import Lvm6XBFront
import Subfield32TwinVTwBW
import Lvm6LenRun
import Lvm6LenP18
import CombinedChain
import SixCheckpointNode
import Lvm6VTwBFast
import Lvm6NodeBThm
import Lvm6UnionBSnd

-- SixCheckpointFollow.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.XB (tPB)
open Lvm6.Subfield32.Deployed
theorem scheduleParts:opsOf (levsB P17B) (sched6B P17B) =
    [.rd] ++ (opsOf (levsB P17B) (commitPartB P17B) ++ (opsOf (levsB P17B) phaseItems ++
      (opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B)))):=by decide +kernel
theorem phaseNoOpen:noOpnB (opsOf (levsB P17B) phaseItems)=true:=by decide +kernel
theorem commitNoOpen:noOpnB (opsOf (levsB P17B) (commitPartB P17B))=true:=by decide +kernel
theorem ringNoOpen:noOpnB (opsOf (levsB P17B) (ringPartB P17B))=true:=by decide +kernel
theorem commitB_ops:opsOf (levsB P17B) (commitPartB P17B) =
    [.cap 23 64] ++ ([.smp] ++ ((.rd :: List.replicate 44 .smp) ++ ([.rd] ++ ([.rd] ++ [])))):=by decide +kernel
theorem commitB_follows:Follows ProgB.commitB (opsOf (levsB P17B) (commitPartB P17B)):=by
  rw [commitB_ops,Lvm6.Subfield32.Deployed.commitB_eq]
  exact Follows.bind' ⟨rfl,rfl⟩ fun _ ↦ Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ rfl
theorem follows (hO:Lvm6.Subfield32.Deployed.OpsDBEq) (Ti:Ty.TInst6) (bytes:List UInt8) :
    Follows (prog Ti bytes) (opsOf (levsB P17B) (sched6B P17B)):=by
  rw [scheduleParts]
  unfold prog rest
  exact Follows.bind' (Ty.fp_e2Read.follows) fun _ ↦ Follows.bind' commitB_follows fun c ↦
    Follows.bind' (phaseFollows _ _ _ _) fun o ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦
    whirPB_follows hO cl
def LadBtB:Prop:=Lvm6.Subfield32.Deployed.midB0L.L.t=tPB Lvm6.Subfield32.Deployed.midB0L.i ∧
    Lvm6.Subfield32.Deployed.midB1.L.t=tPB Lvm6.Subfield32.Deployed.midB1.i ∧
    Lvm6.Subfield32.Deployed.finB.Fv.t=tPB 2
theorem qlen_tailP2 {t:ℕ→ℕ} {n n' m':ℕ} (L:Lvm6.Whir.TailIface E2 n n' m') (ht wd i TO TQ:ℕ) (vals)
    (hL:L.t=t i):QLen t (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ vals):=by
  unfold Lvm6.Whir.tailP2
  exact QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs _) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os:=[.cap ht wd]) ⟨rfl,rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os:=[.smp]) ⟨rfl,fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
      fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
        ⟨List.length_ofFn.trans hL,fun _ ↦ trivial⟩) fun _ ↦ trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (by unfold VerifierProgram.require; split <;> trivial)
    fun _ ↦ trivial
theorem qlen_ladPS_mid {t:ℕ→ℕ} {n ℓ n' ℓ':ℕ} (M:Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest:Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ') (ht:M.L.t=t M.i)
    (hrest : ∀ w σ,QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w σ))
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ:E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_tailP2 M.L M.ht M.wd M.i M.TO M.TQ _ ht) fun _ ↦ hrest _ _
theorem qlen_ladPS_finEIS {t:ℕ→ℕ} (TF TQ b:ℕ) (pl:Lvm6.Whir.PLv) (i κ ℓ h kq t' c:ℕ) (hκ:κ < 64)
    (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hc:0 < c) (hch:c * h≤128) (ht:t'≤(kq + 1) * c)
    (h4:(Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht).Fv.t=t i)
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ:E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.fin (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT TF ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs (2 ^ κ + ℓ)) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (show Follows Lvm6.Whir.chalE2.sep [Op.smp] from ⟨rfl,fun _ ↦ rfl⟩)
      (noOpn_of [Op.smp] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT TQ kq) (Lvm6.Whir.noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4,fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ trivial) fun _ ↦ trivial
theorem qlen_finB (hT:LadBtB) (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ:E2) :
    QLen tPB (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) :=
  qlen_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT.2.2 w σ
theorem qlen_whirPB (hT:LadBtB) (cl:(List E2→E2) × E2):QLen tPB (Lvm6.Subfield32.Deployed.whirPB cl) :=
  qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ hT.1 (fun _ _ ↦ qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ hT.2.1
    (fun w σ ↦ qlen_finB hT w σ) _ _) _ _
theorem qlenOf {α:Type} {t:ℕ→ℕ} {p:VerifierProgram α} {os:List Op} (h:Follows p os)
    (ho:noOpnB os=true):QLen t p:=qlen_of_follows h (noOpn_of _ ho)
theorem qlen_commitB:QLen tPB ProgB.commitB:=by
  have h:=commitB_follows
  have ho:=commitNoOpen
  generalize ProgB.commitB=p at h ⊢
  generalize opsOf (levsB P17B) (commitPartB P17B)=os at h ho
  exact qlenOf h ho
theorem qlen_ringB (fin:StackClaim6) (st:List StackClaim6):QLen tPB (ProgB.ringPhaseB P17B fin st):=by
  have h:=ringPhaseB_follows P17B (levsB P17B) fin st
  have ho:=ringNoOpen
  generalize ProgB.ringPhaseB P17B fin st=q at h ⊢
  generalize opsOf (levsB P17B) (ringPartB P17B)=os at h ho
  exact qlenOf h ho
theorem qlenPhase (Ti:Ty.TInst6) (x:Hdr) (y:E2):QLen tPB (openingPhase Ti x y) :=
  qlenOf (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
theorem qlenRest (hT:LadBtB) (Ti:Ty.TInst6) (x:Hdr) (y:E2) (c0 c1:StackClaim6):QLen tPB (rest Ti x y c0 c1):=by
  unfold rest
  exact QLen.bind' (qlenPhase _ _ _) fun _ ↦ QLen.bind' (qlen_ringB _ _) fun cl ↦ qlen_whirPB hT cl
theorem qlen (hT:LadBtB) (Ti:Ty.TInst6) (bytes:List UInt8):QLen tPB (prog Ti bytes):=by
  unfold prog
  exact QLen.bind' (show QLen tPB e2Read from QLen.bind' (fun _ ↦ trivial) (fun _ ↦ trivial)) fun _ ↦
    QLen.bind' qlen_commitB fun _ ↦ qlenRest hT _ _ _ _ _
end Lvm6.KBB.Four
end

-- SixCheckpointAdaptive.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed Lvm6.Whir
open scoped ENNReal
theorem noQuery_of_follows {α:Type} : ∀ {p:VerifierProgram α} {os:List Op},
    Follows p os→NoOpn os→Lvm6.Whir.NoQuery p
  | .ret _,_,_,_ => noQuery_ret _
  | .fail,_,_,_ => noQuery_fail
  | .grind _ _,_,h,_ => False.elim h
  | .read _,_,h,ho => noQuery_read fun x =>
      noQuery_of_follows (h.2 x) (fun i hi => ho i (List.mem_of_mem_tail hi))
  | .sample _,_,h,ho => noQuery_sample fun c =>
      noQuery_of_follows (h.2 c) (fun i hi => ho i (List.mem_of_mem_tail hi))
  | .commit _ _ _,_,h,ho => noQuery_commit
      (noQuery_of_follows h.2 (fun i hi => ho i (List.mem_of_mem_tail hi)))
  | .query i _ _,_,h,ho => False.elim (ho i (List.mem_of_head? h.1))
private def firstTree (h:List Ev):Prop :=
  ∃ wd0 Wc,(commits h)[0]? = some (23,wd0,Wc)
private theorem firstTree_append {h₀ l:List Ev} (hl:commits l=[]) (h:firstTree h₀):firstTree (h₀ ++ l):=by
  obtain ⟨wd0,Wc,hc⟩:=h
  refine ⟨wd0,Wc,?_⟩
  rw [VerifierProgram.commits_app,hl,List.append_nil]; exact hc
private noncomputable def liftFollows {α:Type} {p:VerifierProgram α} {os:List Op}
    {Pre:List Ev→Prop} {Post:α→List Ev→Prop} {εmax:ℝ≥0∞}
    (hF:Follows p os) (ho:noOpnB os=true) (S:Spec p Pre Post εmax 0 0) :
    ASpecFam p Pre Post εmax :=
  ASpecFam.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S
private noncomputable def commitPinned :
    Spec ProgB.commitB (fun h ↦ commits h=[])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1 ∧
        firstTree h∧Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ firstTree h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W,b,x,ds,y,y',rfl,-,-⟩:=Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨64,W,?_⟩
    simp [VerifierProgram.commits_app,hp,commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1,hp.1.2.1,hp.2,hp.1.2.2⟩) le_rfl le_rfl le_rfl
open Classical in
noncomputable def doomAdaptive (hL:LadBOkMchg) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (x:Hdr) (y:E2) (c0 c1:StackClaim6) (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    ASpecFam (rest Ti x y c0 c1) (fun h ↦ JTB c0 c1 h∧firstTree h∧Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b=false) Params17BS.εIB_enn :=
  ((liftFollows (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((phaseSpec Ti hok hlay hc x y c0 c1).frame firstTree
      (fun _ _ hr hj ↦ firstTree_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦
  if hm:maLength o then
    ((liftFollows (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1∧firstTree h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app,ringPhaseB_noCommit P17B _ _ h₀ l hr,List.append_nil]; exact hj.2.1,
              firstTree_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1,hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨hfinH,hst⟩:=hq
            exact ⟨⟨hst c0 (by simp),hst c1 (by simp)⟩,hfinH,fun c hc' ↦ hst c (by simp [hc'])⟩⟩,
          ⟨hp.1.1.2.1,hp.1.1.2.2.1,hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl:cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openASpecDB hL cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1,hp.2.2.2,hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl
open Classical in
noncomputable def foundAdaptive (hL:LadBOkMchg) (Ti:TInst6) (x:Hdr) (y:E2) (c0 c1:StackClaim6)
    (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    ASpecFam (rest Ti x y c0 c1) (fun h ↦ foundT Ti x c0 c1 h∧firstTree h)
      (fun b h ↦ b=true→found Ti x h∧RGB h) Params17BS.εIB_enn :=
  (liftFollows (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).frame firstTree
      (fun _ _ hr hj ↦ firstTree_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).bind' fun o ↦
  if hm:maLength o then
    ((liftFollows (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ foundT Ti x c0 c1 h∧firstTree h)
          fun h₀ l hr hj ↦ ⟨foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            firstTree_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1,hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGoodA_B hL cl).some.frameAll
        (fun h ↦ found Ti x h∧cl.Multiaffine 22 ∧
          ∀ q∈Lvm6.Subfield32.Deployed.IDBc.ball h,cl.Holds 22 q→q∈Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l h ↦ ⟨found_append l h.1,h.2.1,fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨⟨hp.2.1.2.1,hp.2.2⟩,hp.2.1.1,hp.1.1,fun q hq hcl ↦
          (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp),(hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1,cl,hp.2.2.1,hp.2.2.2,hp.1 hb⟩) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl
private noncomputable def restAdaptive (hL:LadBOkMchg) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (x:Hdr) (y:E2) (c0 c1:StackClaim6) (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    ASpecFam (rest Ti x y c0 c1)
      (fun h ↦ IDBc.pinned h∧(commits h).length=1∧firstTree h∧TiedB c0 c1 h)
      (fun b h ↦ b=true→found Ti x h∧RGB h) Params17BS.εIB_enn:=by
  classical
  refine (ASpecFam.exPre (ι:=Bool) (Pre:=casePre (fun h ↦ foundT Ti x c0 c1 h∧firstTree h)
    (fun h ↦ JTB c0 c1 h∧firstTree h∧Doomed IDBc.cands (eligibleStack Ti x y) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomAdaptive hL Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun _ _ hb ht ↦ by simp [hb] at ht) le_rfl
    · exact foundAdaptive hL Ti x y c0 c1 h0 h1
  · by_cases hf:found Ti x h
    · exact ⟨true,⟨hf,hp.2.1,hp.2.2.2⟩,hp.2.2.1⟩
    · exact ⟨false,⟨hp.1,hp.2.1,hp.2.2.2⟩,hp.2.2.1,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩
open Classical in
noncomputable def adaptive (hL:LadBOkMchg) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (bytes:List UInt8) :
    ASpecFam (prog Ti bytes) (fun h ↦ h=[])
      (fun b h ↦ b=true→found Ti (hdrView P17B bytes) h∧RGB h) Params17BS.εIB_enn :=
  (liftFollows Ty.fp_e2Read.follows rfl
    ((e2ReadSpec0 (εmax:=Params17BS.εIB_enn) (fun h ↦ commits h=[])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
      (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)).bind' fun y ↦
  (liftFollows commitB_follows commitNoOpen
    ((commitPinned.retInv (fun c ↦ c.1.Multiaffine 22∧c.2.Multiaffine 22) commitB_ma.ret).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl)).bind' fun c ↦
  if hm:c.1.Multiaffine 22∧c.2.Multiaffine 22 then
    (restAdaptive hL Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl
end Lvm6.KBB.Four
end

-- CombinedEnd.lean
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Snd
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (pick6)
open Lvm6.Ty (phiVarsE)
open scoped NNReal ENNReal
def ok₂ (vk c:Digest) (x:List UInt8):Bool :=
  (Lvm.u64At ⟨x.toArray⟩ 8 == 1) && V.hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩
private theorem getBang_take824 (π:Proof) {k:ℕ} (hk:k < 824) :
    (ByteArray.mk (π.data.toList.take 824).toArray).get! k=π.get! k:=by
  rw [Lvm.Replay.get!_bl,Lvm.Replay.bl_mk,Lvm.Replay.get!_bl]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hk,if_true,Lvm.Replay.bl]
theorem u64At_take (π:Proof):Lvm.u64At ⟨(π.data.toList.take 824).toArray⟩ 8=Lvm.u64At π 8:=by
  unfold Lvm.u64At
  simp only [getBang_take824 π (show 8 + 0 < 824 by omega),
    getBang_take824 π (show 8 + 1 < 824 by omega),
    getBang_take824 π (show 8 + 2 < 824 by omega),
    getBang_take824 π (show 8 + 3 < 824 by omega),
    getBang_take824 π (show 8 + 4 < 824 by omega),
    getBang_take824 π (show 8 + 5 < 824 by omega),
    getBang_take824 π (show 8 + 6 < 824 by omega),
    getBang_take824 π (show 8 + 7 < 824 by omega)]
theorem ok_schemeBU (Φ:Phases) (vk:Digest) (P:List UInt8→VerifierProgram Bool)
    (ok:Digest→List UInt8→Bool) (c:Digest) (x:List UInt8) :
    (schemeBU Φ vk P ok).ok c x=ok c x:=rfl
private theorem eq_of_stmtOk {c:Digest} {y:Hdr} (h:stmtOk c y=true):c=stmtOf y :=
  @of_decide_eq_true _ _ h
theorem hdrB_of_ok {vk c:Digest} {x:List UInt8} (h:ok₂ vk c x=true) :
    (hdrView P17B x).b=1∧c=nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk=vk∧(hdrView P17B x).accIn.1.length=phiVarsE:=by
  unfold ok₂ at h
  obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
  have hb:(hdrView P17B x).b=1:=(rdU64_eq_one x 8).mpr (beq_iff_eq.mp h1)
  have hchk:=hdrView_of_checks P17B vk c x h2
  have hc:c=nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat):=by
    have hs:c=stmtOf (hdrView P17B x):=eq_of_stmtOk hchk.2.1
    rw [hs,stmtOf,ite_eq_right (by rw [hb]; decide),leafStmtF_eq,nodeStmtF_eq]
  exact ⟨hb,hc,hchk.2.2,hchk.1.pt_len⟩
private theorem ksP_cellTgt_lt (n:ℕ):Lvm6.Node.Dep.ksP.cellTgt n < 3 * 2 ^ 20:=by
  unfold Lvm6.KSP.KSParams.cellTgt
  cases hf:Lvm6.Node.Dep.ksP.fams.find? (·.holds n) with
  | none => norm_num
  | some f =>
    have hmem:f∈Lvm6.Node.Dep.ksP.fams:=List.mem_of_find?_eq_some hf
    have hholds:f.holds n=true:=List.find?_some (p:=fun x:Lvm6.KSP.KSFam => x.holds n) hf
    have hbound : ∀ g∈Lvm6.Node.Dep.ksP.fams,0 < g.w∧g.tb + (g.w - 1) * g.ts + 2 ^ g.cap≤3 * 2 ^ 20:=by
      decide
    obtain ⟨hw,hle⟩:=hbound f hmem
    have hholds':f.c0≤n∧n < f.c0 + f.w * 2 ^ f.cap:=of_decide_eq_true hholds
    have hdiv:(n - f.c0) / f.w < 2 ^ f.cap:=Nat.div_lt_of_lt_mul (by omega)
    have hmod:(n - f.c0) % f.w < f.w:=Nat.mod_lt _ hw
    have hmul:(n - f.c0) % f.w * f.ts≤(f.w - 1) * f.ts:=Nat.mul_le_mul_right _ (by omega)
    dsimp only [Lvm6.KSP.KSFam.tgtOf,Lvm6.KSP.KSFam.tgt]
    omega
private theorem tiOfL_ksW_lt (lay:Lvm.Typed.Lay) (y:ℕ) :
    (Lvm6.Node.Ti.tiOfL lay).ksW y < 3 * 2 ^ 20 :=
  ksP_cellTgt_lt (Lvm6.KSP.cellOfWord lay y)
private theorem ksP_cellTgt_nv (n:ℕ) : ¬ Lvm6.NodeB.yVirtW (Lvm6.Node.Dep.ksP.cellTgt n):=by
  unfold Lvm6.KSP.KSParams.cellTgt
  cases hf:Lvm6.Node.Dep.ksP.fams.find? (·.holds n) with
  | none => exact Lvm6.NodeB.not_yVirtW_of_lt (by norm_num)
  | some f =>
    have hmem:f∈Lvm6.Node.Dep.ksP.fams:=List.mem_of_find?_eq_some hf
    have hholds:f.holds n=true:=List.find?_some (p:=fun x:Lvm6.KSP.KSFam => x.holds n) hf
    have hbound : ∀ g∈Lvm6.Node.Dep.ksP.fams,0 < g.w ∧ ∀ l < g.w,
        g.tb + l * g.ts + 2 ^ g.cap≤2 ^ 21 + 224 * 2 ^ 12∨2 ^ 21 + 249 * 2 ^ 12≤g.tb + l * g.ts ∨
          (2 ^ 21 + 224 * 2 ^ 12≤g.tb + l * g.ts ∧
            3008≤(g.tb + l * g.ts - (2 ^ 21 + 224 * 2 ^ 12)) % 2 ^ 12 ∧
            (g.tb + l * g.ts - (2 ^ 21 + 224 * 2 ^ 12)) % 2 ^ 12 + 2 ^ g.cap≤2 ^ 12):=by
      decide
    obtain ⟨hw,hall⟩:=hbound f hmem
    have hholds':f.c0≤n∧n < f.c0 + f.w * 2 ^ f.cap:=of_decide_eq_true hholds
    have hdiv:(n - f.c0) / f.w < 2 ^ f.cap:=Nat.div_lt_of_lt_mul (by omega)
    have hmod:(n - f.c0) % f.w < f.w:=Nat.mod_lt _ hw
    generalize hb:f.tb + (n - f.c0) % f.w * f.ts=base at *
    have hc:=hall _ hmod
    rw [hb] at hc
    dsimp only [Lvm6.KSP.KSFam.tgtOf,Lvm6.KSP.KSFam.tgt]
    rw [hb]
    generalize hrow:(n - f.c0) / f.w=row at hdiv ⊢
    clear hrow
    unfold Lvm6.NodeB.yVirtW
    rcases hc with h | h | ⟨hl,hm,he⟩
    · omega
    · omega
    · have hrow':row < 2 ^ 12:=by omega
      have hsum:(base - (2 ^ 21 + 224 * 2 ^ 12)) % 2 ^ 12 + row < 2 ^ 12:=by omega
      rw [show base + row - (2 ^ 21 + 224 * 2 ^ 12) =
             (base - (2 ^ 21 + 224 * 2 ^ 12)) + row by omega,
          Nat.add_mod,Nat.mod_eq_of_lt hrow',Nat.mod_eq_of_lt hsum]
      omega
private theorem tiOfL_ksW_nv (lay:Lvm.Typed.Lay) (y:ℕ) :
    ¬ Lvm6.NodeB.yVirtW ((Lvm6.Node.Ti.tiOfL lay).ksW y) :=
  ksP_cellTgt_nv (Lvm6.KSP.cellOfWord lay y)
theorem comRegOk_base6 (hB:V.staticOk6 V.base6=true):PhB.ComRegOk V.base6.Ti:=by
  have hS:=V.staticOk6_ok hB
  refine ⟨hS.streamRegs.com,?_,?_,?_⟩
  · intro y hy
    have hmem:(⟨0,20,.com⟩,Lvm6.Node.Dep.regTgt V.base6.Ti.lay ⟨0,20,.com⟩) ∈
        Lvm6.Node.Dep.regsOf V.base6.Ti.lay .com:=by
      unfold Lvm6.Node.Dep.regsOf
      rw [hS.streamRegs.com]
      exact List.mem_cons_self
    have haff:=(hS.node.regCom.2 _ hmem).2.2 y hy
    simpa only [Lvm6.Node.Dep.regTgt,Nat.zero_add,Nat.add_zero] using haff
  · intro y
    have hti:V.base6.Ti=Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 :=
      Lvm6.Node.Ti.tiOfLM_eq Lvm6.Node.LayQ.layQ6 rfl
    rw [hti]
    exact tiOfL_ksW_lt Lvm6.Node.LayQ.layQ6 y
  · intro y
    have hti:V.base6.Ti=Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 :=
      Lvm6.Node.Ti.tiOfLM_eq Lvm6.Node.LayQ.layQ6 rfl
    rw [hti]
    exact tiOfL_ksW_nv Lvm6.Node.LayQ.layQ6 y
theorem staticB (hB:V.staticOk6 V.base6=true) (x:List UInt8) :
    PhB.StaticB (V.iBdep (hdrView P17B x)).Ti (V.iBdep (hdrView P17B x)).acc :=
  ⟨⟨(V.staticOk6_ok hB).lay,(V.staticOk6_ok hB).one⟩,V.accFix_len _,comRegOk_base6 hB⟩
theorem hngOf (P:List UInt8→VerifierProgram Bool) (h : ∀ x,(P x).NoGrind) :
    ∀ x h',(P x).Reachable h'→grindBits h'=0 :=
  fun x _ hr => reach_grindBits (h x) hr
structure QLenAll (P:List UInt8→VerifierProgram Bool):Prop where
  q : ∀ x,QLen XB.tPB (P x)
noncomputable def P₂:List UInt8→VerifierProgram Bool:=KBB.Four.prog V.base6.Ti
noncomputable def SIB (hB:V.staticOk6 V.base6=true) (x:List UInt8) :
    Spec (P₂ x) (fun h ↦ h=[]) (fun b h ↦ b=true→KBB.Four.found V.base6.Ti (hdrView P17B x) h∧RGB h)
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞) 0 0 :=
  (KBB.Four.chain V.base6.Ti (staticB hB x).ok (V.staticOk6_ok hB).tyLay (comRegOk_base6 hB) x).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge le_rfl le_rfl
noncomputable def SIBMchg (hL:Lvm6.Subfield32.Deployed.LadBOkMchg) (hB:V.staticOk6 V.base6=true) (x:List UInt8) :
    Whir.ASpecFam (P₂ x) (fun h ↦ h=[]) (fun b h ↦ b=true→KBB.Four.found V.base6.Ti (hdrView P17B x) h∧RGB h)
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞) :=
  (KBB.Four.adaptive hL V.base6.Ti (staticB hB x).ok (V.staticOk6_ok hB).tyLay (comRegOk_base6 hB) x).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge
theorem followsP₂ (hO:Lvm6.Subfield32.Deployed.OpsDBEq) (x:List UInt8) :
    Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)):=KBB.Four.follows hO _ _
theorem qlenAll_P₂ (hT:KBB.Four.LadBtB):QLenAll P₂:=⟨KBB.Four.qlen hT _⟩
end Lvm6.Subfield32.Snd
end
