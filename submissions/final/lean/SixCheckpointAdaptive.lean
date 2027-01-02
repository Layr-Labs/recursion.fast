import SixCheckpointFollow

set_option autoImplicit false

namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed Lvm6.Whir
open scoped ENNReal

theorem noQuery_of_follows {α : Type} : ∀ {p : VerifierProgram α} {os : List Op},
    Follows p os → NoOpn os → Lvm6.Whir.NoQuery p
  | .ret _, _, _, _ => noQuery_ret _
  | .fail, _, _, _ => noQuery_fail
  | .grind _ _, _, h, _ => False.elim h
  | .read _, _, h, ho => noQuery_read fun x =>
      noQuery_of_follows (h.2 x) (fun i hi => ho i (List.mem_of_mem_tail hi))
  | .sample _, _, h, ho => noQuery_sample fun c =>
      noQuery_of_follows (h.2 c) (fun i hi => ho i (List.mem_of_mem_tail hi))
  | .commit _ _ _, _, h, ho => noQuery_commit
      (noQuery_of_follows h.2 (fun i hi => ho i (List.mem_of_mem_tail hi)))
  | .query i _ _, _, h, ho => False.elim (ho i (List.mem_of_head? h.1))

private def firstTree (h : List Ev) : Prop :=
  ∃ wd0 Wc, (commits h)[0]? = some (23, wd0, Wc)

private theorem firstTree_append {h₀ l : List Ev} (hl : commits l = []) (h : firstTree h₀) : firstTree (h₀ ++ l) := by
  obtain ⟨wd0, Wc, hc⟩ := h
  refine ⟨wd0, Wc, ?_⟩
  rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc

private noncomputable def liftFollows {α : Type} {p : VerifierProgram α} {os : List Op}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ℝ≥0∞}
    (hF : Follows p os) (ho : noOpnB os = true) (S : Spec p Pre Post εmax 0 0) :
    ASpecFam p Pre Post εmax :=
  ASpecFam.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S

private noncomputable def commitPinned :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧
        firstTree h ∧ Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ firstTree h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W, b, x, ds, y, y', rfl, -, -⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨64, W, ?_⟩
    simp [VerifierProgram.commits_app, hp, commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2⟩) le_rfl le_rfl le_rfl


open Classical in
noncomputable def doomAdaptive (hL : LadBOkMchg) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (rest Ti x y c0 c1) (fun h ↦ JTB c0 c1 h ∧ firstTree h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn :=
  ((liftFollows (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((phaseSpec Ti hok hlay hc x y c0 c1).frame firstTree
      (fun _ _ hr hj ↦ firstTree_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦
  if hm : maLength o then
    ((liftFollows (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ firstTree h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]; exact hj.2.1,
              firstTree_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, fun c hc' ↦ hst c (by simp [hc'])⟩⟩,
          ⟨hp.1.1.2.1, hp.1.1.2.2.1, hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openASpecDB hL cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1, hp.2.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl

open Classical in
noncomputable def foundAdaptive (hL : LadBOkMchg) (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6)
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (rest Ti x y c0 c1) (fun h ↦ foundT Ti x c0 c1 h ∧ firstTree h)
      (fun b h ↦ b = true → found Ti x h ∧ RGB h) Params17BS.εIB_enn :=
  (liftFollows (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).frame firstTree
      (fun _ _ hr hj ↦ firstTree_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).bind' fun o ↦
  if hm : maLength o then
    ((liftFollows (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ foundT Ti x c0 c1 h ∧ firstTree h)
          fun h₀ l hr hj ↦ ⟨foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            firstTree_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGoodA_B hL cl).some.frameAll
        (fun h ↦ found Ti x h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l h ↦ ⟨found_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨⟨hp.2.1.2.1, hp.2.2⟩, hp.2.1.1, hp.1.1, fun q hq hcl ↦
          (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl

private noncomputable def restAdaptive (hL : LadBOkMchg) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (rest Ti x y c0 c1)
      (fun h ↦ IDBc.pinned h ∧ (commits h).length = 1 ∧ firstTree h ∧ TiedB c0 c1 h)
      (fun b h ↦ b = true → found Ti x h ∧ RGB h) Params17BS.εIB_enn := by
  classical
  refine (ASpecFam.exPre (ι := Bool) (Pre := casePre (fun h ↦ foundT Ti x c0 c1 h ∧ firstTree h)
    (fun h ↦ JTB c0 c1 h ∧ firstTree h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomAdaptive hL Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun _ _ hb ht ↦ by simp [hb] at ht) le_rfl
    · exact foundAdaptive hL Ti x y c0 c1 h0 h1
  · by_cases hf : found Ti x h
    · exact ⟨true,⟨hf,hp.2.1,hp.2.2.2⟩,hp.2.2.1⟩
    · exact ⟨false,⟨hp.1,hp.2.1,hp.2.2.2⟩,hp.2.2.1,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩

open Classical in
noncomputable def adaptive (hL : LadBOkMchg) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (bytes : List UInt8) :
    ASpecFam (prog Ti bytes) (fun h ↦ h = [])
      (fun b h ↦ b = true → found Ti (hdrView P17B bytes) h ∧ RGB h) Params17BS.εIB_enn :=
  (liftFollows Ty.fp_e2Read.follows rfl
    ((e2ReadSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
      (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)).bind' fun y ↦
  (liftFollows commitB_follows commitNoOpen
    ((commitPinned.retInv (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) commitB_ma.ret).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl)).bind' fun c ↦
  if hm : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
    (restAdaptive hL Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl

end Lvm6.KBB.Four
