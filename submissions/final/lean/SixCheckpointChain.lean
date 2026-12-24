import SixCheckpointClaims
import FourCheckpointProjection
import CombinedChain

section
-- SixCheckpointPhase
set_option autoImplicit false

namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.PhB Lvm6.Ty Lvm6.ProgB Lvm6.SPB
open Lvm.ASM (εS)
open scoped ENNReal

/-- The switch supplies one claim. The other four retain their serialized order. -/
abbrev PhaseOutput := StackClaim6 × List StackClaim6

noncomputable def openingPhase (Ti : TInst6) (x : Hdr) (yB : E2) : VerifierProgram PhaseOutput :=
  front Ti x yB >>= fun p ↦
  frobEndBSix (endClaim p.1.opening.2.2.2) (wBitOf p.2) >>= fun fin ↦
  pure (fin, afterFrob Ti p)

def eligibleStack (Ti : TInst6) (x : Hdr) (yB : E2) (q : Stack) : Prop :=
  spongeGood q ∧ childRelation Ti x yB q

def phaseHolds (out : PhaseOutput) (q : Stack) : Prop :=
  out.1.Holds 22 q ∧ ∀ c ∈ out.2, c.Holds 22 q

theorem phaseDoom (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti)
    (x : Hdr) (yB : E2) :
    DoomSpec (openingPhase Ti x yB) (eligibleStack Ti x yB) phaseHolds := by
  apply K.doomSpec_of
  intro β _ C hst hcard stk R
  refine ⟨?_⟩
  unfold openingPhase
  refine ((frontSpec hst hcard stk R Ti hok hlay hc x yB).mono ?_ (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun p ↦ ?_
  · exact fun _ hd ↦ Doomed.mono hd fun _ h ↦ ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  let extra := fun q : β ↦ (∀ c ∈ afterFrob Ti p, c.Holds 22 (stk q)) ∧ R q
  refine ((frobEndSpecBSix hst hcard stk extra (endClaim p.1.opening.2.2.2) (wBitOf p.2)).mono
    ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fin ↦ ?_
  · exact fun _ hd ↦ Doomed.mono hd fun q h ↦
      let h' := (afterFrobHolds Ti p (stk q)).mpr ⟨h.1,h.2.1⟩
      ⟨h'.1,h'.2,h.2.2⟩
  exact (Spec.ret (Post := fun out ↦ Doomed C (fun q ↦ phaseHolds out (stk q) ∧ R q))
    (fin, afterFrob Ti p)).mono (fun _ hd ↦ Doomed.mono hd fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem phaseMA (Ti : TInst6) (x : Hdr) (yB : E2) :
    RetAll (fun out : PhaseOutput ↦ out.1.Multiaffine 22 ∧ (∀ c ∈ out.2, c.Multiaffine 22) ∧ out.2.length = 4)
      (openingPhase Ti x yB) := by
  unfold openingPhase
  refine RetAll.bind (RetAll.of_forall (fun p ↦ ?_) _)
  apply RetAll.bind
  exact (frobEndB_maSix _ _).mono fun _ hm ↦ ⟨hm, afterFrobMA Ti p, rfl⟩

def phaseItems := (callerItems 13 ++ linkItemsB 13) ++ ([V.Item.E 1] ++ subTB.bus)

theorem frontFollows (L : List V.Lev) (Ti : TInst6) (x : Hdr) (yB : E2) :
    Follows (front Ti x yB) (opsOf L (callerItems 13 ++ linkItemsB 13) ++ [.rd]) := by
  unfold front
  exact Follows.bind' (sponge_follows L _ _ _) fun o ↦
    Follows.bind' (o₂ := []) (typed_follows _ _ _ o.wire) fun _ ↦ rfl

theorem phaseFollows (L : List V.Lev) (Ti : TInst6) (x : Hdr) (yB : E2) :
    Follows (openingPhase Ti x yB) (opsOf L phaseItems) := by
  unfold openingPhase phaseItems
  rw [opsOf_append, opsOf_append L [V.Item.E 1] subTB.bus, ← List.append_assoc]
  refine Follows.bind' (frontFollows L _ _ _) fun p ↦ ?_
  rw [← List.append_nil (opsOf L subTB.bus)]
  exact Follows.bind' (frobEndB_followsSix _ _ L) fun _ ↦ rfl

theorem phaseNC (Ti : TInst6) (x : Hdr) (yB : E2) : Stmt.noCommit (openingPhase Ti x yB) :=
  QK.nc_of_follows (phaseFollows [] Ti x yB) (QK.ops_nocap [] _
    (QK.allS_append (QK.allS_append (allS_caller 13) (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _))
      (QK.allS_append (by simp [QK.AllS,QK.simpleB]) (QK.allS_append (by simp [QK.AllS,QK.simpleB])
        (QK.allS_rep (by simp [QK.AllS,QK.simpleB]) _)))))

end Lvm6.KBB.Six

end

set_option autoImplicit false

namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed
open scoped ENNReal

noncomputable def rest (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6) : VerifierProgram Bool :=
  openingPhase Ti x y >>= fun o ↦
    ringPhaseB P17B o.1 (c0 :: c1 :: o.2) >>= fun cl ↦ whirPB cl

noncomputable def prog (Ti : TInst6) (bytes : List UInt8) : VerifierProgram Bool :=
  e2Read >>= fun y ↦ commitB >>= fun c ↦ rest Ti (hdrView P17B bytes) y c.1 c.2

def maLength (o : PhaseOutput) : Prop :=
  o.1.Multiaffine 22 ∧ (∀ c ∈ o.2, c.Multiaffine 22) ∧ o.2.length = 4

theorem batch_len {o : PhaseOutput} (h : maLength o) (c0 c1 : StackClaim6) :
    (c0 :: c1 :: o.2).length + 1 ≤ P17B.J₀ := by
  simp only [List.length_cons, h.2.2]
  decide

theorem batch_ma {o : PhaseOutput} (h : maLength o) {c0 c1 : StackClaim6}
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ∀ c ∈ c0 :: c1 :: o.2, c.Multiaffine 22 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h0
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h1
  exact h.2.1 c hc

end Lvm6.KBB.Six

namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed
open scoped ENNReal

noncomputable def rest (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6) : VerifierProgram Bool :=
  openingPhase Ti x y >>= fun o ↦
    ringPhaseB P17B o.1 (c0 :: c1 :: o.2) >>= fun cl ↦ whirPB cl

noncomputable def prog (Ti : TInst6) (bytes : List UInt8) : VerifierProgram Bool :=
  e2Read >>= fun y ↦ commitB >>= fun c ↦ rest Ti (hdrView P17B bytes) y c.1 c.2

def found (Ti : TInst6) (x : Hdr) (h : List Ev) : Prop :=
  IDBc.pinned h ∧ ∃ q ∈ IDBc.cands h, ∃ y : E2, eligibleStack Ti x y q

theorem found_append {Ti : TInst6} {x : Hdr} {h : List Ev} (l : List Ev)
    (hf : found Ti x h) : found Ti x (h ++ l) :=
  ⟨IDBc.pinned_append h l hf.1, by rw [IDBc.cands_append h l hf.1]; exact hf.2⟩

def foundT (Ti : TInst6) (x : Hdr) (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  found Ti x h ∧ (commits h).length = 1 ∧ TiedB c0 c1 h

theorem foundT_append {Ti : TInst6} {x : Hdr} {c0 c1 : StackClaim6} {h l : List Ev}
    (hn : commits l = []) (ht : foundT Ti x c0 c1 h) : foundT Ti x c0 c1 (h ++ l) :=
  ⟨found_append l ht.1, by rw [VerifierProgram.commits_app, hn, List.append_nil]; exact ht.2.1,
    TiedB.append l ht.1.1 ht.2.2⟩

noncomputable def foundTSpec {α : Type} (p : VerifierProgram α) (hn : Stmt.noCommit p) (Ti : TInst6)
    (x : Hdr) (c0 c1 : StackClaim6) :
    Spec p (foundT Ti x c0 c1) (fun _ h ↦ foundT Ti x c0 c1 h) Params17BS.εIB_enn 0 0 :=
  ((specTriv p).frame _ fun h l hr hf ↦ foundT_append (hn h l hr) hf).mono
    (fun _ h ↦ ⟨trivial,h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

def maLength (o : PhaseOutput) : Prop :=
  o.1.Multiaffine 22 ∧ (∀ c ∈ o.2, c.Multiaffine 22) ∧ o.2.length = 3

theorem batch_len {o : PhaseOutput} (h : maLength o) (c0 c1 : StackClaim6) :
    (c0 :: c1 :: o.2).length + 1 ≤ P17B.J₀ := by
  simp only [List.length_cons, h.2.2]
  decide

theorem batch_ma {o : PhaseOutput} (h : maLength o) {c0 c1 : StackClaim6}
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ∀ c ∈ c0 :: c1 :: o.2, c.Multiaffine 22 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h0
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h1
  exact h.2.1 c hc

noncomputable def phaseSpec (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) :
    Spec (openingPhase Ti x y) (fun h ↦ JTB c0 c1 h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun o h ↦ Doomed IDBc.cands (phaseHolds o) h ∧ JTB c0 c1 h) Params17BS.εIB_enn 0 0 :=
  (phaseSpecB (phaseDoom Ti hok hlay hc x y) (phaseNC Ti x y) c0 c1 (fun _ ↦ True)).mono
    (fun _ h ↦ ⟨h.1,h.2.mono fun _ hq ↦ hq.1⟩)
    (fun _ _ h ↦ ⟨h.1.mono fun _ hq ↦ ⟨hq,trivial⟩,h.2⟩) le_rfl le_rfl le_rfl

open Classical in
noncomputable def doomRest (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (rest Ti x y c0 c1) (fun h ↦ JTB c0 c1 h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  ((phaseSpec Ti hok hlay hc x y c0 c1).retInv maLength (phaseMA Ti x y).ret).bind' fun o ↦
  if hm : maLength o then
    (((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, fun c hc' ↦ hst c (by simp [hc'])⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openSpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
noncomputable def foundRest (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6)
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (rest Ti x y c0 c1) (foundT Ti x c0 c1)
      (fun b h ↦ b = true → found Ti x h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).retInv maLength (phaseMA Ti x y).ret).bind' fun o ↦
  if hm : maLength o then
    (((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (foundT Ti x c0 c1) fun h₀ l hr hj ↦ foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGood_B cl).some.frame
        (fun h ↦ found Ti x h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨found_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def restSpec (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (rest Ti x y c0 c1) (JTB c0 c1) (fun b h ↦ b = true → found Ti x h ∧ RGB h)
      Params17BS.εIB_enn 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (foundT Ti x c0 c1)
    (fun h ↦ JTB c0 c1 h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomRest Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h) (fun _ _ hb ht ↦ by
        simp [hb] at ht) le_rfl le_rfl le_rfl
    · exact foundRest Ti x y c0 c1 h0 h1
  · by_cases hf : found Ti x h
    · exact ⟨true,hf,hp.2.1,hp.2.2⟩
    · exact ⟨false,hp,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩

open Classical in
noncomputable def chain (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (bytes : List UInt8) :
    Spec (prog Ti bytes) (fun h ↦ h = [])
      (fun b h ↦ b = true → found Ti (hdrView P17B bytes) h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((e2ReadSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
    (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun y ↦
  ((commitSpecB.retInv (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) commitB_ma.ret).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
  if hm : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
    (restSpec Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four
