-- H19 fast child verifier and acceptance refinement. Built from CryptoOps #140.
import R16Whole
import R16Deploy
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 210000
namespace Lvm6.H19
open RecursionFast Lvm Lvm.Replay LeanVM.Parameters Ty Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open V V.T24 V.T24N Deploy

def instanceOf (d : Payload) (h : baseOK d = true) (x : Hdr) : TyInst6 :=
  let r := (bound d h).1
  let b : Node.R14.TypedBusFacts24 d.ti := Node.R14.typedBusFacts_progMbT24 d.lay
  ⟨d.ti, Cert.pwOfW (QD.pubBase d.ti) (Lvm6.hdrBytes x).toArray, accFix x, b.depth,
    ⟨r.layout,r.one⟩,r.maps,accFix_len x,b.sc,b.layout,b.keys,b.fix,r.linear,b.mu⟩

def spF (sh : Shape) : VF PhF :=
  VF.bind (fSpongePhase24N sh) fun s => VF.pure (s.1,s.2.map cutF)

def tyF (sh : Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2)
    (tab : List FE2 → FE2) : VF (List FClaim) :=
  VF.bind (fTypedPhase24 sh Ti pw acc tab) fun cs => VF.pure (cs.map cutF)

theorem spTwin (sh : Shape) : TwinF PhF.dec (sp sh) (spF sh) := by
  refine tw_bind (tw_spongePhase24N sh) fun s => tw_pure ?_
  simp only [PhF.dec,mapped,List.map_map,Function.comp_def,cut_dec]

theorem tyTwin (sh : Shape) (i : TyInst6) (hl : QD.TyLayOk i.Ti) (hr : regsOkB i.Ti = true)
    {tab : List FE2 → FE2} (hp : PhiOk tab i.Ti.Q i.Ti.lay) :
    TwinF (List.map FClaim.dec) (ty sh i) (tyF sh i.Ti i.pw i.acc tab) := by
  refine tw_bind (tw_typedPhase24 sh _ _ _ i.ok hl hr hp) fun cs => tw_pure ?_
  simp only [List.map_map,Function.comp_def,cut_dec]

def restF (inst : Inst24) (tab : List FE2 → FE2) (sh : Shape) (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePh24 sh x) fun t =>
  VF.bind (spF sh) fun s =>
  VF.bind (tyF sh (inst x).1 (inst x).2.1 (inst x).2.2 tab) fun cs =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ cs))).length ≤ sh.J₀))
    (VF.bind (fRingPhase24 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ cs)))) fun cl => fWhir19 cl.f cl.v)

def erase (i : Hdr → TyInst6) : Inst24 := fun x => ((i x).Ti,(i x).pw,(i x).acc)

theorem rest_twin (i : Hdr → TyInst6) (sh : Shape) (hM : sh.M = 24)
    (hh : ∀ c, Whir.H19.whirAt24 sh c = Whir.H19.whirP c) (x : Hdr)
    (hl : QD.TyLayOk (i x).Ti) (hr : regsOkB (i x).Ti = true)
    {tab : List FE2 → FE2} (hp : PhiOk tab (i x).Ti.Q (i x).Ti.lay)
    (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (child i) sh x c0.dec) (restF (erase i) tab sh x c0) := by
  unfold rest6 restF child
  refine tw_bindRA (tw_treePh24 sh x) (treeProgS24_ma sh x) fun t ht ↦ ?_
  refine tw_bindRA (spTwin sh) (ma_mapped sh) fun s hs ↦ ?_
  refine tw_bindRA (tyTwin sh (i x) hl hr hp) (ma_ty sh (i x)) fun cs hty ↦ ?_
  rw [stacked_dec]
  unfold batchJ
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: (t.2 ++ (s.2 ++ cs))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact ht c hc
    · exact hs c hc
    · exact hty c hc
  refine tw_bindRA (tw_ringPhase24 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ cs))))
    (ringPhase24_ma sh _ _ hst) fun cl hcl ↦ ?_
  rw [hM] at hcl
  change TwinF id (Whir.H19.whirAt24 sh cl.dec) _
  rw [hh]
  exact tw_whirPw19 cl.f cl.v (Whir.H19.MA_w₀ cl.dec hcl)

def finish (inst : Inst24) (tab : List FE2 → FE2) (sh : Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match (VF.bind (fCommit6 sh) fun c0 => restF inst tab sh (hdrView sh (V.hdrBytes sh π)) c0) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem finish_eq (i : Hdr → TyInst6) (sh : Shape) (hM : sh.M = 24)
    (hh : ∀ c, Whir.H19.whirAt24 sh c = Whir.H19.whirP c) (tab : List FE2 → FE2)
    (hl : ∀ x, QD.TyLayOk (i x).Ti) (hr : ∀ x, regsOkB (i x).Ti = true)
    (hp : ∀ x, PhiOk tab (i x).Ti.Q (i x).Ti.lay)
    (vk : Digest) (π : ByteArray) (acc : List NV) :
    finish (erase i) tab sh π acc =
      replay (prog6 (child i) sh vk (V.hdrBytes sh π)) (acc.map (NV.val π)).reverse := by
  let x := hdrView sh (V.hdrBytes sh π)
  have htwin : TwinF id (prog6 (child i) sh vk (V.hdrBytes sh π))
      (VF.bind (fCommit6 sh) fun c0 ↦ restF (erase i) tab sh x c0) :=
    tw_bindRA (tw_commit6 sh) ((maok24 (erase i)).commit sh) fun c0 hc ↦
      rest_twin i sh hM hh x (hl x) (hr x) (hp x) c0 hc
  unfold finish
  rw [replay_eq, ← List.map_reverse]
  have h := htwin π acc.reverse
  revert h
  generalize (VF.bind (fCommit6 sh) fun c0 ↦ restF (erase i) tab sh (hdrView sh (V.hdrBytes sh π)) c0) π acc.reverse = u
  generalize replayP (prog6 (child i) sh vk (V.hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb,hrest⟩ := h
    rename_i b a
    obtain ⟨b1,b2⟩ := b
    obtain ⟨a1,a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

def data (d : Payload) : Inst24 := fun x =>
  (d.ti, Cert.pwOfW (QD.pubBase d.ti) (Lvm6.hdrBytes x).toArray, accFix x)

def verify (d : Payload) := VS6 shV24 (finish (data d) (Deploy.eval d) P17T24)
noncomputable def family (i : Hdr → TyInst6) (vk : Digest) := prog6 (child i) P17T24 vk
noncomputable def scheme (i : Hdr → TyInst6) (vk : Digest) := schemeP shV24 vk (family i vk)

theorem refines (d : Payload) (hg : baseOK d = true)
    (vk c : Digest) (π : RecursionFast.Proof) (L : Log)
    (h : (verify d vk c π).runLog L = some true) :
    ((scheme (instanceOf d hg) vk).V c π).runLog L = some true := by
  let i := instanceOf d hg
  have g := (bound d hg).1
  have htab : PhiOk (Deploy.eval d) d.ti.Q d.ti.lay :=
    fun pt => (congrFun (Deploy.eval_eq d) pt).trans ((PT.eval8_eq _ pt).trans (phiChk_ok g.layout g.phi pt))
  have hF (bytes acc) : finish (data d) (Deploy.eval d) P17T24 bytes acc =
      (fun x tr ↦ replay (family i vk x) tr.reverse)
        ((bl bytes).take (V.hdrLen shV24)) (acc.map (NV.val bytes)) := by
    exact (finish_eq i P17T24 rfl Whir.H19.opening24_actual (Deploy.eval d) (fun _ => g.tyLay)
      (fun _ => g.regs) (fun _ => htab) vk bytes acc).trans (by rw [V.hdrBytes_eq];rfl)
  unfold verify at h
  rw [VS6_refines shV24 vk (fun x tr ↦ replay (family i vk x) tr.reverse) _ hF] at h
  exact replay_refines shV24 vk _ L c π h

#print axioms instanceOf
#print axioms rest_twin
#print axioms finish_eq
#print axioms refines
end Lvm6.H19
