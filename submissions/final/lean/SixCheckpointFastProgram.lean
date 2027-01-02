import SixCheckpointFastClaims
import SixCheckpointChain
import Subfield32TwinVTwBF

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast

def fastFront (x : Hdr) (y : FE2) : VF (SpongeF × OutBF) :=
  VF.bind (fastSponge phiFast6 (FE2.ofE2 x.accIn.2) y) fun s =>
    VF.bind (fastTyped base6.Ti phiFast6G x y s.caller.2.2.wire) fun o => VF.pure (s,o)

def frontDec (p : SpongeF × OutBF) := (p.1.dec,outBD p.2)

theorem frontTwin (hg : guard6 = true) (x : Hdr) (y : FE2) :
    TwinF frontDec (front base6.Ti x y.toE2) (fastFront x y) := by
  let hi := instOkB_dep_fast hg x
  unfold front fastFront
  have h := spongeTwin base6.Ti phiFast6 hi.phi (FE2.ofE2 x.accIn.2) y
  rw [FE2.toE2_ofE2] at h
  exact twP_bind h fun s hs =>
    tw_bind (typedTwin base6.Ti hi.ok hi.lay phiFast6 hi.phi phiFast6G phiFast6G_eq x y _ hs) fun o => tw_pure rfl

def switch (sp : SlotClaimF) (w : BitClaimF) : VF FClaim :=
  VF.bind (fE2Sample gC1) fun mu => VF.bind (fFrobRounds 6) fun rl => VF.pure (frobClaimSF sp w mu rl)

theorem switchTwin (sp : SlotClaimF) (w : BitClaimF) :
    TwinF FClaim.dec (frobEndBSix sp.dec w.dec) (switch sp w) := by
  unfold frobEndBSix switch
  refine tw_bind (tw_e2Sample gC1) fun mu => twP_bind (tw_frobRounds 6) fun rl hl => tw_pure ?_
  rw [frobClaimSF_dec _ _ _ _ hl]
  unfold frobClaimSix
  have h : (fun z => FE2.toE2 (w.om.getD z 0)) = (fun z => (w.om.map FE2.toE2).getD z 0) :=
    funext fun z => toE2_getD w.om z
  rw [h]
  rfl

def fastPhase (x : Hdr) (y : FE2) : VF (FClaim × List FClaim) :=
  VF.bind (fastFront x y) fun p =>
  VF.bind (switch p.1.caller.2.2.slot (wBitOfFB p.2)) fun c => VF.pure (c,remaining base6.Ti p.1 p.2)

def phaseDec (o : FClaim × List FClaim) : PhaseOutput := (o.1.dec,o.2.map FClaim.dec)

theorem phaseTwin (hg : guard6 = true) (hc : regChkB base6.Ti = true) (x : Hdr) (y : FE2) :
    TwinF phaseDec (openingPhase base6.Ti x y.toE2) (fastPhase x y) := by
  unfold openingPhase fastPhase
  refine tw_bind (frontTwin hg x y) fun p => ?_
  have h := switchTwin p.1.caller.2.2.slot (wBitOfFB p.2)
  have hw : (wBitOfFB p.2).dec = PhB.wBitOf (outBD p.2) := by rw [wBitOfFB_eq, wBitOfF_dec]
  rw [hw] at h
  have he : endClaim (frontDec p).1.opening.2.2.2 = p.1.caller.2.2.slot.dec := rfl
  rw [he]
  refine tw_bind h fun c => tw_pure ?_
  exact Prod.ext rfl (remaining_dec _ (instOkB_dep_fast hg x).str hc p.1 p.2)

def simpleRest (x : Hdr) (y : FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind (fastPhase x y) fun o =>
  VF.bind (fRingPhaseB P17B o.1 (c0 :: c1 :: o.2)) fun cl => fWhirPB cl.f cl.v

def simpleProgram (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y => VF.bind fCommitB fun c => simpleRest x y c.1 c.2

theorem programTwin (hg : guard6 = true) (hc : regChkB base6.Ti = true) (xs : List UInt8) :
    TwinF id (prog base6.Ti xs) (simpleProgram (hdrView P17B xs)) := by
  unfold prog simpleProgram
  refine tw_bind tw_e2Read fun y => tw_bindRA tw_commitB commitB_ma fun c hpair => ?_
  unfold rest simpleRest
  refine tw_bindRA (phaseTwin hg hc _ _) (phaseMA _ _ _) fun o ho => ?_
  have hr := tw_ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
  simp only [List.map_cons] at hr
  exact tw_bindRA hr (ringPhaseB_ma P17B _ _ ho.1 (batch_ma ho hpair.1 hpair.2)) fun cl hcl =>
    tw_whirPB cl hcl

noncomputable def decisionSpec (π : ByteArray) (acc : List NV) : Bool :=
  V.replay (prog base6.Ti ((bl π).take (V.hdrLen (toVB P17B)))) (acc.map (NV.val π)).reverse

theorem decisionOfProgram {program : Hdr → VF Bool} (h : ∀ x, program x = simpleProgram x)
    (hg : guard6 = true) (hc : regChkB base6.Ti = true) (π : ByteArray) (acc : List NV) :
    (match program (hdrView P17B (hdrBytesB π)) π acc.reverse with
      | some (b, []) => b | _ => false) = decisionSpec π acc := by
  unfold decisionSpec
  rw [h,replay_eq,← List.map_reverse,← hdrBytesB_eq]
  have ht := programTwin hg hc (hdrBytesB π) π acc.reverse
  revert ht
  generalize simpleProgram (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (prog base6.Ti (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
  intro ht
  cases ht with
  | none => rfl
  | some ht =>
    obtain ⟨hb,hr⟩ := ht
    rename_i b a
    obtain ⟨b1,b2⟩ := b
    obtain ⟨a1,a2⟩ := a
    simp only [id] at hb hr
    subst hb hr
    cases b2 <;> rfl

end Lvm6.KBB.Six.Fast
