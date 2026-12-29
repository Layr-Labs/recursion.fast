import HPQ2Rep
import Subfield32Budget
import Subfield32Machine
import LvmXLoop
import LvmXLookup
import Lvm6WhirCommit
import LvmXField
import LvmFieldE2
import Lvm6XDescFold
import CombinedWire
import Subfield32MachineOps
import Subfield32Inverse
import Subfield32Static
import Lvm6FDSemLam
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
def OpenTwin (Pw:StackClaim6→VerifierProgram Bool) (fw:(List FE2→FE2)→FE2→VF Bool):Prop :=
  ∀ c:FClaim,c.dec.Multiaffine 22→TwinF id (Pw c.dec) (fw c.f c.v)
theorem openTwin_leader:OpenTwin Lvm6.Subfield32.Deployed.whirPB fWhirPB:=fun c hc => tw_whirPB c hc
def simpleRestW (fw:(List FE2→FE2)→FE2→VF Bool) (x:Hdr) (y:FE2) (c0 c1:FClaim):VF Bool :=
  VF.bind (fastPhase x y) fun o =>
  VF.bind (fRingPhaseB P17B o.1 (c0 :: c1 :: o.2)) fun cl => fw cl.f cl.v
def simpleProgramW (fw:(List FE2→FE2)→FE2→VF Bool) (x:Hdr):VF Bool :=
  VF.bind fReadF fun y => VF.bind fCommitB fun c => simpleRestW fw x y c.1 c.2
theorem simpleProgramW_leader:simpleProgramW fWhirPB=simpleProgram:=rfl
theorem programTwinW {Pw:StackClaim6→VerifierProgram Bool} {fw:(List FE2→FE2)→FE2→VF Bool}
    (hw:OpenTwin Pw fw) (hg:guard6=true) (hc:regChkB base6.Ti=true) (xs:List UInt8) :
    TwinF id (progW Pw base6.Ti xs) (simpleProgramW fw (hdrView P17B xs)):=by
  unfold progW simpleProgramW
  refine tw_bind tw_e2Read fun y => tw_bindRA tw_commitB commitB_ma fun c hpair => ?_
  unfold restW simpleRestW
  refine tw_bindRA (phaseTwin hg hc _ _) (phaseMA _ _ _) fun o ho => ?_
  have hr:=tw_ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
  simp only [List.map_cons] at hr
  exact tw_bindRA hr (ringPhaseB_ma P17B _ _ ho.1 (batch_ma ho hpair.1 hpair.2)) fun cl hcl => hw cl hcl
noncomputable def decisionSpecW (Pw:StackClaim6→VerifierProgram Bool) (π:ByteArray) (acc:List NV) :
    Bool :=
  V.replay (progW Pw base6.Ti ((bl π).take (V.hdrLen (toVB P17B)))) (acc.map (NV.val π)).reverse
def decisionW (fw:(List FE2→FE2)→FE2→VF Bool) (π:ByteArray) (acc:List NV):Bool :=
  match simpleProgramW fw (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b,[]) => b
  | _ => false
theorem decisionW_eq {Pw:StackClaim6→VerifierProgram Bool} {fw:(List FE2→FE2)→FE2→VF Bool}
    (hw:OpenTwin Pw fw) (hg:guard6=true) (hc:regChkB base6.Ti=true) :
    decisionW fw=decisionSpecW Pw:=by
  funext π acc
  unfold decisionW decisionSpecW
  rw [replay_eq,← List.map_reverse,← hdrBytesB_eq]
  have ht:=programTwinW hw hg hc (hdrBytesB π) π acc.reverse
  revert ht
  generalize simpleProgramW fw (hdrView P17B (hdrBytesB π)) π acc.reverse=u
  generalize replayP (progW Pw base6.Ti (hdrBytesB π)) (acc.reverse.map (NV.val π))=w
  intro ht
  cases ht with
  | none => rfl
  | some ht =>
    obtain ⟨hb,hr⟩:=ht
    rename_i b a
    obtain ⟨b1,b2⟩:=b
    obtain ⟨a1,a2⟩:=a
    simp only [id] at hb hr
    subst hb hr
    cases b2 <;> rfl
end Lvm6.KBB.Four.Fast
namespace Lvm6.Whir.PQ.VS
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def VSPQWith (F:ByteArray→List NV→Bool):Lvm.T.SProg:=fun vk c π =>
  if V.flagB=true then
    if isSizeBC π.size=true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload:=π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) F vk c front payload).bind fun res => .ret res.isSome
    else .ret false
  else .ret false
theorem VSPQWith_leader:VSPQWith KBB.Four.Fast.decision=Lvm6.CombinedWire.VSBcompact:=rfl
theorem VSPQWith_off (F:ByteArray→List NV→Bool) (h : ¬ V.guard6=true):VSPQWith F=W.VSoff:=by
  funext vk c π
  have hfl:V.flagB=false:=by
    unfold V.flagB
    cases hg:V.guard6
    · rfl
    · exact (h hg).elim
  unfold VSPQWith W.VSoff
  simp [hfl]
theorem queries_VSPQWith (F:ByteArray→List NV→Bool) (H:ByteArray→Digest) (vk c:Digest)
    (π:Proof):((VSPQWith F vk c π).queries H).length≤qVlvm:=by
  unfold VSPQWith
  split
  · split
    · cases hexp:expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries,List.length_nil,Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries,List.length_cons]
            have h1:=queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B),ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))),[],[],[],0⟩,
               ⟨π.extract shortFrontBytes π.size,0⟩,#[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2:=qSchedC_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1
              ≤ qVlvm
            have h1':((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0:=h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]
open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
theorem schemeBU_eqW (P:List UInt8→VerifierProgram Bool) (Φ:Phases) (vk:Digest) (c:Digest)
    (π:Proof) (hb:(Lvm.u64At π 8 == 1)=true) :
    Lvm.Bip.VBip (schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)) (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk P) (fun _ => .mchg) c π:=by
  unfold Lvm.Bip.VBip
  have hhdr:(schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk P).hdr π:=rfl
  rw [hhdr]
  rcases e:(schemePM Cert.magicB (toVB P17B) vk P).hdr π with _ | ⟨x,body⟩
  · rfl
  · dsimp only
    have hx:x=π.data.toList.take 824:=Lvm6.Cert.hdr6_some e
    have hb':Lvm.u64At ⟨x.toArray⟩ 8=Lvm.u64At π 8:=by rw [hx,Lvm6.Subfield32.Snd.u64At_take]
    have hok:Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩:=by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb',hb,Bool.true_and]
    have hpre:(schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk P).preOk c x:=by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length≤queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length≤queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr (S:=(schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T:=(schemePM Cert.magicB (toVB P17B) vk P).atS x)
        (funext fun n => Nat.max_eq_right (V.rwOf_pos (sched6B P17B) n)) rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl
theorem VSPQWith_replays {Pw:StackClaim6→VerifierProgram Bool}
    {fw:(List FE2→FE2)→FE2→VF Bool} (hw:KBB.Four.Fast.OpenTwin Pw fw)
    (Φ:Phases) (L:Log) (vk c:Digest) (π:Proof)
    (hacc:(VSPQWith (KBB.Four.Fast.decisionW fw) vk c π).runLog L=some true) :
    SizeBC π.size ∧
      ∃ front raw:Proof,
        expandFront π=some front ∧
        isS raw=true∧Cert.isB raw=true∧raw.size=XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk (KBB.Four.progW Pw V.base6.Ti) (Lvm6.Subfield32.Snd.ok₂ vk))
          (fun _ => .mchg) c raw).runLog L=some true:=by
  unfold VSPQWith at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp:expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res,hver,hret⟩:=Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog,Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h:=verifyCompactWith_replays L
            (KBB.Four.Fast.decisionW fw) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨(isSizeBC_iff _).mp hszπ,front,dec.1,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
          have hf':(guard6 && regChkB base6.Ti)=true:=hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq:=KBB.Four.Fast.decisionW_eq hw hf'.1 hf'.2
          have hspec:(Lvm.Bip.VS6MBip Cert.magicB (toVB P17B)
              (KBB.Four.Fast.decisionSpecW Pw) vk c dec.1).runLog L=some true:=by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Cert.magicB (toVB P17B) vk
            (fun x acc => V.replay (KBB.Four.progW Pw V.base6.Ti x) acc.reverse)
            (KBB.Four.Fast.decisionSpecW Pw) (fun _ _ => rfl)] at hspec
          rw [schemeBU_eqW _ Φ vk c dec.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Cert.magicB (toVB P17B) vk (KBB.Four.progW Pw V.base6.Ti) L c
            dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc
end Lvm6.Whir.PQ.VS
namespace Lvm6.Whir.PQ.VS
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (idxIR4TDyn wf_idxIR4TDyn idxIR4TDyn_eq_and_bounds)
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (DD VScU3)
def decBPQ (descB:XIR):XIR:=decBOfC frontAllBC descB
theorem decBPQ_leader:decBPQ Lvm6.Subfield32.Desc.descBcC=decBOfC frontAllBC Lvm6.CombinedCert.descBcC:=rfl
theorem decOkBC_PQ {descB:XIR} (hD:XB.DescOkGB descB):DecOkBC (decBPQ descB) where
  wf:=by unfold decBPQ; exact ⟨wf_frontAllBC,hD.wf,wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem:=by
    have hπ64:π.size < 2 ^ 64:=lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I:=(extractorInput c π L).toArray
    have hI4:I.getD 4 0=toWord π.size:=by rw [getD_toArray,tape_getD4]
    obtain ⟨hMc,hzc,-,-,hFlag⟩:=sizeCheckBC_sem I s hInv hπ64 hI4
    have hMemC:XB.mem6B + mpwX * (extractorInput c π L).length≤(semXIR I sizeCheckBC s).M.size:=by
      rw [hzc]; exact hMem
    have hbFront:BoundsOk I (extractorInput c π L).length frontAllBC s:=by
      rw [frontAllBC,boundsOk_seq]
      refine ⟨boundsOk_of_noLoopT' noLoop_sizeCheckBC _,?_⟩
      rw [boundsOk_ite]
      generalize semXIR I sizeCheckBC s=sC at hMc hMemC hFlag ⊢
      by_cases hsz:isSizeBC π.size=true
      · have hFlag':rd sC.M rIsSz≠0:=by rw [hFlag,if_pos hsz]; decide
        rw [if_neg hFlag']
        have hSz:SizeBC π.size:=(isSizeBC_iff _).mp hsz
        have hπ7:π.size + 7 < 2 ^ 64:=by
          have:=hSz.2; unfold pzBC shortFrontBytes payloadBytes at this; omega
        have hpL60:posL π.size≤2 ^ 60:=by
          have:=hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
        have hpLRoom:pLSlot < sC.M.size:=by
          have:pLSlot < XB.mem6B:=by unfold pLSlot denseBase XB.mem6B; decide
          omega
        obtain ⟨hM0,hz0,-,hPL0⟩:=dynPLIR_sem I sC hMc hpLRoom hπ7 hI4
        have hPL0v:rd (semXIR I dynPLIR sC).M pLSlot=toWord (posL π.size):=by
          simpa using hPL0 pLSlot (by decide)
        let s0:=semXIR I dynPLIR sC
        have hlog:=log_le_input c π L
        have hszB:bXB + L.length + L.length≤s0.M.size:=by
          change bXB + L.length + L.length≤(semXIR I dynPLIR sC).M.size
          rw [hz0]; simp only [XB.mem6B,bXB,mpwX] at hMemC ⊢; omega
        obtain ⟨-,hbIdx⟩:=idxIR4TDyn_eq_and_bounds (bX:=bXB) (pLAddr:=pLSlot) (pL:=posL π.size)
          (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
          c π L rfl hq ht s0 hM0 hszB hPL0v
        let s1:=semXIR I (idxIR4TDyn bXB pLSlot) s0
        have hM1:Inv s1.M:=inv_sem I (wf_idxIR4TDyn bXB pLSlot) hM0
        have hz1:s1.M.size=sC.M.size:=(size_sem ..).trans hz0
        let s2:=semXIR I recoverPrefixB s1
        have hM2:Inv s2.M:=inv_sem I wf_recoverPrefixB hM1
        have hz2:s2.M.size=sC.M.size:=(size_sem ..).trans hz1
        obtain ⟨hM3,hz3,-,hPL3⟩:=dynPLIR_sem I s2 hM2 (by rw [hz2]; exact hpLRoom) hπ7 hI4
        let s3:=semXIR I dynPLIR s2
        have hPL3v:rd s3.M pLSlot=toWord (posL π.size):=by simpa [s3] using hPL3 pLSlot (by decide)
        let s4:=semXIR I resetDenseB s3
        have hM4:Inv s4.M:=inv_sem I wf_resetDenseB hM3
        have hsz4:chEnd≤s4.M.size:=by
          have:chEnd≤XB.mem6B:=by decide
          have hz4:s4.M.size=sC.M.size:=(size_sem ..).trans (hz3.trans hz2)
          rw [hz4]; exact this.trans ((Nat.le_add_right _ _).trans hMemC)
        have hPL4:rd s4.M pLSlot=toWord (posL π.size) :=
          (resetHeapB I s3 pLSlot (by decide)).trans hPL3v
        have hmodel:=virtualOf_model c π L s4 hSz.1 hM4 (resetScratchB I s3 hM3)
        have htabLen:tabBC.length≤8192:=by rw [tabBC_length,chainOKB.2.1]; norm_num
        have hcb:=bounds_denseChainDyn c π L nChB tabBC htabLen hSz.1 hq ht s4 hmodel hsz4 hPL4
        rw [frontBodyBC]
        exact ⟨boundsOk_of_noLoopT' noLoop_dynPLIR _,hbIdx,boundsOk_of_noLoopT' noLoop_recoverPrefixB _,
          boundsOk_of_noLoopT' noLoop_dynPLIR _,boundsOk_of_noLoopT' noLoop_resetDenseB _,
          hcb,boundsOk_of_noLoopT' noLoopT_readsIRBCDyn _⟩
      · rw [if_pos (by rw [hFlag,if_neg hsz])]; trivial
    rw [decBPQ,decBOfC]
    exact ⟨hbFront,
      boundsOk_of_noLoopT' hD.noLoopT _,boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t:=by
    have hf:=cost_frontAllBC_le t
    have hd:=hD.cost t
    have hout:=cost_nodeOutIRBC t
    have e:cost (decBPQ descB) t =
        cost frontAllBC t + (cost descB t + cost nodeOutIRBC t + 1) + 1:=rfl
    rw [e]
    have h48:(2:Nat) ^ 48 - 2 ^ 36=281406257233920:=by norm_num
    rw [h48]
    generalize cost frontAllBC t=cf at hf ⊢
    generalize cost descB t=cd at hd ⊢
    generalize cost nodeOutIRBC t=co at hout ⊢
    omega
  outs t:=by
    have h1:=outs_nodeOutIRBC t
    have h0:outs frontAllBC t=0:=outs_frontAllBC t
    simp only [decBPQ,decBOfC,outs,h0,hD.outs,outCap]
    omega
theorem sizeIR_decBPQ {descB:XIR} (hs:sizeIR descB≤512000):sizeIR (decBPQ descB)≤722002:=by
  have h1:=sizeIR_frontAllBC
  have h3:=Lvm6.CombinedCert.sizeIR_nodeOutIRBC_tight
  rw [decBPQ,decBOfC,sizeIR_seq,sizeIR_seq]
  generalize sizeIR frontAllBC=a at h1 ⊢
  generalize sizeIR descB=b at hs ⊢
  generalize sizeIR nodeOutIRBC=c at h3 ⊢
  omega
theorem sizePQ {descB:XIR} (hs:sizeIR descB≤512000) :
    (extXU2C DD (decBPQ descB)).body.size≤progCap:=by
  refine sizeU2C_gen ?_
  have h1:=Lvm6.CombinedCert.sizeIR_dec6F_DD_tight
  have h5:=sizeIR_decBPQ hs
  generalize sizeIR (dec6F DD)=a at h1 ⊢
  generalize sizeIR (decBPQ descB)=decb at h5 ⊢
  omega
theorem computesPQ {descB:XIR} (hD:XB.DescOkGB descB) (A:Digest→Digest→Signed→Bool) :
    Computes (extXU2C DD (decBPQ descB)) (EXU2C A DD (decBPQ descB)) XB.fuel6B:=by
  intro c π L h1 h2 h3
  obtain ⟨o,ho,hl⟩:=haltsU2C X.descOk6_FDep (decOkBC_PQ hD) c π L h1 h2 h3
  have hwf:=wf_extIRU2C (wf_dec6F X.descOk6_FDep) (decOkBC_PQ hD).wf
  refine ⟨o,ho,hl,?_⟩
  have hd:=den_of_run (by simp only [regs,XB.mem6B]; norm_num) hwf ho
  by_cases hS:isS π=true
  · rw [EXU2C,if_pos hS,if_pos ⟨h1,h2,h3⟩,Eden,← hd]
  · rw [EXU2C,if_neg hS,← edenU2C_W _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS),Eden,← hd]
def submissionPQ (VS:SProg) (decB:XIR):Submission :=
  { XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB) with
    V:=VTw.VwithS (VScU3 VS) }
theorem submissionPQ_eq (VS:SProg) (decB:XIR) :
    submissionPQ VS decB=XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB):=by
  simp only [submissionPQ,VTw.VwithS_eq,VTw.VwithT_eq]; rfl
end Lvm6.Whir.PQ.VS
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Rep
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.X
theorem twin_VSPQ {Pw:StackClaim6→LeanVM.Protocol.Compile.VerifierProgram Bool}
    {fw:(List FE2→FE2)→FE2→Lvm6.V.VF Bool}
    (hw:Lvm6.KBB.Four.Fast.OpenTwin Pw fw) :
    TwinPQ (Lvm6.Whir.PQ.VS.VSPQWith (Lvm6.KBB.Four.Fast.decisionW fw)) (Lvm6.KBB.Four.progW Pw V.base6.Ti) :=
  fun Φ L vk c π hacc ↦ Lvm6.Whir.PQ.VS.VSPQWith_replays hw Φ L vk c π hacc
theorem repB_PQ (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 LeanVM.Parameters.E2)
    {fw:(List FE2→FE2)→FE2→Lvm6.V.VF Bool}
    (hw:Lvm6.KBB.Four.Fast.OpenTwin
      (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))) fw)
    {bld:XIR} (hB:BuildOK b bld)
    (hinner:Lvm6.Whir.PQ.InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:Lvm6.Whir.PQ.InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    Lvm6.Whir.PQ.Int.Top.ReplayB (Lvm6.Whir.PQ.VS.VSPQWith (Lvm6.KBB.Four.Fast.decisionW fw))
      (Lvm6.Whir.PQ.VS.decBPQ (descPQB bld))
      (Lvm6.Whir.PQ.Int.Top.GPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))
      (Lvm6.Whir.PQ.Int.Top.P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) :=
  repB_PQ_of b (twin_VSPQ hw) hB hinner hinnerU
end Lvm6.Whir.PQ.Rep
end
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
theorem ladPQP_claim {n ℓ:ℕ} {lad:Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE n ℓ}
    {w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)} {s s':E2} {fp:VF Bool} (h:s=s')
    (H:TwinF id (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s') fp) :
    TwinF id (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s) fp:=h ▸ H
theorem tw_midLWS_PQ (TF TO TQ b wd':ℕ) (pl:Lvm6.Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c A':ℕ) (z:Bool)
    (hκ:0 + ℓ' + κ'=ko + 1) (hko:ko + 1 < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hh':h'≤64)
    (hc:0 < c) (hch:c * h≤128) (ht:t≤(kq + 1) * c) (hko20:ko + 1 < 20) (hℓ8:ℓ≤8)
    (rest:Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h') ℓ')
    (frest:(List FE2→FE2)→FE2→VF Bool)
    (hrest : ∀ w φ σ,WR κ' ℓ' w φ →
      TwinF id (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w (FE2.toE2 σ))
        (frest φ σ))
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (φ:List FE2→FE2) (σ:FE2) (hw:WR (ko + 1) ℓ w φ) :
    TwinF id (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.mid (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ'
        hh hh' hc hch ht) rest) w (FE2.toE2 σ))
      (fMidWS TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ):=by
  rw [Lvm6.Whir.PQ.ladPQP]
  unfold fMidWS
  have hps : ∀ qv:List FE2,(List.ofFn fun k => (Lvm6.Whir.qPos
      (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh'
        hc hch ht).L (qv.map FE2.toE2) k:ℕ)) =
      posListF h c t qv:=fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_roundsT TF ℓ) fun rs => tw_bind (tw_tail2 _ h' wd' i TO TQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF,getD_ofFn (t:=t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal64_eq z π r k s)
  · refine ladPQP_claim ?_ (hrest _ _ _ ⟨Lvm6.Subfield32.Deployed.hglue_E2 hκ w hw.1 _ _,fun x => ?_⟩)
    · show Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        (FE2.toE2 o.y') ((o.qv.map FE2.toE2).getD (kq + 1) 0) (FE2.toE2 o.cSum)=_
      rw [foldsC_eq,← toE2_getD]
      exact gluedCSum_eq_F _ _ _ _ o.cSum
    · exact wGlueE2_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x
def psum1 (lam:FE2) (f:ℕ→FE2):ℕ→FE2 × FE2
  | 0 => (0,lam)
  | n + 1 => let r:=psum1 lam f n; (r.1 + r.2 * f n,r.2 * lam)
theorem toE2_psum1 (lam:FE2) (f:ℕ→FE2) : ∀ n,
    FE2.toE2 (psum1 lam f n).1 = ∑ k∈Finset.range n,FE2.toE2 lam ^ (k + 1) * FE2.toE2 (f k) ∧
    FE2.toE2 (psum1 lam f n).2=FE2.toE2 lam ^ (n + 1)
  | 0 => ⟨by simp [psum1],by simp [psum1]⟩
  | n + 1 => by
    obtain ⟨h1,h2⟩:=toE2_psum1 lam f n
    refine ⟨?_,?_⟩
    · show FE2.toE2 ((psum1 lam f n).1 + (psum1 lam f n).2 * f n)=_
      rw [toE2_add',toE2_mul',h1,h2,Finset.sum_range_succ]
    · show FE2.toE2 ((psum1 lam f n).2 * lam)=_
      rw [toE2_mul',h2]
      ring
def cSumF0 (lam:FE2) (t:ℕ) (cs:List FE2):FE2:=(psum1 lam (fun k => cs.getD k 0) t).1
theorem cSumF0_eq (t:ℕ) (lam:FE2) (cs:List FE2) :
    (∑ k:Fin t,FE2.toE2 lam ^ ((k:ℕ) + 1) * FE2.toE2 (cs.getD k 0))=FE2.toE2 (cSumF0 lam t cs):=by
  rw [Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 1) * FE2.toE2 (cs.getD k 0)) t,cSumF0,
    (toE2_psum1 lam (fun k => cs.getD k 0) t).1]
structure TailOutPQF where
  hi:List FE2
  sv:List FE2
  v:List FE2
  qv:List FE2
  cSum:FE2
noncomputable def TailOutPQF.dec {n n' m':ℕ} (L:Lvm6.Whir.TailIface E2 n n' m') (ks:ℕ) (o:TailOutPQF) :
    Lvm6.Whir.PQ.TailOutPQ E2 ks L.t n :=
  ⟨o.hi.map FE2.toE2,Lvm6.Whir.gv (o.sv.map FE2.toE2),o.v.map FE2.toE2,Lvm6.Whir.qPos L (o.qv.map FE2.toE2),
    Lvm6.Whir.qLam L (o.qv.map FE2.toE2),FE2.toE2 o.cSum⟩
def fTailPQ (nh ht wd i Ts ks na TQ kq t:ℕ) (okF:List FE2→Bool) (psF:List FE2→List ℕ)
    (valsF:ByteArray→List FE2→List FE2→RowsF→List FE2):VF TailOutPQF :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpT Ts ks) fun sv => VF.guard (okF sv) <|
  VF.bind (fE2Reads na) fun v => VF.bind fSep fun _ =>
  VF.bind (VF.bind (fGrpT TQ (kq + 1)) fun qv =>
    VF.bind (fQuery i (psF qv)) fun r => fun π tr => some ((qv,valsF π hi qv r),tr)) fun qr =>
  VF.bind fReadF fun cSum =>
  VF.guard (decide (cSum=cSumF0 (qr.1.getD (kq + 1) 0) t qr.2))
    (VF.pure ⟨hi,sv,v,qr.1,cSum⟩)
theorem tw_guardP {α β:Type} {R:ByteArray→β→α→Prop} (c:Prop) [Decidable c] (fc:Bool)
    (hc:c↔fc=true) {k:VerifierProgram α} {fk:VF β} (hk:fc=true→Twin R k fk) :
    Twin R (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk):=by
  intro π tr
  by_cases h:fc=true
  · have e:(VerifierProgram.require c >>= fun _ => k)=k:=by
      show (VerifierProgram.require c).bind _=_
      rw [VerifierProgram.require,if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk h π tr
  · have e:(VerifierProgram.require c >>= fun _ => k)=VerifierProgram.fail:=by
      show (VerifierProgram.require c).bind _=_
      rw [VerifierProgram.require,if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e,replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none
theorem tw_bindRG {α β α' β':Type} {R:ByteArray→β→α→Prop} {R':ByteArray→β'→α'→Prop}
    {p:VerifierProgram α} {fp:VF β} {f:α→VerifierProgram α'} {fg:β→VF β'} (hp:Twin R p fp)
    (hf : ∀ π b a,R π b a → ∀ tr,Option.Rel (fun (b:β' × List NV) (a:α' × List Val) =>
      R' π b.1 a.1∧a.2=b.2.map (NV.val π)) (fg b π tr) (replayP (f a) (tr.map (NV.val π)))) :
    Twin R' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp hf
theorem tw_tailPQ {n n' m':ℕ} (L:Lvm6.Whir.TailIface E2 n n' m') (ks na ht wd i Ts TQ:ℕ)
    (ok:(Fin (ks + 1)→E2)→Bool) (okF:List FE2→Bool)
    (hok : ∀ sv:List FE2,ok (Lvm6.Whir.gv (sv.map FE2.toE2))=okF sv)
    (vals:List E2→(Fin L.t→Fin n)→List (List K)→Fin L.t→E2) (psF:List FE2→List ℕ)
    (hps : ∀ qv:List FE2,(List.ofFn fun k => (Lvm6.Whir.qPos L (qv.map FE2.toE2) k:ℕ))=psF qv)
    (valsF:ByteArray→List FE2→List FE2→RowsF→List FE2)
    (hv : ∀ π hi qv (r:RowsF) (k:Fin L.t),
      vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L (qv.map FE2.toE2)) (r.dec π) k =
        FE2.toE2 ((valsF π hi qv r).getD k 0)) :
    TwinP (fun o => okF o.sv=true) (TailOutPQF.dec L ks)
      (Lvm6.Whir.PQ.tailPQ L Lvm6.Whir.chalE2T ks na ht wd i Ts TQ ok vals)
      (fTailPQ L.nh ht wd i Ts ks na TQ L.kq L.t okF psF valsF):=by
  unfold Lvm6.Whir.PQ.tailPQ fTailPQ
  refine tw_bindG (tw_readFs L.nh) fun hi => tw_bindG (tw_commit ht wd) fun _ => tw_bindG tw_sep fun _ =>
    tw_bindG (tw_grpT Ts ks) fun sv => tw_guardP (ok (Lvm6.Whir.gv (sv.map FE2.toE2))=true) (okF sv)
      (by rw [hok]) fun hsv => ?_
  refine tw_bindG (tw_readFs na) fun v => tw_bindG tw_sep fun _ => ?_
  let relQR:ByteArray→(List FE2 × List FE2)→(List E2 × List (List K))→Prop:=fun _ b a =>
    a.1=b.1.map FE2.toE2 ∧ ∀ k:Fin L.t,
      vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L a.1) a.2 k=FE2.toE2 (b.2.getD k 0)
  refine tw_bindRG (R:=relQR) ?_ fun π qr₂ qr₁ hqr => ?_
  · refine twin_bind' (R':=relQR)
      (fg:=fun qv => VF.bind (fQuery i (psF qv)) fun r π tr => some ((qv,valsF π hi qv r),tr))
      (tw_grpT TQ (L.kq + 1)) fun π' qv₂ qv₁ hqv tr => ?_
    subst hqv
    rw [hps qv₂]
    exact twin_bind' (R':=relQR) (fg:=fun r π tr => some ((qv₂,valsF π hi qv₂ r),tr))
      (twin_query i (psF qv₂)) (fun π'' r rows hr tr' => by
        subst hr; exact Option.Rel.some ⟨⟨rfl,fun k => hv π'' hi qv₂ r k⟩,rfl⟩) π' tr
  · refine (tw_bindG (R':=fun _ b a => TailOutPQF.dec L ks b=a∧okF b.sv=true)
      (p:=Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface) tw_readF ?_) π
    intro cSum
    refine tw_guardG _ _ ?_ ?_
    · have hsum:(∑ k:Fin L.t,(Lvm6.Whir.qLam L qr₁.1) ^ ((k:ℕ) + 1) *
          vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L qr₁.1) qr₁.2 k) =
          FE2.toE2 (cSumF0 (qr₂.1.getD (L.kq + 1) 0) L.t qr₂.2):=by
        have hlam:Lvm6.Whir.qLam L qr₁.1=FE2.toE2 (qr₂.1.getD (L.kq + 1) 0):=by
          unfold Lvm6.Whir.qLam; rw [hqr.1,toE2_getD]
        simp_rw [hlam,hqr.2]
        exact cSumF0_eq L.t (qr₂.1.getD (L.kq + 1) 0) qr₂.2
      rw [hsum,decide_eq_true_eq]
      exact ⟨fun h => FE2.toE2_injective h,fun h => h ▸ rfl⟩
    · intro π' tr
      refine Option.Rel.some ⟨⟨?_,hsv⟩,rfl⟩
      simp only [TailOutPQF.dec,hqr.1]
def glueF0 (ko t:ℕ) (φ:List FE2→FE2) (lam:FE2) (pk:ℕ→ℕ) (y:List FE2):FE2 :=
  φ y + (psum1 lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1
theorem wGlueE0_eq (κ' ℓ' ko t h ks:ℕ) (hko:ko + 1≤20) (w:Lvm6.Subfield32.Deployed.WtE.Wt 0)
    (φ:List FE2→FE2) (hφ : ∀ x:List FE2,w.2 (x.map FE2.toE2)=FE2.toE2 (φ x))
    (o:Lvm6.Whir.PQ.TailOutPQ E2 ks t (2 ^ h)) (lam:FE2) (hlam:o.lam=FE2.toE2 lam)
    (pk:ℕ→ℕ) (hpk : ∀ k:Fin t,(o.ps k:ℕ)=pk k) (x:List FE2) :
    (Lvm6.PQM1.wGlueE0 κ' ℓ' ko t h ks w o).2 (x.map FE2.toE2)=FE2.toE2 (glueF0 ko t φ lam pk x):=by
  show w.2 (x.map FE2.toE2) + ∑ k:Fin t,o.lam ^ ((k:ℕ) + 1) *
    Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2)=_
  have hcol : ∀ k:Fin t,Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x):=fun k => by
    rw [hpk k,toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  rw [hφ,hlam,Fin.sum_univ_eq_sum_range
    (fun k => FE2.toE2 lam ^ (k + 1) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t,
    ← (toE2_psum1 lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1]
  simp only [glueF0,toE2_add']
def smpOKF (sv:List FE2):Bool:=(List.range 80).all fun l => decide ((sv.getD (2 * l) 0).im≠0)
theorem toE2_im_ne_zero (a:FE2):(FE2.toE2 a).im≠0↔a.im≠0:=by
  show FK.toBF64 a.im≠0↔_
  rw [← FK.toBF64_zero,Ne,FK.toBF64_inj]
theorem smpOKF_eq (sv:List FE2):Lvm6.Whir.PQ.CNPD2.smpOKD (Lvm6.Whir.gv (sv.map FE2.toE2))=smpOKF sv:=by
  unfold Lvm6.Whir.PQ.CNPD2.smpOKD smpOKF
  have e : ∀ l:Fin 80,(Lvm6.Whir.gv (k:=159 + 1) (sv.map FE2.toE2) (Lvm6.Whir.PQ.CNPD2.ixi l)).im≠0 ↔
      (sv.getD (2 * (l:ℕ)) 0).im≠0:=fun l => by
    show ((sv.map FE2.toE2).getD (2 * (l:ℕ)) 0).im≠0↔_
    rw [← toE2_getD,toE2_im_ne_zero]
  rw [Bool.eq_iff_iff,decide_eq_true_iff,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  constructor
  · intro h l hl; exact (e ⟨l,hl⟩).mp (h ⟨l,hl⟩)
  · intro h l; exact (e l).mpr (h l l.isLt)
def fLast2 (ffin:(List FE2→FE2)→FE2→List FE2→List FE2→VF Bool) (φ:List FE2→FE2) (σ:FE2) :
    VF Bool :=
  VF.bind (fRoundsT 5701365485713713 4) fun rs =>
  VF.bind (fTailPQ 4 22 32 1 (2 ^ 64) 159 80 1567002504826 4 21 smpOKF (posListF 22 5 21)
    (valsMidF false 12 4 22 5 21 rs)) fun o =>
  ffin (glueF0 11 21 (fun y => φ (alphasF 4 rs ++ y)) (o.qv.getD 5 0) (posNF 22 5 o.qv))
    (foldsCF 4 rs σ + o.cSum) o.sv o.v
theorem tw_last2 (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (ffin:(List FE2→FE2)→FE2→List FE2→List FE2→VF Bool)
    (hfin : ∀ w φ σ sv v,WR 8 4 w φ→smpOKF sv=true →
      TwinF id (Lvm6.Whir.PQ.finPQP Lvm6.Whir.chalE2T (Lvm6.Whir.PQ.CNPD2.V2 b) w (FE2.toE2 σ)
        (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2)) (ffin φ σ sv v))
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ:List FE2→FE2) (σ:FE2) (hw:WR 12 4 w φ) :
    TwinF id (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.last2 Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) w (FE2.toE2 σ)) (fLast2 ffin φ σ):=by
  rw [Lvm6.Whir.PQ.ladPQP]
  unfold fLast2
  have hps : ∀ qv:List FE2,(List.ofFn fun k => (Lvm6.Whir.qPos Lvm6.PQM1.M1.L (qv.map FE2.toE2) k:ℕ)) =
      posListF 22 5 21 qv:=fun qv => congrArg List.ofFn (funext fun k => posE2_val 22 5 (4 + 1) 21
        (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_roundsT 5701365485713713 4) fun rs => twP_bind (tw_tailPQ Lvm6.PQM1.M1.L 159 80 22 32 1
    (2 ^ 64) 1567002504826 _ smpOKF smpOKF_eq _ (posListF 22 5 21) hps (valsMidF false 12 4 22 5 21 rs)
    fun π hi qv r k => ?_) fun o ho => ?_
  · rw [valsMidF,getD_ofFn (t:=21) _ k k.isLt]
    exact valsE_eq false 22 4 12 (by norm_num) (by norm_num) (by norm_num) rs hi _ (r.dec π) k
      (posNF 22 5 qv k) (posE2_val 22 5 (4 + 1) 21 (by norm_num) (by norm_num) qv k) _
      (fun s => laneVal64_eq false π r k s)
  · have hσ:Lvm6.Whir.PQ.gluedCSum0 (Lvm6.Whir.foldsC 4 (rs.map RndF.dec) (FE2.toE2 σ))
        (TailOutPQF.dec Lvm6.PQM1.M1.L 159 o).cSum=FE2.toE2 (foldsCF 4 rs σ + o.cSum):=by
      show Lvm6.Whir.foldsC 4 (rs.map RndF.dec) (FE2.toE2 σ) + FE2.toE2 o.cSum=_
      rw [foldsC_eq,toE2_add']
    rw [hσ]
    refine hfin _ _ _ o.sv o.v ⟨Lvm6.PQM1.hglue_E0 (ko:=11) (by norm_num) w hw.1 _ _,fun x => ?_⟩ ho
    exact wGlueE0_eq 8 4 11 21 22 159 (by norm_num) _ (fun y => φ (alphasF 4 rs ++ y))
      (fun x => wFolds_val 4 rs w φ (MA_le 4 12 w.2 hw.1.2) hw.2 x) _ (o.qv.getD 5 0)
      (by show Lvm6.Whir.qLam Lvm6.PQM1.M1.L (o.qv.map FE2.toE2)=_; unfold Lvm6.Whir.qLam
          exact (toE2_getD _ _).symm)
      (posNF 22 5 o.qv) (fun k => posE2_val 22 5 (4 + 1) 21 (by norm_num) (by norm_num) o.qv k) x
end Lvm6.Subfield32.Fast
end
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset
def bitsN (n b:ℕ):List E2:=(List.range n).map fun i => if b.testBit i then 1 else 0
theorem bitsN_succ (n b:ℕ) :
    bitsN (n + 1) b=(if b.testBit 0 then 1 else 0) :: bitsN n (b / 2):=by
  unfold bitsN
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply,Nat.testBit_succ]
theorem eqAt_cons (x:E2) (r:List E2) (b:ℕ) :
    Lvm6.Whir.PQ.CNPD.eqAt (x :: r) b =
      (if b.testBit 0 then x else 1 + x) * Lvm6.Whir.PQ.CNPD.eqAt r (b / 2):=by
  unfold Lvm6.Whir.PQ.CNPD.eqAt
  rw [List.length_cons,prod_range_succ',mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [List.getD_cons_succ,Nat.testBit_succ]
theorem sum_range_two_mul (g:ℕ→E2) : ∀ m:ℕ,
    ∑ b∈range (2 * m),g b = ∑ b∈range m,(g (2 * b) + g (2 * b + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1)=2 * m + 1 + 1 by ring,sum_range_succ,sum_range_succ,sum_range_two_mul g m,
      sum_range_succ,add_assoc]
theorem mle_MA : ∀ (n:ℕ) (f:List E2→E2),Lvm6.Whir.MA n f → ∀ r:List E2,r.length=n →
    ∑ b∈range (2 ^ n),Lvm6.Whir.PQ.CNPD.eqAt r b * f (bitsN n b)=f r
  | 0,f,_,r,hr => by
    rw [List.length_eq_zero_iff] at hr
    subst hr
    simp [Lvm6.Whir.PQ.CNPD.eqAt,bitsN]
  | n + 1,f,hf,r,hr => by
    obtain ⟨x,r',rfl⟩ : ∃ x r',r=x :: r':=by
      cases r with
      | nil => simp at hr
      | cons x r' => exact ⟨x,r',rfl⟩
    have hr':r'.length=n:=by simpa using hr
    rw [pow_succ,mul_comm,sum_range_two_mul]
    have e0 : ∀ b,Lvm6.Whir.PQ.CNPD.eqAt (x :: r') (2 * b) * f (bitsN (n + 1) (2 * b)) =
        (1 + x) * (Lvm6.Whir.PQ.CNPD.eqAt r' b * f (0 :: bitsN n b)):=fun b => by
      rw [eqAt_cons,bitsN_succ]
      have h0:(2 * b).testBit 0=false:=by simp [Nat.testBit_zero]
      have h1:2 * b / 2=b:=by omega
      rw [h0,h1]
      simp only [Bool.false_eq_true,↓reduceIte]
      ring
    have e1 : ∀ b,Lvm6.Whir.PQ.CNPD.eqAt (x :: r') (2 * b + 1) * f (bitsN (n + 1) (2 * b + 1)) =
        x * (Lvm6.Whir.PQ.CNPD.eqAt r' b * f (1 :: bitsN n b)):=fun b => by
      rw [eqAt_cons,bitsN_succ]
      have h0:(2 * b + 1).testBit 0=true:=by simp [Nat.testBit_zero]
      have h1:(2 * b + 1) / 2=b:=by omega
      rw [h0,h1]
      simp only [↓reduceIte]
      ring
    simp only [e0,e1]
    rw [sum_add_distrib,← mul_sum,← mul_sum,mle_MA n _ (hf.2 0) r' hr',mle_MA n _ (hf.2 1) r' hr',
      hf.1 x r',CharTwo.sub_eq_add]
theorem wTil_eq (Φ:List E2→E2) (hΦ:Lvm6.Whir.MA 12 Φ) (r:List E2) (hr:r.length=12) :
    Lvm6.Whir.PQ.CNPD.wTil Φ r=Φ r :=
  mle_MA 12 Φ hΦ r hr
def eqAtF (r:List FE2) (b:ℕ):FE2 :=
  ∏ i∈range r.length,if b.testBit i then r.getD i 0 else 1 + r.getD i 0
theorem toE2_eqAtF (r:List FE2) (b:ℕ) :
    FE2.toE2 (eqAtF r b)=Lvm6.Whir.PQ.CNPD.eqAt (r.map FE2.toE2) b:=by
  unfold eqAtF Lvm6.Whir.PQ.CNPD.eqAt
  rw [← coe_tE,map_prod,List.length_map]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp only [map_add,map_one,coe_tE,toE2_getD]
def gamF (j:ℕ):FK:=(nwF (kOfNat (2 ^ (4 + j)))).getD 4 0
theorem toBF64_gamF (j:ℕ):FK.toBF64 (gamF j)=Lvm6.Whir.PQ.CNPD.gam' j:=by
  rw [gamF,nwF_spec _ 4 (by norm_num),toBF64_kOfNat]
  rfl
def spanPtF (k v:ℕ):FE2 := ∑ j∈range k,if v.testBit j then FE2.ofK (gamF j) else 0
theorem toE2_spanPtF (k v:ℕ) :
    FE2.toE2 (spanPtF k v)=algebraMap K E2 (Lvm6.Whir.PQ.CNPD.spanPt k v):=by
  unfold spanPtF Lvm6.Whir.PQ.CNPD.spanPt
  rw [← coe_tE,map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [coe_tE,toE2_ofK',toBF64_gamF]
  · simp
def PkF (k:ℕ) (y:FE2):FE2 :=
  (∏ v∈range (2 ^ k),(y + spanPtF k v)) * (∏ v∈range (2 ^ k),(FE2.ofK (gamF k) + spanPtF k v):FE2)⁻¹
theorem toE2_PkF (k:ℕ) (y:FE2):FE2.toE2 (PkF k y)=Lvm6.Whir.PQ.CNPD.Pk k (FE2.toE2 y):=by
  unfold PkF Lvm6.Whir.PQ.CNPD.Pk
  have e1:FE2.toE2 (∏ v∈range (2 ^ k),(y + spanPtF k v)) =
      ∏ v∈range (2 ^ k),(FE2.toE2 y + algebraMap K E2 (Lvm6.Whir.PQ.CNPD.spanPt k v)):=by
    rw [← coe_tE,map_prod]
    refine prod_congr rfl fun v _ => ?_
    rw [map_add,coe_tE,toE2_spanPtF]
  have e2:FE2.toE2 (∏ v∈range (2 ^ k),(FE2.ofK (gamF k) + spanPtF k v)) =
      algebraMap K E2 (∏ v∈range (2 ^ k),(Lvm6.Whir.PQ.CNPD.gam' k + Lvm6.Whir.PQ.CNPD.spanPt k v)):=by
    rw [← coe_tE,map_prod,map_prod]
    refine prod_congr rfl fun v _ => ?_
    rw [map_add,map_add,coe_tE,toE2_spanPtF,toE2_ofK',toBF64_gamF]
  rw [toE2_mul',FE2.toE2_inv,div_eq_mul_inv,e1,e2]
def XpF (c:ℕ) (y:FE2):FE2 := ∏ k∈range 4,if c.testBit k then PkF k y else 1
theorem toE2_XpF (c:ℕ) (y:FE2):FE2.toE2 (XpF c y)=Lvm6.Whir.PQ.CNPD.Xp c (FE2.toE2 y):=by
  unfold XpF Lvm6.Whir.PQ.CNPD.Xp
  rw [← coe_tE,map_prod]
  refine prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [coe_tE,toE2_PkF]
  · simp
def hAtF (h:List FE2) (ζ:FE2):FE2 := ∑ c∈range 16,h.getD c 0 * XpF c ζ
theorem toE2_hAtF (h:List FE2) (ζ:FE2) :
    FE2.toE2 (hAtF h ζ)=Lvm6.Whir.PQ.CNPD.hAt (h.map FE2.toE2) (FE2.toE2 ζ):=by
  unfold hAtF Lvm6.Whir.PQ.CNPD.hAt
  rw [← coe_tE,map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_mul]
  simp only [coe_tE,toE2_getD,toE2_XpF]
def r58F (rs:List FE2):FE2:=rs.getD 4 0 * rs.getD 5 0 * rs.getD 6 0 * rs.getD 7 0
theorem toE2_r58F (rs:List FE2):FE2.toE2 (r58F rs)=Lvm6.Whir.PQ.CNPD.r58 (rs.map FE2.toE2):=by
  unfold r58F Lvm6.Whir.PQ.CNPD.r58
  simp only [toE2_mul',toE2_getD]
def v15F (rs h V:List FE2) (ζ:FE2):FE2 :=
  (hAtF h ζ + ∑ u∈range 15,eqAtF ((rs.drop 4).take 4) u * V.getD u 0) * (r58F rs)⁻¹
theorem toE2_v15F (rs h V:List FE2) (ζ:FE2) :
    FE2.toE2 (v15F rs h V ζ) =
      Lvm6.Whir.PQ.CNPD.v15 (rs.map FE2.toE2) (h.map FE2.toE2) (V.map FE2.toE2) (FE2.toE2 ζ):=by
  unfold v15F Lvm6.Whir.PQ.CNPD.v15
  rw [toE2_mul',FE2.toE2_inv,div_eq_mul_inv,toE2_r58F,toE2_add',toE2_hAtF,← coe_tE,map_sum]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul]
  simp only [coe_tE,toE2_eqAtF,toE2_getD,List.map_take,List.map_drop]
theorem toE2_ne_zero (a:FE2):FE2.toE2 a≠0↔a≠0:=by
  rw [Ne,Ne,← coe_tE,map_eq_zero_iff tE FE2.toE2_injective]
noncomputable def dSt (st:FE2 × List FE2):E2 × List E2:=(FE2.toE2 st.1,st.2.map FE2.toE2)
def fRoundD (st:FE2 × List FE2):VF (FE2 × List FE2) :=
  VF.bind (fE2Reads 2) fun m => VF.bind (fGrpT (2 ^ 62) 0) fun rv =>
    VF.pure (m.getD 0 0 + rv.getD 0 0 * (st.1 + m.getD 1 0) + rv.getD 0 0 * rv.getD 0 0 * m.getD 1 0,
      st.2 ++ [rv.getD 0 0])
theorem tw_roundD (st:FE2 × List FE2) :
    TwinP (fun st' => st'.2.length=st.2.length + 1) dSt (Lvm6.Whir.PQ.CNPD.roundD (dSt st)) (fRoundD st):=by
  unfold Lvm6.Whir.PQ.CNPD.roundD fRoundD
  refine tw_bindG (tw_readFs 2) fun m => tw_bindG (tw_grpT (2 ^ 62) 0) fun rv => twP_pure ?_ (by simp)
  simp only [dSt,Lvm6.Whir.gv,toE2_add',toE2_mul',toE2_getD,List.map_append,List.map_cons,List.map_nil,
    pow_two]
  rfl
def fRoundsD:ℕ→FE2 × List FE2→VF (FE2 × List FE2)
  | 0,st => VF.pure st
  | k + 1,st => VF.bind (fRoundD st) (fRoundsD k)
theorem tw_roundsD : ∀ (k:ℕ) (st:FE2 × List FE2),
    TwinP (fun st' => st'.2.length=st.2.length + k) dSt (Lvm6.Whir.PQ.CNPD.roundsD k (dSt st))
      (fRoundsD k st)
  | 0,st => twP_pure rfl (by simp)
  | k + 1,st => by
    show TwinP _ _ (Lvm6.Whir.PQ.CNPD.roundD (dSt st) >>= Lvm6.Whir.PQ.CNPD.roundsD k)
      (VF.bind (fRoundD st) (fRoundsD k))
    refine twP_bind (tw_roundD st) fun st' h => twin_monoF (tw_roundsD k st') fun _ b a hb => ⟨hb.1,?_⟩
    have h2:=hb.2
    simp only at h2 ⊢
    omega
structure OutDF where
  rs:List FE2
  h:List FE2
  ζ:FE2
  V:List FE2
noncomputable def OutDF.dec (o:OutDF):Lvm6.Whir.PQ.CNPD.OutD :=
  ⟨o.rs.map FE2.toE2,o.h.map FE2.toE2,FE2.toE2 o.ζ,o.V.map FE2.toE2⟩
def fInnerD (φ:List FE2→FE2) (σ:FE2):VF OutDF :=
  VF.bind (fRoundsD 12 (σ,[])) fun st =>
  VF.bind (fE2Reads 16) fun h =>
  VF.guard (decide (st.1=φ st.2 * ∑ c∈range 16,eqAtF (st.2.drop 8) c * h.getD c 0)) <|
  VF.bind (fGrpT (2 ^ 59) 0) fun zv =>
  VF.guard (decide ((zv.getD 0 0).im≠0)) <|
  VF.bind (fE2Reads 15) fun V =>
  VF.guard (decide (r58F st.2≠0)) <|
  VF.pure ⟨st.2,h,zv.getD 0 0,V ++ [v15F st.2 h V (zv.getD 0 0)]⟩
theorem tw_innerD (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ:List FE2→FE2) (σ:FE2)
    (s:Fin (159 + 1)→E2) (v:List E2) (hw:WR 8 4 w φ) :
    TwinP (fun o => o.ζ.im≠0) OutDF.dec (Lvm6.Whir.PQ.CNPD.innerD w (FE2.toE2 σ) s v) (fInnerD φ σ):=by
  unfold Lvm6.Whir.PQ.CNPD.innerD fInnerD
  refine twP_bind (tw_roundsD 12 (σ,[])) fun st hst => ?_
  simp only [List.length_nil,Nat.zero_add] at hst
  refine tw_bindG (tw_readFs 16) fun h => tw_guardG _ _ ?_ ?_
  · have hw':Lvm6.Whir.PQ.CNPD.wTil w.2 (dSt st).2=FE2.toE2 (φ st.2):=by
      rw [wTil_eq w.2 hw.1.2 _ (by simp [dSt,hst])]
      exact hw.2 st.2
    have hsum:(∑ c∈range 16,Lvm6.Whir.PQ.CNPD.eqAt ((dSt st).2.drop 8) c * (h.map FE2.toE2).getD c 0) =
        FE2.toE2 (∑ c∈range 16,eqAtF (st.2.drop 8) c * h.getD c 0):=by
      rw [← coe_tE,map_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [map_mul]
      simp only [coe_tE,toE2_eqAtF,toE2_getD,List.map_drop,dSt]
    rw [hw',hsum,← toE2_mul',decide_eq_true_iff]
    exact ⟨fun h => FE2.toE2_injective h,fun h => h ▸ rfl⟩
  · refine tw_bindG (tw_grpT (2 ^ 59) 0) fun zv => tw_guardP _ _ ?_ fun hz => ?_
    · show (((zv.map FE2.toE2).getD 0 0).im≠0)↔_
      rw [← toE2_getD,toE2_im_ne_zero,decide_eq_true_iff]
    · refine tw_bindG (tw_readFs 15) fun V => tw_guardG _ _ ?_ (twP_pure ?_ ?_)
      · show Lvm6.Whir.PQ.CNPD.r58 (st.2.map FE2.toE2)≠0↔_
        rw [← toE2_r58F,toE2_ne_zero,decide_eq_true_iff]
      · simp only [OutDF.dec,List.map_append,List.map_cons,List.map_nil,toE2_v15F,Lvm6.Whir.gv,
          toE2_getD,dSt]
        rfl
      · show (zv.getD 0 0).im≠0
        simpa using hz
def PvOK (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2):Prop :=
  ∀ π sv v (bo:OutDF) γv qv (r:RowsF) (k:Fin 9),smpOKF sv=true→bo.ζ.im≠0 →
    FE2.toE2 (pvF π sv v bo γv r k (posNF 22 5 qv k)) =
      Lvm6.Whir.PQ.CNPD2.pvD b (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec
        (Lvm6.Whir.gv (γv.map FE2.toE2)) ((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)))
        (r.dec π) k
def RespOK (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (respF:List FE2→ℕ→FE2):Prop :=
  ∀ rv qv (k:Fin 9),FE2.toE2 (respF rv (posNF 22 5 qv k)) =
    ((Lvm6.Whir.PQ.CNPD2.V2 b).N.Resp (rv.map FE2.toE2)).eval
      ((Lvm6.Whir.PQ.CNPD2.V2 b).N.dom ((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k))
def fTermPQ (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2)
    (respF:List FE2→ℕ→FE2) (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2Reads 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    if (List.finRange 9).all (fun k => pvF π sv v bo γv r k (posNF 22 5 qv k) == respF rv (posNF 22 5 qv k))
    then some (true,tr) else none
set_option maxRecDepth 100000 in
theorem tw_termPQ (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2)
    (respF:List FE2→ℕ→FE2) (hpv:PvOK b pvF) (hresp:RespOK b respF) (sv v:List FE2) (bo:OutDF)
    (hsv:smpOKF sv=true) (hbo:bo.ζ.im≠0) :
    TwinF id (Lvm6.Whir.PQ.termPQ Lvm6.Whir.chalE2T (Lvm6.Whir.PQ.CNPD2.V2 b) (Lvm6.Whir.gv (sv.map FE2.toE2))
      (v.map FE2.toE2) bo.dec) (fTermPQ pvF respF sv v bo):=by
  unfold Lvm6.Whir.PQ.termPQ fTermPQ
  have hps : ∀ qv:List FE2,(List.ofFn fun k =>
      ((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k:ℕ))=posListF 22 5 9 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 22 5 (1 + 1) 9 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_grpT (2 ^ 60) 95) fun γv => tw_bind (tw_readFs 128) fun rv => tw_bind tw_sep fun _ =>
    tw_bind (tw_grpT (2 ^ 49) 1) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 22 5 9 qv)) fun π r rows hr tr => ?_
  subst hr
  have hk : ∀ k:Fin 9,(pvF π sv v bo γv r k (posNF 22 5 qv k) == respF rv (posNF 22 5 qv k))=true ↔
      Lvm6.Whir.PQ.CNPD2.pvD b (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec
        (Lvm6.Whir.gv (γv.map FE2.toE2)) ((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)))
        (r.dec π) k =
      ((Lvm6.Whir.PQ.CNPD2.V2 b).N.Resp (rv.map FE2.toE2)).eval
        ((Lvm6.Whir.PQ.CNPD2.V2 b).N.dom ((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k)) :=
    fun k => by
      rw [← hpv π sv v bo γv qv r k hsv hbo,← hresp rv qv k,beq_iff_eq]
      exact ⟨fun h => h ▸ rfl,fun h => FE2.toE2_injective h⟩
  by_cases hall:(List.finRange 9).all
      (fun k => pvF π sv v bo γv r k (posNF 22 5 qv k) == respF rv (posNF 22 5 qv k))=true
  · rw [if_pos hall]
    split_ifs with hc
    · exact Option.Rel.some ⟨rfl,rfl⟩
    · exact (hc fun k => (hk k).mp (List.all_eq_true.mp hall k (List.mem_finRange k))).elim
  · rw [if_neg hall]
    split_ifs with hc
    · exact (hall (List.all_eq_true.mpr fun k _ => (hk k).mpr (hc k))).elim
    · rw [replayP_fail]
      exact Option.Rel.none
def fFinPQ (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2)
    (respF:List FE2→ℕ→FE2) (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQ pvF respF sv v bo
theorem tw_finPQ (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2)
    (respF:List FE2→ℕ→FE2) (hpv:PvOK b pvF) (hresp:RespOK b respF)
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2)
    (hw:WR 8 4 w φ) (hsv:smpOKF sv=true) :
    TwinF id (Lvm6.Whir.PQ.finPQP Lvm6.Whir.chalE2T (Lvm6.Whir.PQ.CNPD2.V2 b) w (FE2.toE2 σ)
      (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2)) (fFinPQ pvF respF φ σ sv v):=by
  unfold Lvm6.Whir.PQ.finPQP fFinPQ
  exact twP_bind (tw_innerD w φ σ (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) hw) fun bo hbo =>
    tw_termPQ b pvF respF hpv hresp sv v bo hsv hbo
def fwPQ (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2)
    (respF:List FE2→ℕ→FE2) (f:List FE2→FE2) (v:FE2):VF Bool :=
  fMidWS 5706722233742883 (2 ^ 64) 1835111359556 32 0 15 6 23 22 5 30 5 true (fLast2 (fFinPQ pvF respF))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v
theorem openTwin_PQ (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF:ByteArray→List FE2→List FE2→OutDF→List FE2→RowsF→ℕ→ℕ→FE2)
    (respF:List FE2→ℕ→FE2) (hpv:PvOK b pvF) (hresp:RespOK b respF) :
    Lvm6.KBB.Four.Fast.OpenTwin (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD Lvm6.PQM1.M1
      (Lvm6.Whir.PQ.CNPD2.V2 b))) (fwPQ pvF respF):=by
  intro c hcl
  have hma:=Lvm6.Subfield32.Deployed.MA_w₀B c.dec hcl
  have hval : ∀ x:List FE2,(Lvm6.Subfield32.Deployed.w₀B c.dec).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => c.f ((padFB y).drop 6 ++ (padFB y).take 6)) x):=fun x => by
    change c.dec.1 ((Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).take 6)=_
    rw [padDB_map,← List.map_drop,← List.map_take,← List.map_append]
    simp only [FClaim.dec,List.map_map,Function.comp_def,FE2.ofE2_toE2,List.map_id']
  unfold Lvm6.Whir.PQ.whirPQ
  exact tw_midLWS_PQ 5706722233742883 (2 ^ 64) 1835111359556 3193 32 _ 0 15 6 23 12 4 22 5 30 5 (133114 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    (tw_last2 b _ fun w φ σ sv v hw hsv => tw_finPQ b pvF respF hpv hresp w φ σ sv v hw hsv)
    (Lvm6.Subfield32.Deployed.w₀B c.dec) _ c.v ⟨⟨rfl,hma⟩,hval⟩
end Lvm6.Subfield32.Fast
end
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset Polynomial Lvm6.PQFields
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec)
theorem coe_B32 (x:B32):(x:E2)=algebraMap B32 E2 x:=rfl
theorem coe_ptB (v:ℕ) (hv:v < 2 ^ 32) :
    ((Lvm6.Whir.PQ.CNPD.ptB v:B32):E2)=algebraMap K E2 (Lvm6.Subfield32.point v):=by
  show algebraMap K E2 (Lvm6.Subfield32.point (v % 2 ^ 32))=_
  rw [Nat.mod_eq_of_lt hv]
theorem coe_vanB_eval (i:ℕ) (hi:i≤32) (y:B32) (a:K) (hy:(y:E2)=algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD.vanB i).eval y:B32):E2)=algebraMap K E2 (vanishingAt i a):=by
  unfold Lvm6.Whir.PQ.CNPD.vanB vanishingAt
  rw [eval_prod,map_prod]
  change algebraMap B32 E2 (∏ v∈range (2 ^ i),_)=_
  rw [map_prod]
  refine prod_congr rfl fun v hv => ?_
  have hv':v < 2 ^ 32:=lt_of_lt_of_le (mem_range.1 hv) (Nat.pow_le_pow_right (by norm_num) hi)
  rw [eval_add,eval_X,eval_C,map_add,map_add]
  change (y:E2) + ((Lvm6.Whir.PQ.CNPD.ptB v:B32):E2)=_
  rw [hy,coe_ptB v hv']
theorem coe_WhB_eval (i:ℕ) (hi:i < 32) (y:B32) (a:K) (hy:(y:E2)=algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD.WhB i).eval y:B32):E2)=algebraMap K E2 (normVanishingAt i a):=by
  have hb:((Lvm6.Whir.PQ.CNPD.ptB (2 ^ i):B32):E2)=algebraMap K E2 (basisVec i):=by
    rw [coe_ptB _ (Nat.pow_lt_pow_right (by norm_num) hi)]
    rfl
  have hc:((Lvm6.Whir.PQ.CNPD.cB i:B32):E2)=algebraMap K E2 (vanishingAt i (basisVec i)) :=
    coe_vanB_eval i hi.le _ _ hb
  unfold Lvm6.Whir.PQ.CNPD.WhB normVanishingAt
  rw [eval_mul,eval_C]
  change algebraMap B32 E2 (_ * _)=_
  rw [map_mul,map_inv₀,map_mul,map_inv₀]
  change ((Lvm6.Whir.PQ.CNPD.cB i:B32):E2)⁻¹ * (((Lvm6.Whir.PQ.CNPD.vanB i).eval y:B32):E2)=_
  rw [hc,coe_vanB_eval i hi.le y a hy,mul_comm]
set_option maxRecDepth 20000 in
theorem coe_novel8_eval (c:ℕ) (y:B32) (a:K) (hy:(y:E2)=algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD2.novel8 c).eval y:B32):E2) =
      ∏ i∈range 8,if c.testBit i then algebraMap K E2 (normVanishingAt i a) else 1:=by
  unfold Lvm6.Whir.PQ.CNPD2.novel8
  rw [eval_prod,coe_B32,map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi':i < 32:=by have:=mem_range.1 hi; omega
  split_ifs
  · exact coe_WhB_eval i hi' y a hy
  · simp
def codeF (rv:List FE2) (c:ℕ):ℕ :=
  if c % 2=0 then (FK.toBF64 (rv.getD (c / 2) 0).re).toBitVec.toNat % 2 ^ 32
  else (FK.toBF64 (rv.getD (c / 2) 0).re).toBitVec.toNat / 2 ^ 32 % 2 ^ 32
def respF (rv:List FE2) (x:ℕ):FE2 :=
  let nw:=nwF (kOfNat x)
  ∑ c∈range 255,FE2.ofK (kOfNat (codeF rv c)) *
    ∏ i∈range 8,if c.testBit i then FE2.ofK (nw.getD i 0) else 1
theorem codeF_eq (rv:List FE2) (c:ℕ):codeF rv c=Lvm6.Whir.PQ.CNPD2.codeAt (rv.map FE2.toE2) c:=by
  unfold codeF Lvm6.Whir.PQ.CNPD2.codeAt
  rw [← toE2_getD]
  rfl
theorem codeAt_mod (rv:List E2) (c:ℕ) :
    Lvm6.Whir.PQ.CNPD2.codeAt rv c % 2 ^ 32=Lvm6.Whir.PQ.CNPD2.codeAt rv c:=by
  unfold Lvm6.Whir.PQ.CNPD2.codeAt
  split_ifs <;> exact Nat.mod_mod _ _
set_option maxRecDepth 20000 in
theorem toE2_respF (rv:List FE2) (p:Fin (2 ^ 22)) :
    FE2.toE2 (respF rv p) =
      (Lvm6.Whir.PQ.CNPD2.RespD (rv.map FE2.toE2)).eval (Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p):=by
  have hp:(domB 22 (by norm_num) p:E2)=algebraMap K E2 (Lvm6.Subfield32.point p):=domB_coe _ _ _
  rw [Lvm6.Whir.PQ.CNPD2.RespD,domE_eq_domB 22 (by norm_num),eval_map,eval₂_at_apply]
  unfold Lvm6.Whir.PQ.CNPD2.respB respF
  rw [eval_finsetSum,← coe_tE,map_sum,map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [eval_mul,eval_C,map_mul,map_mul,map_prod]
  rw [← coe_B32,← coe_B32]
  rw [coe_novel8_eval c _ _ hp,← codeAt_mod,coe_ptB _ (Nat.mod_lt _ (by norm_num)),codeAt_mod,coe_tE,toE2_ofK',
    toBF64_kOfNat,codeF_eq]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  have hi':i < 20:=by have:=mem_range.1 hi; omega
  split_ifs
  · rw [toE2_ofK',nwF_spec _ i hi',toBF64_kOfNat]
  · exact toE2_one'
theorem respOK (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2):RespOK b respF:=fun rv qv k => by
  have e:=toE2_respF rv ((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k)
  rw [show (((Lvm6.Whir.PQ.CNPD2.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k:Fin (2 ^ 22)):ℕ) =
    posNF 22 5 qv k from posE2_val 22 5 (1 + 1) 9 (by norm_num) (by norm_num) qv k] at e
  exact e
end Lvm6.Subfield32.Fast
end
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset Polynomial Lvm6.PQFields
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec bitsToNat bitsEquiv bitsEquiv_val)
noncomputable abbrev ptE (n:ℕ):E2:=algebraMap K E2 (Lvm6.Subfield32.point n)
def ptF (n:ℕ):FE2:=FE2.ofK (kOfNat n)
theorem toE2_ptF (n:ℕ):FE2.toE2 (ptF n)=ptE n:=by
  rw [ptF,toE2_ofK',toBF64_kOfNat]
theorem coe_ptB' (n:ℕ) (hn:n < 2 ^ 32):((Lvm6.Whir.PQ.CNPD.ptB n:B32):E2)=ptE n:=coe_ptB n hn
theorem ptE_inj {m n:ℕ} (hm:m < 2 ^ 64) (hn:n < 2 ^ 64) (h:ptE m=ptE n):m=n :=
  Lvm6.Subfield32.point_injOn hm hn ((algebraMap K E2).injective h)
noncomputable def novE (a:K) (u:ℕ):E2 :=
  ∏ i∈range 4,if u.testBit i then algebraMap K E2 (normVanishingAt i a) else 1
theorem coe_novelB_eval (u:ℕ) (y:B32) (a:K) (hy:(y:E2)=algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD.novelB u).eval y:B32):E2)=novE a u:=by
  unfold Lvm6.Whir.PQ.CNPD.novelB novE
  rw [eval_prod,coe_B32,map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi':i < 32:=by have:=mem_range.1 hi; omega
  split_ifs
  · exact coe_WhB_eval i hi' y a hy
  · simp
theorem eval_novSum (c:Fin 16→E2) (n:ℕ) (hn:n < 2 ^ 32) :
    (∑ u:Fin 16,C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2)).eval (ptE n) =
      ∑ u:Fin 16,c u * novE (Lvm6.Subfield32.point n) u:=by
  rw [← coe_ptB' n hn,coe_B32,eval_finsetSum]
  refine sum_congr rfl fun u _ => ?_
  rw [eval_mul,eval_C,eval_map,eval₂_at_apply,← coe_B32,coe_novelB_eval u _ _ (coe_ptB n hn)]
def novF (nw:List FK) (u:ℕ):FE2 :=
  ∏ i∈range 4,if u.testBit i then FE2.ofK (nw.getD i 0) else 1
theorem toE2_novF (n u:ℕ):FE2.toE2 (novF (nwF (kOfNat n)) u)=novE (Lvm6.Subfield32.point n) u:=by
  unfold novF novE
  rw [← coe_tE,map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi':i < 20:=by have:=mem_range.1 hi; omega
  split_ifs
  · rw [coe_tE,toE2_ofK',nwF_spec _ i hi',toBF64_kOfNat]
  · exact toE2_one'
def polyF (c:ℕ→FE2) (n:ℕ):FE2 :=
  let nw:=nwF (kOfNat n)
  ∑ u∈range 16,c u * novF nw u
theorem toE2_polyF (c:ℕ→FE2) (n:ℕ) :
    FE2.toE2 (polyF c n) = ∑ u:Fin 16,FE2.toE2 (c u) * novE (Lvm6.Subfield32.point n) u:=by
  unfold polyF
  rw [← coe_tE,map_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ => ?_
  simp only [map_mul,coe_tE,toE2_novF]
theorem lag_eval (f:E2[X]) (hf:f.degree < 16) (ν:ℕ→E2) (hν:Set.InjOn ν (range 16:Finset ℕ))
    (x:E2) :
    f.eval x = ∑ i∈range 16,f.eval (ν i) * (∏ j∈(range 16).erase i,(x - ν j)) *
      (∏ j∈(range 16).erase i,(ν i - ν j))⁻¹:=by
  conv_lhs => rw [Lagrange.eq_interpolate (f:=f) hν (by rw [card_range]; exact_mod_cast hf)]
  rw [Lagrange.interpolate_apply,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,Lagrange.basis,eval_prod,mul_assoc]
  congr 1
  rw [← prod_inv_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,mul_comm]
def lagF (r ν:ℕ→FE2) (x:FE2):FE2 :=
  ∑ i∈range 16,r i * (∏ j∈(range 16).erase i,(x - ν j)) * (∏ j∈(range 16).erase i,(ν i - ν j))⁻¹
theorem toE2_lagF (r ν:ℕ→FE2) (x:FE2) :
    FE2.toE2 (lagF r ν x) = ∑ i∈range 16,FE2.toE2 (r i) *
      (∏ j∈(range 16).erase i,(FE2.toE2 x - FE2.toE2 (ν j))) *
      (∏ j∈(range 16).erase i,(FE2.toE2 (ν i) - FE2.toE2 (ν j)))⁻¹:=by
  unfold lagF
  rw [← coe_tE,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,coe_tE,FE2.toE2_inv,← coe_tE,map_prod,map_prod]
  simp only [map_sub,coe_tE]
def W4F (n:ℕ):FE2 := ∏ v∈range 16,(ptF n + ptF v)
theorem toE2_W4F (n:ℕ):FE2.toE2 (W4F n) = ∏ v∈range 16,(ptE n + ptE v):=by
  unfold W4F
  rw [← coe_tE,map_prod]
  refine prod_congr rfl fun v _ => ?_
  simp only [map_add,coe_tE,toE2_ptF]
theorem eval_W4 (n:ℕ) (hn:n < 2 ^ 32) :
    (Lvm6.Whir.PQ.CNPD.W4B.map (algebraMap B32 E2)).eval (ptE n) = ∏ v∈range 16,(ptE n + ptE v):=by
  rw [← coe_ptB' n hn,coe_B32,eval_map,eval₂_at_apply,← coe_B32,Lvm6.Whir.PQ.CNPD.W4B,
    coe_vanB_eval 4 (by norm_num) _ _ (coe_ptB n hn),vanishingAt,map_prod]
  simp only [map_add,show (2:ℕ) ^ 4=16 by norm_num]
  rw [← coe_B32,coe_ptB' n hn]
theorem cE_eq:Lvm6.Whir.PQ.CNPD.cE=FE2.toE2 (W4F 16):=by
  rw [toE2_W4F,Lvm6.Whir.PQ.CNPD.cE,Lvm6.Whir.PQ.CNPD.cB,
    coe_vanB_eval 4 (by norm_num) _ (Lvm6.Subfield32.point (2 ^ 4)) (coe_ptB _ (by norm_num)),vanishingAt,
    map_prod]
  simp only [map_add,show (2:ℕ) ^ 4=16 by norm_num]
theorem injA:Set.InjOn (fun i => ptE i) (range 16:Finset ℕ):=fun i hi j hj h =>
  ptE_inj (by have:=mem_range.1 hi; omega) (by have:=mem_range.1 hj; omega) h
theorem injQ:Set.InjOn (fun i => ptE (16 + i)) (range 16:Finset ℕ):=fun i hi j hj h => by
  have:=ptE_inj (m:=16 + i) (n:=16 + j) (by have:=mem_range.1 hi; omega)
    (by have:=mem_range.1 hj; omega) h
  omega
theorem W4_root (i:ℕ) (hi:i < 16) : ∏ v∈range 16,(ptE i + ptE v)=0 :=
  prod_eq_zero (mem_range.2 hi) (CharTwo.add_self_eq_zero _)
theorem W4_ne (l:ℕ) (hl:l < 16) : ∏ v∈range 16,(ptE (16 + l) + ptE v)≠0:=by
  rw [prod_ne_zero_iff]
  intro v hv h
  have hv':=mem_range.1 hv
  rw [CharTwo.add_eq_zero] at h
  have:=ptE_inj (m:=16 + l) (n:=v) (by omega) (by omega) h
  omega
def WF (g0 V:ℕ→FE2) (z:FE2) (x:ℕ):FE2 :=
  let Pn:=fun n => polyF g0 n * polyF V n
  let A:=fun y => lagF Pn (fun i => ptF i) y
  let Qb:=fun l => (Pn (16 + l) - A (ptF (16 + l))) * (W4F (16 + l))⁻¹
  A (ptF x) + z * lagF Qb (fun i => ptF (16 + i)) (ptF x)
theorem degree_novSum (c:Fin 16→E2) :
    (∑ u:Fin 16,C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2)).degree < 16:=by
  have h:=Lvm6.Whir.PQ.BLD.degree_gam0 (fun i => if h:80≤(i:ℕ) then c ⟨i - 80,by omega⟩ else 0)
  unfold Lvm6.Whir.PQ.CNPD2.gam0 at h
  convert h using 3 with u
  simp
theorem natDegree_le_15 {f:E2[X]} (hf:f.degree < 16):f.natDegree≤15:=by
  by_cases h0:f=0
  · simp [h0]
  · have:=(natDegree_lt_iff_degree_lt (n:=16) h0).2 hf; omega
theorem eval_mod (c d:Fin 16→E2) (g0F VF:ℕ→FE2) (hc : ∀ u:Fin 16,FE2.toE2 (g0F u)=c u)
    (hd : ∀ u:Fin 16,FE2.toE2 (VF u)=d u) (zF:FE2) (x:ℕ) :
    (((∑ u:Fin 16,C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2)) *
        (∑ u:Fin 16,C (d u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2))) %ₘ
        Lvm6.Whir.PQ.CNPD2.Nz (FE2.toE2 zF)).eval (ptE x)=FE2.toE2 (WF g0F VF zF x):=by
  set G := ∑ u:Fin 16,C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2) with hG
  set D := ∑ u:Fin 16,C (d u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2) with hD
  set z:=FE2.toE2 zF
  set N4:=Lvm6.Whir.PQ.CNPD.W4B.map (algebraMap B32 E2)
  have hN4:N4.Monic:=Lvm6.Whir.PQ.CNPD2.W4B_monic.map _
  have hN4d:N4.natDegree=16:=Lvm6.Whir.PQ.CNPD2.natDegree_W4map
  set P:=G * D
  set A:=P %ₘ N4
  set Q:=P /ₘ N4
  have hP:A + N4 * Q=P:=modByMonic_add_div P N4
  have hA:A.degree < 16:=by
    have:=degree_modByMonic_lt P hN4
    rwa [degree_eq_natDegree hN4.ne_zero,hN4d] at this
  have hGd:G.natDegree≤15:=natDegree_le_15 (degree_novSum c)
  have hDd:D.natDegree≤15:=natDegree_le_15 (degree_novSum d)
  have hPd:P.natDegree≤30:=(natDegree_mul_le).trans (by omega)
  have hQ:Q.degree < 16:=by
    have hq:=natDegree_divByMonic P hN4
    refine degree_le_natDegree.trans_lt ?_
    rw [hq,hN4d]; exact_mod_cast (by omega:P.natDegree - 16 < 16)
  have hNz:(Lvm6.Whir.PQ.CNPD2.Nz z).degree=16:=by
    rw [degree_eq_natDegree (Lvm6.Whir.PQ.CNPD2.Nz_monic z).ne_zero,Lvm6.Whir.PQ.CNPD2.natDegree_Nz]; rfl
  have hW:P %ₘ Lvm6.Whir.PQ.CNPD2.Nz z=A + C z * Q:=by
    refine (div_modByMonic_unique Q _ (Lvm6.Whir.PQ.CNPD2.Nz_monic z) ⟨?_,?_⟩).2
    · rw [← hP,Lvm6.Whir.PQ.CNPD2.Nz]; ring
    · rw [hNz]
      have hCQ:(C z * Q).degree < 16:=by
        by_cases hz:z=0
        · rw [hz,C_0,zero_mul,degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_C_mul hz]; exact hQ
      exact (degree_add_le _ _).trans_lt (max_lt hA hCQ)
  have hPev : ∀ n,n < 2 ^ 32→P.eval (ptE n) =
      FE2.toE2 (polyF g0F n) * FE2.toE2 (polyF VF n):=fun n hn => by
    rw [eval_mul,hG,hD,eval_novSum c n hn,eval_novSum d n hn,toE2_polyF,toE2_polyF]
    simp only [hc,hd]
  have hAev : ∀ y,A.eval y = ∑ i∈range 16,FE2.toE2 (polyF g0F i) * FE2.toE2 (polyF VF i) *
      (∏ j∈(range 16).erase i,(y - ptE j)) * (∏ j∈(range 16).erase i,(ptE i - ptE j))⁻¹:=fun y => by
    rw [lag_eval A hA (fun i => ptE i) injA y]
    refine sum_congr rfl fun i hi => ?_
    have hi':=mem_range.1 hi
    have h1:=congrArg (eval (ptE i)) hP
    rw [eval_add,eval_mul,eval_W4 i (by omega),W4_root i hi',zero_mul,add_zero,
      hPev i (by omega)] at h1
    rw [h1]
  have hQb : ∀ l,l < 16→Q.eval (ptE (16 + l)) =
      (FE2.toE2 (polyF g0F (16 + l)) * FE2.toE2 (polyF VF (16 + l)) - A.eval (ptE (16 + l))) *
        (∏ v∈range 16,(ptE (16 + l) + ptE v))⁻¹:=fun l hl => by
    have h1:=congrArg (eval (ptE (16 + l))) hP
    rw [eval_add,eval_mul,eval_W4 _ (by omega),hPev _ (by omega)] at h1
    rw [← h1,add_sub_cancel_left,mul_comm,← mul_assoc,inv_mul_cancel₀ (W4_ne l hl),one_mul]
  rw [hW,eval_add,eval_mul,eval_C,lag_eval Q hQ (fun i => ptE (16 + i)) injQ (ptE x),hAev]
  simp only [WF,toE2_add',toE2_mul',toE2_lagF,toE2_sub',FE2.toE2_inv,toE2_ptF,toE2_W4F]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl (sum_congr rfl fun l hl => ?_))
  rw [hQb l (mem_range.1 hl),hAev]
theorem toE2_sum {ι:Type} (s:Finset ι) (f:ι→FE2) :
    FE2.toE2 (∑ i∈s,f i) = ∑ i∈s,FE2.toE2 (f i):=by
  rw [← coe_tE,map_sum]
def powF (a:FE2):ℕ→FE2
  | 0 => 1
  | n + 1 => powF a n * a
theorem toE2_powF (a:FE2) : ∀ n,FE2.toE2 (powF a n)=FE2.toE2 a ^ n
  | 0 => toE2_one'
  | n + 1 => by rw [powF,toE2_mul',toE2_powF a n,pow_succ]
theorem laneN_bits (u:Fin 4→Bool):Lvm6.Whir.PQ.CNPD.laneN u=bitsToNat u:=by
  unfold Lvm6.Whir.PQ.CNPD.laneN bitsToNat
  refine sum_congr rfl fun i _ => ?_
  cases u i <;> simp
theorem sum_cube (f:ℕ→E2) :
    ∑ u:Fin (0 + 4)→Bool,f (Lvm6.Whir.PQ.CNPD.laneN u) = ∑ j∈range 16,f j:=by
  rw [show (∑ u:Fin (0 + 4)→Bool,f (Lvm6.Whir.PQ.CNPD.laneN u)) =
      ∑ u:Fin 4→Bool,f (bitsToNat u) from sum_congr rfl fun u _ => by rw [laneN_bits]]
  rw [Fintype.sum_equiv (bitsEquiv 4) _ (fun j:Fin (2 ^ 4) => f j) (fun u => by rw [bitsEquiv_val]),
    Fin.sum_univ_eq_sum_range (fun j => f j) (2 ^ 4)]
  rfl
def tauF (e:FE2):FE2:=ptF (Lvm6.Subfield32.decode (FK.toBF64 e.re).toBitVec.toNat % 2 ^ 32)
theorem toE2_tauF (e:FE2) :
    FE2.toE2 (tauF e)=((Lvm6.Whir.PQ.BLD.bFmt.coord 0 (FE2.toE2 e):B32):E2):=by
  rw [Lvm6.Whir.PQ.BLD.tau_fmt,tauF,toE2_ptF]
  rfl
def GEF (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ):FE2 :=
  let G:=fun j => laneF64 false π r r.os[k]? j
  let xF:=ptF x
  let T1 := ∑ t∈range 80,γv.getD t 0 *
    ((∑ j∈range 16,powF (sv.getD (2 * t + 1) 0) j * G j) + v.getD t 0) * (xF + sv.getD (2 * t) 0)⁻¹
  let g0:=fun u => γv.getD (80 + u) 0
  let Lr := ∑ j∈range 16,eqAtF (bo.rs.take 4) j * G j
  let W:=WF g0 (fun u => bo.V.getD u 0) (W4F 16 * bo.ζ) x
  let Nh:=FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹
def pvF (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ):FE2 :=
  tauF (GEF π sv v bo γv r k x)
set_option maxRecDepth 20000 in
theorem toE2_GEF (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k:Fin 9) (x:ℕ)
    (hx:x < 2 ^ 32) (hsv:smpOKF sv=true) :
    FE2.toE2 (GEF π sv v bo γv r k x) =
      Lvm6.Whir.PQ.BLD.GE (fun u => Lvm6.Subfield32.Deployed.laneVal false
          (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u))
        (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec (Lvm6.Whir.gv (γv.map FE2.toE2)) (ptE x):=by
  have hG : ∀ u:Fin (0 + 4)→Bool,Lvm6.Subfield32.Deployed.laneVal false
      (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u) =
      FE2.toE2 (laneF64 false π r r.os[(k:ℕ)]? (Lvm6.Whir.PQ.CNPD.laneN u)):=fun u => by
    rw [laneN_bits]; exact laneVal64_eq false π r k _
  have him : ∀ t:Fin 80,
      ((Lvm6.Whir.gv (k:=159 + 1) (sv.map FE2.toE2)) (Lvm6.Whir.PQ.CNPD2.ixi t)).im≠0:=fun t => by
    have h:=List.all_eq_true.mp hsv t (List.mem_range.2 t.isLt)
    show (((sv.map FE2.toE2).getD (2 * t) 0)).im≠0
    rw [← toE2_getD,toE2_im_ne_zero]
    simpa using h
  have hS : ∀ α:E2,Lvm6.Whir.PQ.BLD.SE (fun u => Lvm6.Subfield32.Deployed.laneVal false
      (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u)) α =
      ∑ j∈range 16,α ^ j * FE2.toE2 (laneF64 false π r r.os[(k:ℕ)]? j):=fun α => by
    unfold Lvm6.Whir.PQ.BLD.SE
    simp only [hG]
    exact sum_cube (fun j => α ^ j * FE2.toE2 (laneF64 false π r r.os[(k:ℕ)]? j))
  have hL:Lvm6.Whir.PQ.BLD.LrE bo.dec (fun u => Lvm6.Subfield32.Deployed.laneVal false
      (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u)) =
      ∑ j∈range 16,Lvm6.Whir.PQ.CNPD.eqAt ((bo.rs.map FE2.toE2).take 4) j *
        FE2.toE2 (laneF64 false π r r.os[(k:ℕ)]? j):=by
    unfold Lvm6.Whir.PQ.BLD.LrE
    simp only [hG]
    exact sum_cube (fun j => Lvm6.Whir.PQ.CNPD.eqAt ((bo.rs.map FE2.toE2).take 4) j *
      FE2.toE2 (laneF64 false π r r.os[(k:ℕ)]? j))
  unfold Lvm6.Whir.PQ.BLD.GE
  dsimp only [GEF]
  rw [toE2_add',toE2_mul',toE2_add',toE2_mul',FE2.toE2_inv,div_eq_mul_inv]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (congrArg (·⁻¹) ?_))
  · rw [toE2_sum,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun t _ => ?_
    rw [div_eq_mul_inv,Lvm6.Whir.PQ.BLD.xiC,if_pos (him t),hS,Lvm6.Whir.PQ.BLD.alC]
    simp only [toE2_mul',toE2_add',toE2_sum,FE2.toE2_inv,toE2_powF,toE2_ptF]
    simp only [Lvm6.Whir.gv,Lvm6.Whir.PQ.CNPD2.ixa,Lvm6.Whir.PQ.CNPD2.ixi,toE2_getD]
  · rw [toE2_polyF,Lvm6.Whir.PQ.CNPD2.gam0,eval_novSum _ x hx]
    refine sum_congr rfl fun u _ => ?_
    rw [toE2_getD]
    rfl
  · rw [hL,toE2_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [toE2_mul',toE2_eqAtF,List.map_take]
  · have hz:Lvm6.Whir.PQ.CNPD.zeta' bo.dec=FE2.toE2 (W4F 16 * bo.ζ):=by
      rw [Lvm6.Whir.PQ.CNPD.zeta',cE_eq,toE2_mul']
      rfl
    rw [Lvm6.Whir.PQ.BLD.WpolE,Lvm6.Whir.PQ.BLD.VpolE,Lvm6.Whir.PQ.CNPD2.gam0,hz]
    exact (eval_mod _ _ _ _ (fun u => by rw [toE2_getD]; rfl) (fun u => by rw [toE2_getD]; rfl) _ x).symm
  · rw [Lvm6.Whir.PQ.BLD.NhatE,toE2_add',toE2_ofK',nwF_spec _ 4 (by norm_num),toBF64_kOfNat,
      ← coe_ptB' x hx,coe_B32,eval_map,eval₂_at_apply,← coe_B32,
      coe_WhB_eval 4 (by norm_num) _ _ (coe_ptB x hx)]
    rfl
theorem pvOK:PvOK Lvm6.Whir.PQ.BLD.bFmt pvF:=by
  intro π sv v bo γv qv r k hsv hbo
  have hpos:(((Lvm6.Whir.PQ.CNPD2.V2 Lvm6.Whir.PQ.BLD.bFmt).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k :
      Fin (2 ^ 22)):ℕ)=posNF 22 5 qv k:=posE2_val 22 5 (1 + 1) 9 (by norm_num) (by norm_num) qv k
  have hlt:posNF 22 5 qv k < 2 ^ 32:=by
    rw [← hpos]; exact lt_of_lt_of_le (Fin.isLt _) (by norm_num)
  unfold Lvm6.Whir.PQ.CNPD2.pvD
  rw [pvF,toE2_tauF,toE2_GEF π sv v bo γv r k _ hlt hsv,
    Lvm6.Whir.PQ.BLD.qwD_closed Lvm6.Whir.PQ.BLD.bFmt _ _ _ bo.dec _ _
      (show (FE2.toE2 bo.ζ).im≠0 from (toE2_im_ne_zero bo.ζ).2 hbo),hpos]
def fwFmt:(List FE2→FE2)→FE2→VF Bool:=fwPQ pvF respF
theorem openTwin_fmt :
    Lvm6.KBB.Four.Fast.OpenTwin (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD Lvm6.PQM1.M1
      (Lvm6.Whir.PQ.CNPD2.V2 Lvm6.Whir.PQ.BLD.bFmt))) fwFmt :=
  openTwin_PQ _ pvF respF pvOK (respOK _)
end Lvm6.Subfield32.Fast
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.VS
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert (VScU3 DD)
open Lvm6.Whir.PQ.Int.Top (certifiedHPQ2H ReplayB GPQ P₂PQ)
set_option maxRecDepth 4000 in
theorem certifiedHPQ2V (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (hinner:Lvm6.Whir.PQ.InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:Lvm6.Whir.PQ.InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (fw:(List FE2→FE2)→FE2→Lvm6.V.VF Bool) (descB:XIR)
    (hD:XB.DescOkGB descB) (hs:sizeIR descB≤512000)
    (hRepB:ReplayB (VSPQWith (KBB.Four.Fast.decisionW fw)) (decBPQ descB)
      (GPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) (P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))) :
    CertificateR XB.declared6B (submissionPQ (VSPQWith (KBB.Four.Fast.decisionW fw)) (decBPQ descB)) :=
  certifiedHPQ2H b hinner hinnerU _ _ _ (submissionPQ_eq _ _) (computesPQ hD _) (sizePQ hs)
    (queries_VSPQWith _) (VSPQWith_off _) hRepB
end Lvm6.Whir.PQ.VS
end
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
namespace Lvm6.Whir.PQ.VS
open Finset
noncomputable def cubeE (n j:ℕ):List LeanVM.Parameters.E2:=List.ofFn fun i:Fin n => if j.testBit i.1 then 1 else 0
theorem eqPt_append (a1 a2 b1 b2:List LeanVM.Parameters.E2) (h:a1.length=b1.length) :
    Lvm6.eqPt (a1 ++ a2) (b1 ++ b2)=Lvm6.eqPt a1 b1 * Lvm6.eqPt a2 b2:=by
  unfold Lvm6.eqPt
  rw [List.zipWith_append h,List.prod_append]
theorem cubeE_lo (n j:ℕ) (hj:j < 2 ^ n):cubeE (n + 1) j=cubeE n j ++ [0]:=by
  unfold cubeE
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.coe_castSucc,Fin.val_last,Nat.testBit_eq_false_of_lt hj,Bool.false_eq_true,↓reduceIte]
theorem cubeE_hi (n j:ℕ) (hj:j < 2 ^ n):cubeE (n + 1) (2 ^ n + j)=cubeE n j ++ [1]:=by
  unfold cubeE
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.coe_castSucc,Fin.val_last,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt hj,
    Bool.not_false,↓reduceIte]
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => by simp only [Nat.testBit_two_pow_add_gt i.2])
theorem cubeE_length (n j:ℕ):(cubeE n j).length=n:=by simp [cubeE]
theorem eq_reproduce : ∀ (n:ℕ) (b m:List LeanVM.Parameters.E2),b.length=n→m.length=n →
    ∑ j∈range (2 ^ n),Lvm6.eqPt b (cubeE n j) * Lvm6.eqPt (cubeE n j) m=Lvm6.eqPt b m
  | 0,b,m,hb,hm => by
    rw [List.length_eq_zero_iff.mp hb,List.length_eq_zero_iff.mp hm]
    simp [cubeE,Lvm6.eqPt]
  | n + 1,b,m,hb,hm => by
    obtain hb0 | ⟨b',x,rfl⟩:=List.eq_nil_or_concat b
    · subst hb0; simp at hb
    obtain hm0 | ⟨m',y,rfl⟩:=List.eq_nil_or_concat m
    · subst hm0; simp at hm
    try simp only [List.concat_eq_append] at *
    simp only [List.length_append,List.length_singleton,List.length_concat,Nat.add_right_cancel_iff] at hb hm
    rw [pow_succ,mul_two,Finset.sum_range_add]
    have hlo : ∀ j∈range (2 ^ n),Lvm6.eqPt (b' ++ [x]) (cubeE (n + 1) j) * Lvm6.eqPt (cubeE (n + 1) j) (m' ++ [y]) =
        (Lvm6.eqPt b' (cubeE n j) * Lvm6.eqPt (cubeE n j) m') * ((1 + x) * (1 + y)):=fun j hj => by
      rw [cubeE_lo n j (mem_range.mp hj),eqPt_append _ _ _ _ (by rw [hb,cubeE_length]),
        eqPt_append _ _ _ _ (by rw [hm,cubeE_length])]
      simp only [Lvm6.eqPt,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil]
      ring
    have hhi : ∀ j∈range (2 ^ n),Lvm6.eqPt (b' ++ [x]) (cubeE (n + 1) (2 ^ n + j)) *
        Lvm6.eqPt (cubeE (n + 1) (2 ^ n + j)) (m' ++ [y]) =
        (Lvm6.eqPt b' (cubeE n j) * Lvm6.eqPt (cubeE n j) m') * (x * y):=fun j hj => by
      rw [cubeE_hi n j (mem_range.mp hj),eqPt_append _ _ _ _ (by rw [hb,cubeE_length]),
        eqPt_append _ _ _ _ (by rw [hm,cubeE_length])]
      simp only [Lvm6.eqPt,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil]
      have h2:(1:LeanVM.Parameters.E2) + 1=0:=CharTwo.add_self_eq_zero 1
      rw [h2]
      ring
    rw [Finset.sum_congr rfl hlo,Finset.sum_congr rfl hhi,← Finset.sum_mul,← Finset.sum_mul,
      eq_reproduce n b' m' hb hm,eqPt_append _ _ _ _ (by rw [hb,hm])]
    simp only [Lvm6.eqPt,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil]
    ring
theorem eqPt_split3 (b lo c hi:List LeanVM.Parameters.E2) (hlo:lo.length=8) (hc:c.length=8) (hb:b.length=22) :
    Lvm6.eqPt b (lo ++ c ++ hi) =
      Lvm6.eqPt (b.take 8) lo * Lvm6.eqPt ((b.drop 8).take 8) c * Lvm6.eqPt ((b.drop 8).drop 8) hi:=by
  conv_lhs => rw [← List.take_append_drop 8 b,← List.take_append_drop 8 (b.drop 8),← List.append_assoc]
  rw [eqPt_append _ _ _ _ (by simp [hb,hlo,hc]),eqPt_append _ _ _ _ (by simp [hb,hlo])]
theorem interp_mid (W:List LeanVM.Parameters.E2→LeanVM.Parameters.E2)
    (hW : ∀ pt:List LeanVM.Parameters.E2,pt.length=22 →
      W pt = ∑ x:Fin (2 ^ 22),W (Lvm6.boolPt 22 x) * Lvm6.eqPt (Lvm6.boolPt 22 x) pt)
    (lo m hi:List LeanVM.Parameters.E2) (hlo:lo.length=8) (hm:m.length=8) (hhi:hi.length=6) :
    W (lo ++ m ++ hi) = ∑ j∈range 256,W (lo ++ cubeE 8 j ++ hi) * Lvm6.eqPt (cubeE 8 j) m:=by
  have hlen : ∀ j,(lo ++ cubeE 8 j ++ hi).length=22:=fun j => by simp [hlo,hhi,cubeE_length]
  rw [hW _ (by simp [hlo,hm,hhi])]
  have hR : ∑ j∈range 256,W (lo ++ cubeE 8 j ++ hi) * Lvm6.eqPt (cubeE 8 j) m =
      ∑ j∈range 256,(∑ x:Fin (2 ^ 22),W (Lvm6.boolPt 22 x) * Lvm6.eqPt (Lvm6.boolPt 22 x) (lo ++ cubeE 8 j ++ hi)) *
        Lvm6.eqPt (cubeE 8 j) m :=
    Finset.sum_congr rfl fun j _ => by rw [← hW _ (hlen j)]
  rw [hR]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hb:(Lvm6.boolPt 22 x).length=22:=by simp [Lvm6.boolPt]
  rw [eqPt_split3 _ _ _ _ hlo hm hb]
  have hb2:((Lvm6.boolPt 22 x).drop 8 |>.take 8).length=8:=by simp [hb]
  rw [← eq_reproduce 8 _ m hb2 hm,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eqPt_split3 _ _ _ _ hlo (cubeE_length 8 j) hb]
  ring
end Lvm6.Whir.PQ.VS
namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.SPB Lvm.Typed Lvm.Loop Lvm.M3
def sMid (X:List FE2):List FE2:=(List.range 256).map fun j => eqPtFB (cubePtF 8 j) ((X.drop 8).take 8)
def interpF (f:List FE2→FE2) (X:List FE2):FE2 :=
  if X.length=22 then dot8 f (X.take 8) (X.drop 16) (sMid X) else f X
theorem cubePtF_map (n j:ℕ):(cubePtF n j).map FE2.toE2=Lvm6.Whir.PQ.VS.cubeE n j:=by
  simp only [cubePtF,Lvm6.Whir.PQ.VS.cubeE,List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun i => by
    simp only [Function.comp_apply]; split <;> simp [toE2_one',toE2_zero'])
theorem dec_map (c:FClaim) (Y:List FE2):c.dec.1 (Y.map FE2.toE2)=FE2.toE2 (c.f Y):=by
  simp only [FClaim.dec,List.map_map,Function.comp_def,FE2.ofE2_toE2,List.map_id']
theorem interpF_eq (c:FClaim) (hc:c.dec.Multiaffine 22):interpF c.f=c.f:=by
  funext X
  unfold interpF
  split_ifs with h
  swap
  · rfl
  apply FE2.toE2_injective
  have hX:X=X.take 8 ++ (X.drop 8).take 8 ++ X.drop 16:=by
    have h16:X.drop 16=(X.drop 8).drop 8:=by rw [List.drop_drop]
    rw [h16,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have key:=Lvm6.Whir.PQ.VS.interp_mid c.dec.1 (fun pt hpt => hc pt hpt) ((X.take 8).map FE2.toE2)
    (((X.drop 8).take 8).map FE2.toE2) ((X.drop 16).map FE2.toE2) (by simp [h]) (by simp [h]) (by simp [h])
  rw [← List.map_append,← List.map_append,← hX,dec_map] at key
  rw [key,dot8,toE2_sumR]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj':=mem_range.mp hj
  rw [toE2_mul',← cubePtF_map,← List.map_append,← List.map_append,dec_map]
  congr 1
  simp only [sMid,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj',Option.map_some,
    Option.getD_some,eqPtFB_eq,toE2_eqPtF]
theorem openTwin_interp {Pw:Lvm6.StackClaim6→VerifierProgram Bool} {fw:(List FE2→FE2)→FE2→VF Bool}
    (hw:OpenTwin Pw fw):OpenTwin Pw (fun f v => fw (interpF f) v):=by
  intro c hc
  show TwinF id (Pw c.dec) (fw (interpF c.f) c.v)
  rw [interpF_eq c hc]
  exact hw c hc
def terminalW (fw:(List FE2→FE2)→FE2→VF Bool) (c0 c1:PointValue) (p:FrontWord) (mu:FE2)
    (rl:List (FE2 × FE2)) (gamma:FE2):VF Bool :=
  let sp:=endWord p.1.1.1
  let w:=wBitOfFB p.2
  let a:=p.1.1.2.2
  let cs:=Six.Fast.accCoefficients a
  let eqs:=eqArrB 7 a.zs
  let coeffs:=powersF gamma 6
  let value:=dotF coeffs [c0.2,c1.2,FrobK.valFoldF 64 rl (sp.value + mu * w.v),
    0,Six.Fast.leafValue a cs eqs,sumF p.2.rv]
  fw (fun X => if X.length=22 then terminalDot c0 c1 p mu rl gamma (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray
    else (batchF gamma (pcFB c0 :: pcFB c1 :: mergedClaim sp w mu rl :: residues p)).f X) value
theorem terminalW_eq (fw:(List FE2→FE2)→FE2→VF Bool) (c0 c1:PointValue) (p:FrontWord) (mu:FE2)
    (rl:List (FE2 × FE2)) (gamma:FE2) :
    terminalW fw c0 c1 p mu rl gamma =
      let f:=mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl
      let c:=batchF gamma (pcFB c0 :: pcFB c1 :: f :: residues p)
      fw (interpF c.f) c.v:=by
  dsimp only
  unfold terminalW
  simp only [Six.Fast.leafValue_eq]
  congr 1
  funext X
  unfold interpF
  split_ifs with h
  · exact terminalDot_eq _ _ _ _ _ _ _ _ _ (by simp [h]) (by simp [h])
  · rfl
def directProgramW (fw:(List FE2→FE2)→FE2→VF Bool) (x:Hdr):VF Bool :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (frontF x y) fun p =>
  VF.bind (fE2Sample gC1) fun mu =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT=true ∧
      Params17BS.batchT≤2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => terminalW fw c.1 c.2 p mu rl (v.getD 0 0)
theorem directW_eq (fw:(List FE2→FE2)→FE2→VF Bool) (x:Hdr) :
    directProgramW fw x=simpleProgramW (fun f v => fw (interpF f) v) x:=by
  unfold directProgramW simpleProgramW
  rw [← fCommitBB_eq]
  unfold fCommitBD fCommitBB simpleRestW fastPhase switch fRingPhaseB claimOfBHF
  simp only [vf_bind_assoc,vf_bind_pure_left,vf_bind_guard_left]
  refine vf_bind_congr _ fun y => vf_bind_congr _ fun _ => vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z => vf_bind_congr _ fun y0 => vf_bind_congr _ fun y1 =>
    vf_bind_congr _ fun p => vf_bind_congr _ fun mu => vf_bind_congr _ fun rl =>
    vf_guard_congr _ (vf_bind_congr _ fun v => ?_)
  exact terminalW_eq _ _ _ _ _ _ _
def decisionWD (fw:(List FE2→FE2)→FE2→VF Bool) (π:ByteArray) (acc:List NV):Bool :=
  match directProgramW fw (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b,[]) => b
  | _ => false
theorem decisionWD_eq (fw:(List FE2→FE2)→FE2→VF Bool) :
    decisionWD fw=decisionW (fun f v => fw (interpF f) v):=by
  funext π acc
  unfold decisionWD decisionW
  rw [directW_eq]
  try rfl
end Lvm6.KBB.Four.Fast
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm
open LeanVM.Protocol.Compile hiding Proof Bytes Word
@[inline] def decRdB (π:ByteArray) (o w:Nat):FE2 :=
  if w=16 then fe2At π o else if w=8 then ⟨Lvm.kAt π o,Lvm.kAt ByteArray.empty 0⟩ else decRd π o w
theorem e2OfE_read8 (π:ByteArray) (o:Nat) :
    e2OfE (eOfBytes (((bl π).drop o).take 8))=FE2.toE2 ⟨Lvm.kAt π o,Lvm.kAt ByteArray.empty 0⟩:=by
  simp only [e2OfE,limb_eOfBytes,FE2.toE2]
  congr 1
  · refine (Lvm.VEq.toBF64_kAt_of π o _ fun i hi => ?_).symm
    rw [show 8 * (0:Fin 3).val=0 from rfl,List.drop_zero,get!_bl,List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD,List.getElem?_take,if_pos (by omega),List.getElem?_drop]
  · rw [show 8 * (1:Fin 3).val=8 from rfl,List.drop_eq_nil_of_le (by simp)]
    exact (Lvm.VEq.toBF64_kAt_of ByteArray.empty 0 [] fun i _ => by
      rw [get!_bl]; simp [bl]).symm
theorem decRdB_eq:decRdB=decRd:=by
  funext π o w
  unfold decRdB
  split_ifs with h16 h8
  · unfold decRd; rw [if_pos h16]
  · apply FE2.toE2_injective
    rw [toE2_decRd,h8,e2OfE_read8]
  · rfl
def fReadFB (π:ByteArray) (tr:List NV):Option (FE2 × List NV) :=
  (fRead π tr).map fun r => (decRdB π r.1.1 r.1.2,r.2)
theorem fReadFB_eq:fReadFB=fReadF:=by
  funext π tr
  simp only [fReadFB,fReadF,decRdB_eq]
def fE2ReadsB:ℕ→VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind fReadFB fun x => VF.bind (fE2ReadsB n) fun xs => VF.pure (x :: xs)
theorem fE2ReadsB_eq : ∀ n,fE2ReadsB n=fE2Reads n
  | 0 => rfl
  | n + 1 => by rw [fE2ReadsB,fE2Reads,fReadFB_eq,fE2ReadsB_eq n]
end Lvm6.V
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset
def ptTab:Array FE2:=(Array.range 32).map ptF
def novTab:Array (Array FE2):=(Array.range 32).map fun n => (Array.range 16).map fun u => novF (nwF (kOfNat n)) u
def denA:Array FE2:=(Array.range 16).map fun i => (∏ j∈(range 16).erase i,(ptF i - ptF j))⁻¹
def denQ:Array FE2 :=
  (Array.range 16).map fun i => (∏ j∈(range 16).erase i,(ptF (16 + i) - ptF (16 + j)))⁻¹
def basQ:Array (Array FE2):=(Array.range 16).map fun l => (Array.range 16).map fun i =>
  (∏ j∈(range 16).erase i,(ptF (16 + l) - ptF j)) * (∏ j∈(range 16).erase i,(ptF i - ptF j))⁻¹
def w4Inv:Array FE2:=(Array.range 16).map fun l => (W4F (16 + l))⁻¹
theorem getD_mapRange {α:Type} (f:ℕ→α) (n i:ℕ) (d:α) (h:i < n) :
    ((Array.range n).map f).getD i d=f i:=by
  simp [Array.getD_eq_getD_getElem?,h]
def polyT (c:ℕ→FE2) (n:ℕ):FE2 := ∑ u∈range 16,c u * (novTab.getD n #[]).getD u 0
theorem polyT_eq (c:ℕ→FE2) (n:ℕ) (hn:n < 32):polyT c n=polyF c n:=by
  unfold polyT polyF novTab
  refine sum_congr rfl fun u hu => ?_
  rw [getD_mapRange _ _ _ _ hn,getD_mapRange _ _ _ _ (mem_range.mp hu)]
def WFB (g0 V:ℕ→FE2) (z:FE2) (x:ℕ):FE2 :=
  let P:Array FE2:=(Array.range 32).map fun n => polyT g0 n * polyT V n
  let xF:=ptF x
  let A := ∑ i∈range 16,P.getD i 0 * (∏ j∈(range 16).erase i,(xF - ptTab.getD j 0)) * denA.getD i 0
  let Qs:Array FE2:=(Array.range 16).map fun l =>
    (P.getD (16 + l) 0 - ∑ i∈range 16,P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0
  A + z * ∑ l∈range 16,Qs.getD l 0 * (∏ j∈(range 16).erase l,(xF - ptTab.getD (16 + j) 0)) * denQ.getD l 0
theorem sumA_eq (Pn:ℕ→FE2) (P:Array FE2) (hP : ∀ n < 32,P.getD n 0=Pn n) (y:FE2) :
    ∑ i∈range 16,P.getD i 0 * (∏ j∈(range 16).erase i,(y - ptTab.getD j 0)) * denA.getD i 0 =
      lagF Pn (fun i => ptF i) y:=by
  unfold lagF
  refine sum_congr rfl fun i hi => ?_
  have hi':=mem_range.mp hi
  have hd:denA.getD i 0=(∏ j∈(range 16).erase i,(ptF i - ptF j))⁻¹:=by
    unfold denA; exact getD_mapRange _ _ _ _ hi'
  have hp : ∏ j∈(range 16).erase i,(y - ptTab.getD j 0) = ∏ j∈(range 16).erase i,(y - ptF j) :=
    prod_congr rfl fun j hj => by
      have:=mem_range.mp (mem_of_mem_erase hj)
      unfold ptTab; rw [getD_mapRange _ _ _ _ (by omega)]
  rw [hP i (by omega),hd,hp]
theorem sumQ_eq (Qb:ℕ→FE2) (Qs:Array FE2) (hQ : ∀ l < 16,Qs.getD l 0=Qb l) (y:FE2) :
    ∑ l∈range 16,Qs.getD l 0 * (∏ j∈(range 16).erase l,(y - ptTab.getD (16 + j) 0)) * denQ.getD l 0 =
      lagF Qb (fun i => ptF (16 + i)) y:=by
  unfold lagF
  refine sum_congr rfl fun l hl => ?_
  have hl':=mem_range.mp hl
  have hd:denQ.getD l 0=(∏ j∈(range 16).erase l,(ptF (16 + l) - ptF (16 + j)))⁻¹:=by
    unfold denQ; exact getD_mapRange _ _ _ _ hl'
  have hp : ∏ j∈(range 16).erase l,(y - ptTab.getD (16 + j) 0) =
      ∏ j∈(range 16).erase l,(y - ptF (16 + j)) :=
    prod_congr rfl fun j hj => by
      have:=mem_range.mp (mem_of_mem_erase hj)
      unfold ptTab; rw [getD_mapRange _ _ _ _ (by omega)]
  rw [hQ l hl',hd,hp]
theorem qEntry_eq (Pn:ℕ→FE2) (P:Array FE2) (hP : ∀ n < 32,P.getD n 0=Pn n) (l:ℕ) (hl:l < 16) :
    (P.getD (16 + l) 0 - ∑ i∈range 16,P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0 =
      (Pn (16 + l) - lagF Pn (fun i => ptF i) (ptF (16 + l))) * (W4F (16 + l))⁻¹:=by
  have hw:w4Inv.getD l 0=(W4F (16 + l))⁻¹:=by unfold w4Inv; exact getD_mapRange _ _ _ _ hl
  have hs : ∑ i∈range 16,P.getD i 0 * (basQ.getD l #[]).getD i 0=lagF Pn (fun i => ptF i) (ptF (16 + l)):=by
    unfold lagF
    refine sum_congr rfl fun i hi => ?_
    have hi':=mem_range.mp hi
    have hb:(basQ.getD l #[]).getD i 0=(∏ j∈(range 16).erase i,(ptF (16 + l) - ptF j)) *
        (∏ j∈(range 16).erase i,(ptF i - ptF j))⁻¹:=by
      unfold basQ; rw [getD_mapRange _ _ _ _ hl,getD_mapRange _ _ _ _ hi']
    rw [hb,hP i (by omega),mul_assoc]
  rw [hw,hs,hP (16 + l) (by omega)]
theorem WFB_eq:WFB=WF:=by
  funext g0 V z x
  let P:Array FE2:=(Array.range 32).map fun n => polyT g0 n * polyT V n
  let Pn:=fun n => polyF g0 n * polyF V n
  have hP : ∀ n < 32,P.getD n 0=Pn n:=fun n hn => by
    show ((Array.range 32).map fun n => polyT g0 n * polyT V n).getD n 0=polyF g0 n * polyF V n
    rw [getD_mapRange _ _ _ _ hn,polyT_eq _ _ hn,polyT_eq _ _ hn]
  let Qb:=fun l => (Pn (16 + l) - lagF Pn (fun i => ptF i) (ptF (16 + l))) * (W4F (16 + l))⁻¹
  let Qs:Array FE2:=(Array.range 16).map fun l =>
    (P.getD (16 + l) 0 - ∑ i∈range 16,P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0
  have hQ : ∀ l < 16,Qs.getD l 0=Qb l:=fun l hl => by
    show ((Array.range 16).map fun l =>
      (P.getD (16 + l) 0 - ∑ i∈range 16,P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0).getD l 0=_
    rw [getD_mapRange _ _ _ _ hl]
    exact qEntry_eq Pn P hP l hl
  show (∑ i∈range 16,P.getD i 0 * (∏ j∈(range 16).erase i,(ptF x - ptTab.getD j 0)) * denA.getD i 0) +
      z * ∑ l∈range 16,Qs.getD l 0 * (∏ j∈(range 16).erase l,(ptF x - ptTab.getD (16 + j) 0)) * denQ.getD l 0 =
    lagF Pn (fun i => ptF i) (ptF x) + z * lagF Qb (fun i => ptF (16 + i)) (ptF x)
  rw [sumA_eq Pn P hP,sumQ_eq Qb Qs hQ]
def powAcc (acc a:FE2):ℕ→List FE2
  | 0 => []
  | n + 1 => acc :: powAcc (acc * a) a n
theorem powAcc_getD : ∀ (n:ℕ) (acc a:FE2) (j:ℕ),j < n→(powAcc acc a n).getD j 0=acc * powF a j
  | 0,_,_,_,h => absurd h (Nat.not_lt_zero _)
  | n + 1,acc,a,0,_ => by simp [powAcc,powF]
  | n + 1,acc,a,j + 1,h => by
    rw [powAcc,List.getD_cons_succ,powAcc_getD n (acc * a) a j (by omega),powF]
    ring
theorem laneSum_eq (π:ByteArray) (r:RowsF) (k:ℕ) (a:FE2) :
    ∑ j∈range 16,(powAcc 1 a 16).getD j 0 *
      ((Array.range 16).map fun j => laneF64 false π r r.os[k]? j).getD j 0 =
    ∑ j∈range 16,powF a j * laneF64 false π r r.os[k]? j:=by
  refine sum_congr rfl fun j hj => ?_
  have hj':=mem_range.mp hj
  rw [powAcc_getD 16 1 a j hj',one_mul,getD_mapRange _ _ _ _ hj']
def GEFC (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ):FE2 :=
  let Gs:Array FE2:=(Array.range 16).map fun j => laneF64 false π r r.os[k]? j
  let xF:=ptF x
  let T1 := ∑ t∈range 80,γv.getD t 0 *
    ((∑ j∈range 16,(powAcc 1 (sv.getD (2 * t + 1) 0) 16).getD j 0 * Gs.getD j 0) + v.getD t 0) *
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0:=fun u => γv.getD (80 + u) 0
  let Lr := ∑ j∈range 16,eqAtF (bo.rs.take 4) j * Gs.getD j 0
  let W:=WFB g0 (fun u => bo.V.getD u 0) (W4F 16 * bo.ζ) x
  let Nh:=FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹
theorem lrSum_eq (π:ByteArray) (r:RowsF) (k:ℕ) (rs:List FE2) :
    ∑ j∈range 16,eqAtF (rs.take 4) j * ((Array.range 16).map fun j => laneF64 false π r r.os[k]? j).getD j 0 =
    ∑ j∈range 16,eqAtF (rs.take 4) j * laneF64 false π r r.os[k]? j :=
  sum_congr rfl fun j hj => by rw [getD_mapRange _ _ _ _ (mem_range.mp hj)]
theorem GEFC_eq:GEFC=GEF:=by
  funext π sv v bo γv r k x
  simp only [GEFC,GEF,WFB_eq,laneSum_eq,lrSum_eq]
def pvFC (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ):FE2 :=
  tauF (GEFC π sv v bo γv r k x)
theorem pvFC_eq:pvFC=pvF:=by
  funext π sv v bo γv r k x
  simp only [pvFC,pvF,GEFC_eq]
def respCoef (rv:List FE2):Array FE2:=(Array.range 255).map fun c => FE2.ofK (kOfNat (codeF rv c))
def respG (A:Array FE2) (x:ℕ):FE2 :=
  let nw:=nwF (kOfNat x)
  ∑ c∈range 255,A.getD c 0 * ∏ i∈range 8,if c.testBit i then FE2.ofK (nw.getD i 0) else 1
theorem respG_eq (rv:List FE2) (x:ℕ):respG (respCoef rv) x=respF rv x:=by
  unfold respG respF respCoef
  exact sum_congr rfl fun c hc => by rw [getD_mapRange _ _ _ _ (mem_range.mp hc)]
def fTermPQC (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=respCoef rv
    if (List.finRange 9).all (fun k => pvFC π sv v bo γv r k (posNF 22 5 qv k) == respG A (posNF 22 5 qv k))
    then some (true,tr) else none
theorem fTermPQC_eq:fTermPQC=fTermPQ pvF respF:=by
  funext sv v bo
  simp only [fTermPQC,fTermPQ,fE2ReadsB_eq,respG_eq,pvFC_eq]
def fFinPQC (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQC sv v bo
theorem fFinPQC_eq:fFinPQC=fFinPQ pvF respF:=by
  funext φ σ sv v
  simp only [fFinPQC,fFinPQ,fTermPQC_eq]
def powAccB (acc a:FE2):ℕ→List FE2
  | 0 => []
  | n + 1 => acc :: powAccB (m2B acc a) a n
theorem powAccB_eq : ∀ (n:ℕ) (acc a:FE2),powAccB acc a n=powAcc acc a n
  | 0,_,_ => rfl
  | n + 1,acc,a => by rw [powAccB,powAcc,m2B_mul,powAccB_eq n]
def powTab (sv:List FE2):Array (List FE2) :=
  (Array.range 80).map fun t => powAccB 1 (sv.getD (2 * t + 1) 0) 16
def GEFD (PW:Array (List FE2)) (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF)
    (k x:ℕ):FE2 :=
  let Gs:Array FE2:=(Array.range 16).map fun j => laneF64 false π r r.os[k]? j
  let xF:=ptF x
  let T1:=sumRangeFE2 80 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 16 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0:=fun u => γv.getD (80 + u) 0
  let Lr := ∑ j∈range 16,eqAtF (bo.rs.take 4) j * Gs.getD j 0
  let W:=WFB g0 (fun u => bo.V.getD u 0) (W4F 16 * bo.ζ) x
  let Nh:=FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹
theorem T1D_eq (sv v γv:List FE2) (Gs:Array FE2) (G:ℕ→FE2) (hG : ∀ j < 16,Gs.getD j 0=G j)
    (xF:FE2) :
    ∑ t∈range 80,γv.getD t 0 * ((∑ j∈range 16,((powTab sv).getD t []).getD j 0 * Gs.getD j 0) +
      v.getD t 0) * (xF + sv.getD (2 * t) 0)⁻¹ =
    ∑ t∈range 80,γv.getD t 0 * ((∑ j∈range 16,powF (sv.getD (2 * t + 1) 0) j * G j) + v.getD t 0) *
      (xF + sv.getD (2 * t) 0)⁻¹:=by
  refine sum_congr rfl fun t ht => ?_
  have ht':=mem_range.mp ht
  have hs : ∑ j∈range 16,((powTab sv).getD t []).getD j 0 * Gs.getD j 0 =
      ∑ j∈range 16,powF (sv.getD (2 * t + 1) 0) j * G j:=by
    refine sum_congr rfl fun j hj => ?_
    have hj':=mem_range.mp hj
    unfold powTab
    rw [getD_mapRange _ _ _ _ ht',powAccB_eq,powAcc_getD 16 1 _ j hj',one_mul,hG j hj']
  rw [hs]
theorem GEFD_eq (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ) :
    GEFD (powTab sv) π sv v bo γv r k x=GEF π sv v bo γv r k x:=by
  simp only [GEFD,GEF,sumRangeFE2_eq,m2B_mul,WFB_eq,lrSum_eq]
  rw [T1D_eq sv v γv _ (fun j => laneF64 false π r r.os[k]? j) (fun j hj => getD_mapRange _ _ _ _ hj)]
def pvFD (PW:Array (List FE2)) (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF)
    (k x:ℕ):FE2 :=
  tauF (GEFD PW π sv v bo γv r k x)
theorem pvFD_eq (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ) :
    pvFD (powTab sv) π sv v bo γv r k x=pvF π sv v bo γv r k x:=by
  rw [pvFD,pvF,GEFD_eq]
def fTermPQD (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=respCoef rv
    let PW:=powTab sv
    if (List.finRange 9).all (fun k => pvFD PW π sv v bo γv r k (posNF 22 5 qv k) == respG A (posNF 22 5 qv k))
    then some (true,tr) else none
theorem fTermPQD_eq:fTermPQD=fTermPQ pvF respF:=by
  funext sv v bo
  simp only [fTermPQD,fTermPQ,fE2ReadsB_eq,respG_eq,pvFD_eq]
def fFinPQD (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQD sv v bo
theorem fFinPQD_eq:fFinPQD=fFinPQ pvF respF:=by
  funext φ σ sv v
  simp only [fFinPQD,fFinPQ,fTermPQD_eq]
def nodeP (g0 V:ℕ→FE2):Array FE2:=(Array.range 32).map fun n => polyT g0 n * polyT V n
def nodeQ (P:Array FE2):Array FE2:=(Array.range 16).map fun l =>
  (P.getD (16 + l) 0 - ∑ i∈range 16,P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0
def WFE (P Qs:Array FE2) (z:FE2) (x:ℕ):FE2 :=
  let xF:=ptF x
  let A:=sumRangeFE2 16 fun i =>
    m2B (m2B (P.getD i 0) (∏ j∈(range 16).erase i,(xF - ptTab.getD j 0))) (denA.getD i 0)
  A + m2B z (sumRangeFE2 16 fun l =>
    m2B (m2B (Qs.getD l 0) (∏ j∈(range 16).erase l,(xF - ptTab.getD (16 + j) 0))) (denQ.getD l 0))
theorem WFE_eq (g0 V:ℕ→FE2) (z:FE2) (x:ℕ) :
    WFE (nodeP g0 V) (nodeQ (nodeP g0 V)) z x=WFB g0 V z x:=by
  simp only [WFE,WFB,nodeP,nodeQ,sumRangeFE2_eq,m2B_mul]
def GEFE (PW:Array (List FE2)) (NP NQ:Array FE2) (π:ByteArray) (sv v:List FE2) (bo:OutDF)
    (γv:List FE2) (r:RowsF) (k x:ℕ):FE2 :=
  let Gs:Array FE2:=(Array.range 16).map fun j => laneF64 false π r r.os[k]? j
  let xF:=ptF x
  let T1:=sumRangeFE2 80 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 16 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0:=fun u => γv.getD (80 + u) 0
  let Lr := ∑ j∈range 16,eqAtF (bo.rs.take 4) j * Gs.getD j 0
  let W:=WFE NP NQ (W4F 16 * bo.ζ) x
  let Nh:=FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹
theorem GEFE_eq (π:ByteArray) (sv v:List FE2) (bo:OutDF) (γv:List FE2) (r:RowsF) (k x:ℕ) :
    GEFE (powTab sv) (nodeP (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0))
      (nodeQ (nodeP (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0))) π sv v bo γv r k x =
    GEF π sv v bo γv r k x:=by
  rw [← GEFD_eq]
  simp only [GEFE,GEFD,WFE_eq]
def respH (A:Array FE2) (x:ℕ):FE2 :=
  let nw:=nwF (kOfNat x)
  sumRangeFE2 255 fun c => m2B (A.getD c 0) (∏ i∈range 8,if c.testBit i then FE2.ofK (nw.getD i 0) else 1)
theorem respH_eq (rv:List FE2) (x:ℕ):respH (respCoef rv) x=respF rv x:=by
  rw [← respG_eq]
  simp only [respH,respG,sumRangeFE2_eq,m2B_mul]
def fTermPQE (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=respCoef rv
    let PW:=powTab sv
    let NP:=nodeP (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0)
    let NQ:=nodeQ NP
    if (List.finRange 9).all (fun k =>
        tauF (GEFE PW NP NQ π sv v bo γv r k (posNF 22 5 qv k)) == respH A (posNF 22 5 qv k))
    then some (true,tr) else none
theorem fTermPQE_eq:fTermPQE=fTermPQ pvF respF:=by
  funext sv v bo
  simp only [fTermPQE,fTermPQ,fE2ReadsB_eq,respH_eq,GEFE_eq,pvF]
  try rfl
def fFinPQE (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQE sv v bo
theorem fFinPQE_eq:fFinPQE=fFinPQ pvF respF:=by
  funext φ σ sv v
  simp only [fFinPQE,fFinPQ,fTermPQE_eq]
def prodR (f:ℕ→FE2):ℕ→FE2
  | 0 => 1
  | n + 1 => m2B (prodR f n) (f n)
theorem prodR_eq (f:ℕ→FE2) : ∀ n,prodR f n = ∏ i∈range n,f i
  | 0 => by simp [prodR]
  | n + 1 => by rw [prodR,prodR_eq f n,m2B_mul,prod_range_succ]
theorem prod_erase_ite (g:ℕ→FE2) (i:ℕ) :
    prodR (fun j => if j=i then 1 else g j) 16 = ∏ j∈(range 16).erase i,g j:=by
  rw [prodR_eq]
  by_cases hi:i < 16
  · rw [← mul_prod_erase (range 16) _ (mem_range.mpr hi),if_pos rfl,one_mul]
    exact prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)
  · rw [erase_eq_of_notMem (fun h => hi (mem_range.mp h))]
    exact prod_congr rfl fun j hj => if_neg fun h => hi (by subst h; exact mem_range.mp hj)
def WFF (P Qs:Array FE2) (z:FE2) (x:ℕ):FE2 :=
  let xF:=ptF x
  let A:=sumRangeFE2 16 fun i =>
    m2B (m2B (P.getD i 0) (prodR (fun j => if j=i then 1 else xF - ptTab.getD j 0) 16)) (denA.getD i 0)
  A + m2B z (sumRangeFE2 16 fun l =>
    m2B (m2B (Qs.getD l 0) (prodR (fun j => if j=l then 1 else xF - ptTab.getD (16 + j) 0) 16))
      (denQ.getD l 0))
theorem WFF_eq:WFF=WFE:=by
  funext P Qs z x
  simp only [WFF,WFE,prod_erase_ite]
def GEFF (PW:Array (List FE2)) (NP NQ:Array FE2) (π:ByteArray) (sv v:List FE2) (bo:OutDF)
    (γv:List FE2) (r:RowsF) (k x:ℕ):FE2 :=
  let Gs:Array FE2:=(Array.range 16).map fun j => laneF64 false π r r.os[k]? j
  let xF:=ptF x
  let T1:=sumRangeFE2 80 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 16 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0:=fun u => γv.getD (80 + u) 0
  let Lr:=sumRangeFE2 16 fun j => m2B (eqAtF (bo.rs.take 4) j) (Gs.getD j 0)
  let W:=WFF NP NQ (W4F 16 * bo.ζ) x
  let Nh:=FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + m2B (m2B (polyF g0 x) Lr + W) Nh⁻¹
theorem GEFF_eq:GEFF=GEFE:=by
  funext PW NP NQ π sv v bo γv r k x
  simp only [GEFF,GEFE,WFF_eq,sumRangeFE2_eq,m2B_mul]
def respI (A:Array FE2) (x:ℕ):FE2 :=
  let nw:=nwF (kOfNat x)
  sumRangeFE2 255 fun c => m2B (A.getD c 0) (prodR (fun i => if c.testBit i then FE2.ofK (nw.getD i 0) else 1) 8)
theorem respI_eq:respI=respH:=by
  funext A x
  simp only [respI,respH,prodR_eq]
def fTermPQF (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=respCoef rv
    let PW:=powTab sv
    let NP:=nodeP (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0)
    let NQ:=nodeQ NP
    if (List.finRange 9).all (fun k =>
        tauF (GEFF PW NP NQ π sv v bo γv r k (posNF 22 5 qv k)) == respI A (posNF 22 5 qv k))
    then some (true,tr) else none
theorem fTermPQF_eq:fTermPQF=fTermPQ pvF respF:=by
  rw [← fTermPQE_eq]
  funext sv v bo
  simp only [fTermPQF,fTermPQE,GEFF_eq,respI_eq]
def fFinPQF (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQF sv v bo
theorem fFinPQF_eq:fFinPQF=fFinPQ pvF respF:=by
  funext φ σ sv v
  simp only [fFinPQF,fFinPQ,fTermPQF_eq]
def novN (nw:List FK) (u:ℕ):FE2:=prodR (fun i => if u.testBit i then FE2.ofK (nw.getD i 0) else 1) 4
-- Form all products with one omitted factor from a prefix and a suffix.
private def prefixProducts (f:ℕ→FE2) : ℕ→Array FE2
  | 0 => #[1]
  | n+1 =>
    let a:=prefixProducts f n
    a.push (m2B (a.getD n 1) (f n))

private theorem prefix_ok (f:ℕ→FE2) (n:ℕ) :
    (prefixProducts f n).size=n+1 ∧
    ∀ i≤n,(prefixProducts f n).getD i 1=prodR f i := by
  induction n with
  | zero => exact ⟨rfl,fun i h => by interval_cases i; rfl⟩
  | succ n ih =>
    rw [prefixProducts]
    refine ⟨by rw [Array.size_push,ih.1],?_⟩
    intro i hi
    by_cases h:i=n+1
    · subst i
      rw [prodR,← ih.2 n le_rfl]
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,ih.1,ite_true,Option.getD_some]
    · have hle:i≤n:=by omega
      rw [← ih.2 i hle]
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,ih.1,ite_eq_right h]

private def omitProducts (f:ℕ→FE2) : ℕ→FE2 :=
  let low:=prefixProducts f 16
  let high:=prefixProducts (fun i => f (15-i)) 16
  fun i => m2B (low.getD i 1) (high.getD (15-i) 1)

private theorem omitProducts_eq (f:ℕ→FE2) (i:ℕ) (hi:i<16) :
    omitProducts f i=prodR (fun j => if j=i then 1 else f j) 16 := by
  simp only [omitProducts]
  rw [(prefix_ok _ _).2 i hi.le,(prefix_ok _ _).2 (15-i) (by omega),m2B_mul]
  simp only [prodR_eq]
  rw [show 16=i+1+(15-i) by omega,prod_range_add,prod_range_succ,if_pos rfl,mul_one]
  congr 1
  · exact prod_congr rfl fun j hj => (ite_eq_right (mem_range.mp hj).ne).symm
  · rw [← Finset.prod_range_reflect (fun j => f (15-j))]
    refine prod_congr rfl fun j hj => ?_
    have hj:=mem_range.mp hj
    rw [ite_eq_right (by omega : i+1+j≠i)]
    congr 1
    omega

private def interpolatePair (P D:Array FE2) (f:ℕ→FE2) : FE2 :=
  let a:=omitProducts f
  sumRangeFE2 16 fun i => m2B (m2B (P.getD i 0) (a i)) (D.getD i 0)

private theorem interpolatePair_eq (P D:Array FE2) (f:ℕ→FE2) :
    interpolatePair P D f =
      sumRangeFE2 16 fun i =>
        m2B (m2B (P.getD i 0) (prodR (fun j => if j=i then 1 else f j) 16)) (D.getD i 0) := by
  simp only [interpolatePair,sumRangeFE2_eq]
  exact sum_congr rfl fun i hi => by rw [omitProducts_eq f i (mem_range.mp hi)]

def WFG (P Qs:Array FE2) (z xF:FE2):FE2 :=
  interpolatePair P denA (fun j => xF - ptTab.getD j 0) +
    m2B z (interpolatePair Qs denQ (fun j => xF - ptTab.getD (16+j) 0))

def GEFG (PW:Array (List FE2)) (NP NQ:Array FE2) (z:FE2) (eT:Array FE2) (π:ByteArray)
    (sv v:List FE2) (γv:List FE2) (r:RowsF) (k:ℕ) (xK:FK) (nw:List FK) (ζ:FE2):FE2 :=
  let Gs:Array FE2:=(Array.range 16).map fun j => laneF64 false π r r.os[k]? j
  let xF:=FE2.ofK xK
  let T1:=sumRangeFE2 80 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 16 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let pg:=sumRangeFE2 16 fun u => m2B (γv.getD (80 + u) 0) (novN nw u)
  let Lr:=sumRangeFE2 16 fun j => m2B (eT.getD j 0) (Gs.getD j 0)
  let W:=WFG NP NQ z xF
  let Nh:=FE2.ofK (nw.getD 4 0) + ζ
  T1 + m2B (m2B pg Lr + W) Nh⁻¹
theorem GEFG_eq (PW:Array (List FE2)) (NP NQ:Array FE2) (π:ByteArray) (sv v:List FE2) (bo:OutDF)
    (γv:List FE2) (r:RowsF) (k x:ℕ) :
    GEFG PW NP NQ (W4F 16 * bo.ζ) ((Array.range 16).map (eqAtF (bo.rs.take 4))) π sv v γv r k (kOfNat x)
      (nwF (kOfNat x)) bo.ζ=GEFF PW NP NQ π sv v bo γv r k x:=by
  have hL : ∀ Gs:Array FE2,(sumRangeFE2 16 fun j =>
      m2B (((Array.range 16).map (eqAtF (bo.rs.take 4))).getD j 0) (Gs.getD j 0)) =
      sumRangeFE2 16 fun j => m2B (eqAtF (bo.rs.take 4) j) (Gs.getD j 0):=fun Gs => by
    simp only [sumRangeFE2_eq]
    exact sum_congr rfl fun j hj => by rw [getD_mapRange _ _ _ _ (mem_range.mp hj)]
  simp only [GEFG,GEFF,WFG,interpolatePair_eq,WFF,novN,polyF,novF,prodR_eq,sumRangeFE2_eq,m2B_mul,ptF] at hL ⊢
  rw [hL]
-- Split the multilinear polynomial on its last variable. Evaluating
-- the two coefficient blocks directly avoids the monomial table.
private def evaluateBlock (a:Array FE2) (nw:List FK) (start:Nat) : Nat→FE2
  | 0 => a.getD start 0
  | n+1 =>
    let v:=evaluateBlock a nw start n
    let w:=evaluateBlock a nw (start+2^n) n
    v + m2B (FE2.ofK (nw.getD n 0)) w

private theorem evaluateBlock_eq (a:Array FE2) (nw:List FK) (start n:Nat) :
    evaluateBlock a nw start n =
      ∑ c∈range (2^n), a.getD (start+c) 0 *
        (∏ i∈range n,if c.testBit i then FE2.ofK (nw.getD i 0) else 1) := by
  induction n generalizing start with
  | zero => simp [evaluateBlock]
  | succ n ih =>
    rw [evaluateBlock,ih,ih,m2B_mul,pow_succ,mul_two,sum_range_add,mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro c hc
      simp only [prod_range_succ,Nat.testBit_lt_two_pow (mem_range.mp hc),Bool.false_eq_true,ite_false,mul_one]
    · apply sum_congr rfl
      intro c hc
      have hp : ∏ i∈range n, (if (2^n+c).testBit i then FE2.ofK (nw.getD i 0) else 1) =
          ∏ i∈range n, (if c.testBit i then FE2.ofK (nw.getD i 0) else 1) := by
        exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]
      rw [prod_range_succ,hp,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (mem_range.mp hc)]
      simp only [Nat.add_assoc,Bool.not_false,ite_true]
      ring

def respJ (A:Array FE2) (nw:List FK):FE2 :=
  evaluateBlock (A.extract 0 255) nw 0 8
theorem respJ_eq (A:Array FE2) (x:ℕ):respJ A (nwF (kOfNat x))=respI A x:=by
  rw [respJ,evaluateBlock_eq,show (2:Nat)^8=255+1 from rfl,sum_range_succ]
  simp only [respI,sumRangeFE2_eq,m2B_mul,prodR_eq,zero_add]
  have last : (A.extract 0 255).getD 255 0=0 := by
    simp [Array.getD_eq_getD_getElem?]
  rw [last,zero_mul,add_zero]
  refine sum_congr rfl fun c hc => ?_
  have h:=mem_range.mp hc
  by_cases ha:c<A.size <;> simp [Array.getD_eq_getD_getElem?,Array.getElem?_extract,h,ha]

def fTermPQG (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=respCoef rv
    let PW:=powTab sv
    let NP:=nodeP (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0)
    let NQ:=nodeQ NP
    let z:=W4F 16 * bo.ζ
    let eT:=(Array.range 16).map (eqAtF (bo.rs.take 4))
    if (List.finRange 9).all (fun k =>
        let xK:=kOfNat (posNF 22 5 qv k)
        let nw:=nwF xK
        tauF (GEFG PW NP NQ z eT π sv v γv r k xK nw bo.ζ) == respJ A nw)
    then some (true,tr) else none
theorem fTermPQG_eq:fTermPQG=fTermPQ pvF respF:=by
  rw [← fTermPQF_eq]
  funext sv v bo
  simp only [fTermPQG,fTermPQF,GEFG_eq,respJ_eq]
def fFinPQG (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQG sv v bo
theorem fFinPQG_eq:fFinPQG=fFinPQ pvF respF:=by
  funext φ σ sv v
  simp only [fFinPQG,fFinPQ,fTermPQG_eq]
def fracGo (c d:ℕ→FE2):ℕ→FE2 × FE2
  | 0 => (0,1)
  | n + 1 => let p:=fracGo c d n; (m2B p.1 (d n) + m2B (c n) p.2,m2B p.2 (d n))
theorem fracGo_snd (c d:ℕ→FE2) : ∀ n,(fracGo c d n).2 = ∏ u∈range n,d u
  | 0 => by simp [fracGo]
  | n + 1 => by simp only [fracGo,m2B_mul,fracGo_snd c d n,prod_range_succ]
theorem fracGo_fst (c d:ℕ→FE2) : ∀ n,(fracGo c d n).2≠0 →
    (fracGo c d n).1=(fracGo c d n).2 * ∑ u∈range n,c u * (d u)⁻¹
  | 0,_ => by simp [fracGo]
  | n + 1,h => by
    have h2:(fracGo c d n).2 * d n≠0:=by simpa only [fracGo,m2B_mul] using h
    have hD:(fracGo c d n).2≠0:=left_ne_zero_of_mul h2
    have hd:d n≠0:=right_ne_zero_of_mul h2
    simp only [fracGo,m2B_mul,sum_range_succ]
    rw [fracGo_fst c d n hD]
    have:d n * (d n)⁻¹=1:=mul_inv_cancel₀ hd
    linear_combination (-((fracGo c d n).2 * c n)) * this
def sumDiv (c d:ℕ→FE2) (n:ℕ):FE2 :=
  let p:=fracGo c d n
  if p.2=0 then sumRangeFE2 n fun t => m2B (c t) (d t)⁻¹ else m2B p.1 p.2⁻¹
theorem sumDiv_eq (c d:ℕ→FE2) (n:ℕ):sumDiv c d n = ∑ u∈range n,c u * (d u)⁻¹:=by
  unfold sumDiv
  dsimp only
  split_ifs with h
  · simp only [sumRangeFE2_eq,m2B_mul]
  · rw [m2B_mul,fracGo_fst c d n h,mul_comm,← mul_assoc,inv_mul_cancel₀ h,one_mul]
theorem toArray_getD {α:Type} (l:List α) (i:ℕ) (d:α):l.toArray.getD i d=l.getD i d:=by
  simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
def powTabA (sv:List FE2):Array (Array FE2):=(powTab sv).map List.toArray
theorem powTabA_getD (sv:List FE2) (t j:ℕ) (ht:t < 80) :
    ((powTabA sv).getD t #[]).getD j 0=((powTab sv).getD t []).getD j 0:=by
  unfold powTabA powTab
  rw [Array.map_map,getD_mapRange _ _ _ _ ht,getD_mapRange _ _ _ _ ht,Function.comp_apply,toArray_getD]
namespace Batched
@[inline] private def rowSum (n:Nat) (left right:Nat→GatherFactor) : FE2 :=
  sumU (fun t => multiplyGatherFactors (left t) (right t)) 0 n

-- Share the within-vector products between all of the dot products
-- that use the same vector. For each pair, (a+y)(b+x)+ab+xy=ax+by.
structure Pairs where
  words : Array (GatherFactor × GatherFactor)
  bias : FE2

@[inline] private def cross (a b x y:GatherFactor) : U6 :=
  ⟨Nine.fast (a.re ^^^ y.re) (b.re ^^^ x.re),
   Nine.fast (a.im ^^^ y.im) (b.im ^^^ x.im),
   Nine.fast (a.mix ^^^ y.mix) (b.mix ^^^ x.mix),
   Nine.fast (a.reversedRe ^^^ y.reversedRe) (b.reversedRe ^^^ x.reversedRe),
   Nine.fast (a.reversedIm ^^^ y.reversedIm) (b.reversedIm ^^^ x.reversedIm),
   Nine.fast (a.reversedMix ^^^ y.reversedMix) (b.reversedMix ^^^ x.reversedMix)⟩

private theorem cross_eq (a b x y:GatherFactor) :
    ((cross a b x y).add (multiplyGatherFactors a b)).add (multiplyGatherFactors x y) =
      (multiplyGatherFactors a x).add (multiplyGatherFactors b y) := by
  simp only [cross,multiplyGatherFactors,U6.add,Nine.pairProducts]

def packPairs (n:Nat) (f:Nat→GatherFactor) : Pairs :=
  let a:=Array.ofFn (n:=n) fun j => (f (2*j.val),f (2*j.val+1))
  ⟨a,sumArrU a fun z => multiplyGatherFactors z.1 z.2⟩

def pairSum (a b:Pairs) : FE2 :=
  let v:=sumU (fun i =>
    if h:i<a.words.size ∧ i<b.words.size then
      let p:=a.words[i]'h.1
      let q:=b.words[i]'h.2
      cross p.1 p.2 q.1 q.2
    else U6.zero) 0 a.words.size
  v + a.bias + b.bias

theorem pairSum_eq (n:Nat) (f g:Nat→GatherFactor) :
    pairSum (packPairs n f) (packPairs n g) = rowSum (2*n) f g := by
  have e (u:Nat→GatherFactor) :
      (packPairs n u).bias = ∑ j∈range n,(multiplyGatherFactors (u (2*j)) (u (2*j+1))).fin := by
    simp only [packPairs,sumArrU_eq,Array.toList_ofFn,List.ofFn_eq_map,List.map_map]
    have hfin : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n),hfin]
    exact Fin.sum_univ_eq_sum_range (fun j => (multiplyGatherFactors (u (2*j)) (u (2*j+1))).fin) n
  unfold pairSum
  dsimp only
  rw [e f,e g]
  simp only [packPairs,Array.size_ofFn]
  simp only [rowSum,sumU_eq,Nat.sub_zero,←List.range_eq_range',←E2V.sumF_eq_sum,
    E2V.sumF_map_range,←sum_add_distrib]
  have split (k:Nat) (v:Nat→FE2) :
      ∑ j∈range (2*k),v j= ∑ j∈range k,(v (2*j) + v (2*j+1)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]
  rw [split n]
  refine sum_congr rfl fun j hj => ?_
  have hj':j<n:=mem_range.mp hj
  simp only [packPairs,Array.size_ofFn,hj',and_self,↓reduceDIte,Array.getElem_ofFn]
  rw [←fin_add,←fin_add,cross_eq,fin_add]

end Batched
open Batched (Pairs packPairs pairSum)

private def prepareRow (a:Array FE2) : Pairs :=
  packPairs 8 fun i => prepareGatherFactor (a.getD i 0)

private def preparedPowers (sv:List FE2) : Array Pairs :=
  (powTabA sv).map prepareRow

private theorem preparedPowers_row (a:Array (Array FE2)) (i:Nat) :
    (a.map prepareRow).getD i (prepareRow #[]) = prepareRow (a.getD i #[]) := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases a[i]? <;> rfl

private theorem preparedDot_eq (a b:Array FE2) :
    pairSum (prepareRow a) (prepareRow b) =
      sumRangeFE2 16 fun j => m2B (a.getD j 0) (b.getD j 0) := by
  simp only [prepareRow,Batched.pairSum_eq,Batched.rowSum,multiplyGatherFactors_eq,sumU_eq,
    Nat.sub_zero,fin_m2U,←List.range_eq_range',← Lvm.E2V.sumF_eq_sum,
    Lvm.E2V.sumF_map_range,sumRangeFE2_eq]

def GEFH (PWA:Array Pairs) (NP NQ:Array FE2) (z:FE2) (eT:Array FE2) (π:ByteArray)
    (svA vA γA:Array FE2) (r:RowsF) (k:ℕ) (xK:FK) (nw:List FK) (ζ:FE2):FE2 :=
  let Gs:Array FE2:=(Array.range 16).map fun j => laneF64 false π r r.os[k]? j
  let Gp := prepareRow Gs
  let xF:=FE2.ofK xK
  let T1:=sumDiv (fun t => m2B (γA.getD t 0)
    ((pairSum (PWA.getD t (prepareRow #[])) Gp) + vA.getD t 0))
      (fun t => xF + svA.getD (2 * t) 0) 80
  let pg:=sumRangeFE2 16 fun u => m2B (γA.getD (80 + u) 0) (novN nw u)
  let Lr:=sumRangeFE2 16 fun j => m2B (eT.getD j 0) (Gs.getD j 0)
  let W:=WFG NP NQ z xF
  let Nh:=FE2.ofK (nw.getD 4 0) + ζ
  T1 + m2B (m2B pg Lr + W) Nh⁻¹
theorem GEFH_eq (NP NQ:Array FE2) (z:FE2) (eT:Array FE2) (π:ByteArray) (sv v γv:List FE2)
    (r:RowsF) (k:ℕ) (xK:FK) (nw:List FK) (ζ:FE2) :
    GEFH (preparedPowers sv) NP NQ z eT π sv.toArray v.toArray γv.toArray r k xK nw ζ =
      GEFG (powTab sv) NP NQ z eT π sv v γv r k xK nw ζ:=by
  simp only [GEFH,GEFG,sumDiv_eq,toArray_getD,preparedDot_eq,preparedPowers,preparedPowers_row]
  congr 1
  simp only [sumRangeFE2_eq,m2B_mul]
  refine sum_congr rfl fun t ht => ?_
  simp only [powTabA_getD sv t _ (mem_range.mp ht)]
def fTermPQH (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=respCoef rv
    let PWA:=preparedPowers sv
    let NP:=nodeP (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0)
    let NQ:=nodeQ NP
    let z:=W4F 16 * bo.ζ
    let eT:=(Array.range 16).map (eqAtF (bo.rs.take 4))
    let svA:=sv.toArray
    let vA:=v.toArray
    let γA:=γv.toArray
    if (List.finRange 9).all (fun k =>
        let xK:=kOfNat (posNF 22 5 qv k)
        let nw:=nwF xK
        tauF (GEFH PWA NP NQ z eT π svA vA γA r k xK nw bo.ζ) == respJ A nw)
    then some (true,tr) else none
theorem fTermPQH_eq:fTermPQH=fTermPQ pvF respF:=by
  rw [← fTermPQG_eq]
  funext sv v bo
  simp only [fTermPQH,fTermPQG,GEFH_eq]
def fFinPQH (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2):VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQH sv v bo
theorem fFinPQH_eq:fFinPQH=fFinPQ pvF respF:=by
  funext φ σ sv v
  simp only [fFinPQH,fFinPQ,fTermPQH_eq]
end Lvm6.Subfield32.Fast
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def fLast2B (ffin:(List FE2→FE2)→FE2→List FE2→List FE2→VF Bool) (φ:List FE2→FE2) (σ:FE2) :
    VF Bool :=
  VF.bind (fRoundsT 5701365485713713 4) fun rs =>
  VF.bind (fTailPQ 4 22 32 1 (2 ^ 64) 159 80 1567002504826 4 21 smpOKF (posListF 22 5 21)
    (valsMidFB false 12 4 22 5 21 rs)) fun o =>
  ffin (glueF0 11 21 (fun y => φ (alphasF 4 rs ++ y)) (o.qv.getD 5 0) (posNF 22 5 o.qv))
    (foldsCF 4 rs σ + o.cSum) o.sv o.v
theorem fLast2B_eq:fLast2B=fLast2:=by
  funext ffin φ σ
  simp only [fLast2B,fLast2,valsMidFB_eq,valsMidFH_eq]
def fwFmtB (f:List FE2→FE2) (v:FE2):VF Bool :=
  fMidBWS 5706722233742883 (2 ^ 64) 1835111359556 32 0 15 6 23 22 5 30 5 true (fLast2B fFinPQH)
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v
theorem fwFmtB_eq:fwFmtB=fwFmt:=by
  funext f v
  simp only [fwFmtB,fwFmt,fwPQ,fMidBWS_eq,fLast2B_eq,fFinPQH_eq]
end Lvm6.Subfield32.Fast
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.VS
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
def VSPQ:=VSPQWith (KBB.Four.Fast.decisionWD Lvm6.Subfield32.Fast.fwFmtB)
theorem certifiedHPQ2Fmt (bld:XIR) (hB:Lvm6.Whir.PQ.Rep.BuildOK Lvm6.Whir.PQ.BLD.bFmt bld)
    (hD:XB.DescOkGB (Lvm6.Whir.PQ.Rep.descPQB bld)) (hs:sizeIR (Lvm6.Whir.PQ.Rep.descPQB bld)≤512000) :
    CertificateR XB.declared6B (submissionPQ VSPQ (decBPQ (Lvm6.Whir.PQ.Rep.descPQB bld))):=by
  have h:VSPQ=VSPQWith (KBB.Four.Fast.decisionW
      (fun f v => Lvm6.Subfield32.Fast.fwFmt (KBB.Four.Fast.interpF f) v)):=by
    unfold VSPQ
    rw [KBB.Four.Fast.decisionWD_eq,Lvm6.Subfield32.Fast.fwFmtB_eq]
  rw [h]
  exact certifiedHPQ2V Lvm6.Whir.PQ.BLD.bFmt (Lvm6.Whir.PQ.CNP18.innerASpec_V2 _)
    (Lvm6.Whir.PQ.CNP18.innerASpecU_V2 _) _ _ hD hs
    (Lvm6.Whir.PQ.Rep.repB_PQ _ (KBB.Four.Fast.openTwin_interp Lvm6.Subfield32.Fast.openTwin_fmt) hB
      (Lvm6.Whir.PQ.CNP18.innerASpec_V2 _) (Lvm6.Whir.PQ.CNP18.innerASpecU_V2 _))
end Lvm6.Whir.PQ.VS
end
