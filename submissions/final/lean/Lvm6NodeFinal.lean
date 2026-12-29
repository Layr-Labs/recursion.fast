import Lvm6NodeTailHH
import Lvm6NodeCells
import Lvm6NodeFinC
import Lvm6NodeFinZ
import Lvm6NodeSignedSlots
import Lvm6NodeAsm
import Lvm6NodeFinS

-- Lvm6NodeTailHP.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Hdr
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol
theorem promise_pub {Ti:Ty.TInst6} (hP:Dep.PubCells Ti) (L:Lvm.M3.Lay) (x:Hdr)
    (p:Column L.nuMain × Column L.nuRec) (hx:x.accIn.1.length=Ty.phiVarsE)
    (hok:Ty.AccOkE Ti (V.accFix x)) :
    Ty.PhiQE Ti.Q Ti.lay (Dep.ownC.map (QK.ev2 (Lvm6.Node.memTi Ti L (QD.pwOf Ti (hdrBytes x)) p))) =
      QK.ev2 (Lvm6.Node.memTi Ti L (QD.pwOf Ti (hdrBytes x)) p) Dep.ownYC :=
  promise_of_accOk Ti hx (fun l _ h2 ↦ Dep.pub_lane hP L (hdrBytes x) p (by
    simp only [hdrAccW,Ty.phiVarsE] at h2
    exact lt_of_lt_of_le h2 (by decide))) hok
end Lvm6.Node.Hdr
end

-- Lvm6NodeFinH.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Hdr
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm6.Q
theorem rootLanes_hdr {M:Mem} {ws:List Word} {c:Digest} (hL:LinkOk6 P6 c (decode6 P6 ws))
    (hs : ∀ j < 114,M.k (Dep.lay6.sb + j)=QLink.laneK ws j) :
    Fin.RootLanes M (Lvm6.Node.hdrOf6 (reassemble6 P6 (decode6 P6 ws))).h:=by
  set H:=Lvm6.Q.hdrOf6 (decode6 P6 ws) with hH
  have hlen:H.length=824:=hdrOf6_length hL
  have hx:Lvm6.Node.hdrOf6 (reassemble6 P6 (decode6 P6 ws))=hdrView P17 H:=by
    obtain ⟨rest,hr⟩:=bl_reassemble (decode6 P6 ws)
    show hdrView P17 ((Lvm.Replay.bl (reassemble6 P6 (decode6 P6 ws))).take (V.hdrLen (toV P17)))=_
    rw [hr,show V.hdrLen (toV P17)=H.length by rw [hlen]; rfl,List.take_left]
  have hcell : ∀ l,l < 103→M.k (Dep.sbC + Dep.hdrW l)=QSig.w64 (le8 H (8 * l)).toUInt64:=by
    intro l hl
    have hk:32 + 8 * l + 8≤(P6.getD 1 default).len:=by
      rw [P6_get1]
      simp only [seedLen,hdrLen,cdConsts_P17.1]
      omega
    have hj:Dep.hdrW l < 114:=by
      simp only [Dep.hdrW,Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l=Dep.lay6.sb + Dep.hdrW l from rfl,hs _ hj,laneK_w64,hdrW_eq,
      le8_hdr (P:=P6) (ws:=ws) (by rw [P6_get0]) P6_two hk]
  intro m hm
  rw [hx,Dep.hdrLaneC_eq]
  show K.ofLane (dLane (rdD H 24) m)=FK.toBF64 (M.k (Dep.sbC + Dep.hdrW (3 + m)))
  rw [hcell (3 + m) (by omega)]
  show K.ofLane (dLane (rdD H 24) m)=K.ofLane (K.lane (FK.toBF64 (QSig.w64 (le8 H (8 * (3 + m))).toUInt64)))
  rw [lane_toBF64]
  congr 1
  refine word_ext fun k hk ↦ ?_
  rw [byteOf_dLane _ _ hk,byteOf_le8 _ _ hk]
  have h32:8 * m + k < 32:=by omega
  simp only [rdD,Lvm.FS.dg,Vector.toArray_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,h32,
    dite_true,Option.getD_some,getD_drop']
  congr 1
  omega
end Lvm6.Node.Hdr
end

-- Lvm6NodeFinD.lean
section
set_option autoImplicit false
set_option maxRecDepth 25000
namespace Lvm6.Node.Fin
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters Lvm.QSig Lvm.QLink LeanVM.Protocol
open Multiproof.SmallCaps
local notation "πW" ws => reassemble6 P6 (semanticTrace ws)
theorem claim0At_layered {M:Mem} {ws:List Word} (size:hashedLen6 P6≤8*ws.length)
    (view : ∀ j < ws.length,(logicalMem M).k j=laneK ws j) (work:PowLanes6 P6 ws)
    (c0:StackClaim6) (pass:afterV (commit6 P17) (segC ws)=some (.ret c0)) :
    Claim0At M c0:=by
  have h:=Split.claim0At size view work c0 pass
  have fixedZ:inpD.z0.all fixedC2=true:=by
    rw [inpD_lanes.z0,partLane,show P6=Lvm6.planP17 from Lvm6.planOf_P17_eq]; decide +kernel
  have fixedY:inpD.y0.all fixedC2=true:=by
    rw [inpD_lanes.y0,partLane,show P6=Lvm6.planP17 from Lvm6.planOf_P17_eq]; decide +kernel
  refine ⟨fun x => ?_,?_⟩
  · rw [← eval2Map_original M inpD.z0 fixedZ]
    exact h.w x
  · rw [← eval2Map_original M inpD.y0 fixedY]
    exact h.v
theorem dec_of_node_deployed {B:V.TyBase6} (hB:V.staticOk6 B=true) {L:Lvm.M3.Lay} (hL:L=Ty.L6)
    {x:Hdr} {p:Column L.nuMain × Column L.nuRec} {ws:List Word} {N:ℕ} {vk:RecursionFast.Digest}
    (hOk:OkAt (ctxOf B.Ti.Q) (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p) (famQ6 B.Ti.lay) ⟨nK,0⟩)
    (hin:QIn6 physicalPlan opensP17 lay6 ws (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p)) (hwl:ws.length=2 ^ 16)
    (hinj:GInj N) (hN:(ctxOf B.Ti.Q).cells .K≤N) (hNs:sbC + 2 ^ 16≤N)
    (hinj' : ∀ a b,a < 1024→b < 1024→FK.x ^ a=FK.x ^ b→a=b)
    (hfl:(memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigI.flag=1)
    (hks:SigKSin sigI (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbits:SigBits sigI (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK,0⟩)).1.1
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hfl':(memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigIl.flag=1)
    (hksL:SigKSinC sigIl (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbitsL:SigBitsC sigIl (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK,0⟩)).1.2.pa
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hProj:Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p))
    (hrows:PowRowsHold B.Ti.lay (B.Ti.zX L (QD.pwOf B.Ti (hdrBytes x)) p.1 p.2))
    (hx:x.accIn.1.length=Ty.phiVarsE) (hacc:Ty.AccOkE B.Ti (V.accFix x))
    (hshape:OutShape (n6 B.Ti.lay ⟨nK,0⟩).1) :
    F6 (phases6 (fun sh y ↦ Ty.typedPhase6 sh (V.inst6 B hB y)) ringPhase6 (fun _ cl ↦ Whir.whirP cl)) P17 vk
      (πW ws) (accOf P17 (πW ws) (semanticTrace ws))=true:=by
  set M:=memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p with hMdef
  have hS:=V.staticOk6_ok hB
  have hok:B.Ti.Ok:=⟨hS.lay,hS.one⟩
  have hl:=famQ6_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size:hashedLen6 P6≤8*ws.length:=by rw [rawStreamSize,hwl]; decide
  have physSize:hashedLen6 signedPlan≤8*ws.length:=by rwa [signedGeometry,← rawStreamSize]
  have rawSize:hashedLen6 planP17≤8*ws.length:=by simpa only [← planOf_P17_eq,← show P6=planOf P17 from rfl] using size
  have rawDecode:decode6 P6 (canonicalWords ws)=semanticTrace ws:=by
    change decode6 (planOf P17) _=_
    rw [planOf_P17_eq]
    exact canonicalWords_decode ws physSize rawSize
  have cwSize:hashedLen6 P6≤8*(canonicalWords ws).length:=by simpa using size
  have hM : ∀ j < ws.length,M.k j=laneK ws j:=fun j hj ↦ by
    have e:=hin.stream j (by rw [hwl] at hj; exact hj)
    rwa [show lay6.sb + j=j by simp [lay6,sbC]] at e
  have memoryView:=logicalMem_view hM (by rw [hwl]; decide)
  have hpow:PowLanes6 P6 ws:=powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have work:=canonicalPowLanes size hpow
  have linked:LinkOk6 P6 (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)):=by
    rw [rawDecode]
    change LinkOk6 (planOf P17) _ _
    rw [planOf_P17_eq]
    exact hl.1.2.1
  have hdr:ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)):=by
    rw [rawDecode,signedChildHeader]
    unfold physicalTrace
    rw [← physicalPlan_eq]
    exact hl.2.1
  have prefixCells : ∀ j < 114,M.k (lay6.sb+j)=laneK (canonicalWords ws) j:=by
    intro j hj
    have bound:j < (canonicalWords ws).length:=by rw [canonicalWords_length,hwl]; omega
    have equality:=memoryView j bound
    change M.k (physicalWord j)=_ at equality
    rw [wordBeforeOpenings (by omega)] at equality
    simpa [lay6,sbC] using equality
  rw [← rawDecode]
  have hg:gateC.val M=1:=by
    show FE.ofK (M.k (pbC + 1))=1
    rw [show M.k (pbC + 1)=1 from hfl]
    rfl
  have hN6:=famQ6_node hOk
  have eo:node6E B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gateC=n6 B.Ti.lay:=by
    rw [n6,node6E_congr (Ti:=B.Ti) (Ti':=tiOf B.Ti.lay) rfl]
  rw [eo] at hN6
  have hain:ainC.length=Ty.phiVarsE:=by simp [ainC]; rfl
  have hown:ownC.length=Ty.phiVarsE:=by simp [ownC]; rfl
  have hhar:=node6E_har B.Ti hok hS.tyLay L (pubCOf B.Ti.lay) ainC yInC ownC ownYC hain hown gateC hg
    (c:=ctxOf B.Ti.Q)
  rw [eo] at hhar
  obtain ⟨hT,hSp,hK,-,hTy⟩:=hhar ⟨nK,0⟩ hN6.1 hN6.2
  have hz:M.k zC=0:=by
    show (B.Ti.lay.cst? zC).getD _=0
    simp [Lvm.Typed.Lay.cst?,hS.node.cst]
  have hTyIn:=Hdr.tyIn_hdr B.Ti linked hdr.1 prefixCells hz
  have hprom:=Hdr.promise_pub (hS.node.pub:PubCells B.Ti) L x p hx hacc
  have hY:=Hdr.typedRun_hdr hTyIn (hTy hprom)
  have hCC:=(famQ6_parts hOk).2.2.2.2
  unfold ccGo at hCC
  obtain ⟨hP1,hP2⟩:=Dep.ok_bind' hCC
  obtain ⟨hz2,hone2,htv⟩:=hs_ccPre (c:=ctxOf B.Ti.Q) (M:=M) _ _ hP1.1
  refine dec_fin cwSize memoryView work (lanesOf_inpReal _ B.Ti.lay _ _ _) hL hT hSp hK hY hP2 hg
    (fun ot os hot hos ↦ hsh_real hshape hot hos) (fun oy hoy ↦ by subst hoy; exact hty_real B.Ti _)
    (fun c0 hc0' ot os lk oy hot hos hlk hoy ↦ ?_) (fun c0 hc0' ot os lk oy hot hos hlk hoy rp ↦ ?_)
  · subst hoy
    exact vals_real hshape hz2 htv (claim0At_layered cwSize memoryView work c0 hc0').v (Hdr.rootLanes_hdr linked prefixCells) hot hos hlk
  · subst hoy
    have hsh:=hsh_real hshape hot hos
    exact claimsAt_real hok hS.tyLay hS.node.regCom hS.node.regKs hz2 hone2 hshape.ry
      (claim0At_layered cwSize memoryView work c0 hc0').w hot hos hlk hsh.1 hsh.2 rp
end Lvm6.Node.Fin
end

-- Lvm6NodeFinal.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Asm
open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6)
open Lvm6.Node.Dep
open Lvm6.Node.Ti (tyBaseOf tiOfL tiOf6)
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 inst6 phasesV)
open LeanVM.Parameters
section Deployed
variable (lay:Lay) (P:Lvm6.V.PT) (h:staticOk6 (tyBaseOf lay P)=true)
include h
theorem decAt_io (x:Hdr) (q:Stack) (hb:x.b=1) (hx:x.accIn.1.length=Ty.phiVarsE)
    (hr:restIO (tyBaseOf lay P) h x q):DecAt (phasesV (inst6 (tyBaseOf lay P) h)) (tyBaseOf lay P) x q:=by
  have hS:=staticOk6_ok h
  have hok:(tiOfL lay).Ok:=⟨hS.lay,hS.one⟩
  have hA:=hS.asm
  have hg:TGoodE (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q):=hr.2.1
  have hrow : ∀ blk∈(tiOfL lay).lay.aux,∀ r∈blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zX L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hblk
  have hrd:=readdOk6 lay P h hA _ q hg
  have hQ:(tiOfL lay).Q=progQ6 (tiOfL lay).lay:=rfl
  have hQ':(tiOfL lay).Q=Lvm.VF.toProgramF nK 0 (famQ6 (tiOfL lay).lay):=hQ
  have hOk:=segs_of_tgoodE (famQ6 (tiOfL lay).lay) nK 0 (tiOfL lay) L6 _ (toPair q) hQ'
    hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg
  set M:=memTi (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) with hMdef
  have hfl:M.k (pbC + 1)=1:=flag_cell hS.node.pub L6 x (toPair q) hb
  have hgate:gateC.val M=1:=by
    show FE.ofK (M.k (pbC + 1))=1
    rw [hfl]
    rfl
  have hks:=sigKS_of_alias hr.1.1 hr.1.2 (ksAlias6 h (pwOf (tiOfL lay) (hdrBytes x)) q)
  have hin:QIn6 physicalPlan opensP17 lay6 (wsOf M) M:=by
    refine ⟨hfl,fun j hj ↦ (laneK_wsOf M hj).symm,?_,?_⟩
    · rw [table_kept]
      exact fun _ hx ↦ qlt_of_cst hS.node.cst _ hx
    · intro k hk j hj z hz
      rw [posBits_same hk hj]
      exact posBits6_of hS.node.bits hrow k hk j hj z hz
  exact Fin.dec_of_node_deployed h rfl hOk hin (wsOf_length M) (ginj6 hA) (le_max_left _ _) (le_max_right _ _)
    pow_inj1024 hfl hks.1 (sigBits6P hS.node.bits hrow) hfl hks.2 (sigBitsC6P hS.node.bits hrow)
    (projectedLinks6P hS.node.bits hrow)
    (powRowsHold_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hS.node.pow)
    hx hr.2.2 (Fin.outShape_n6 hOk hgate)
theorem decAt_deployed (x:Hdr) (q:Stack) (hb:x.b=1) (hx:x.accIn.1.length=Ty.phiVarsE)
    (hr:rest6 (tyBaseOf lay P) h x q):DecAt (phasesV (inst6 (tyBaseOf lay P) h)) (tyBaseOf lay P) x q :=
  decAt_io lay P h x q hb hx (restIO_of_rest hr)
theorem node6V_final :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 (tyBaseOf lay P) h))) (rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS:=by
  have H:=node6V_Q (phasesV (inst6 (tyBaseOf lay P) h)) (fun x q ↦ HdrWF P17 x∧rest6 (tyBaseOf lay P) h x q)
    trOfS σOfS σlOfS fun x q hb ht hr ↦ nodeFacts6_static lay P h _ x q hb ht hr.2
      (decAt_deployed lay P h x q hb (hr.1.pt_len.trans (cdConsts_P17.1:P17.phiVars=Ty.phiVarsE)) hr.2)
  intro vk c x q hwf hok hvk hg
  exact H vk c x q hwf hok hvk ⟨hg.1,hwf,hg.2⟩
end Deployed
theorem node6V_tiOf6 (P:Lvm6.V.PT) (h:staticOk6 (tiOf6 P)=true) :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 (tiOf6 P) h))) (rest6 (tiOf6 P) h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_final Lvm6.Node.LayQ.layQ6 P h
theorem node6V_final_fallback (lay:Lvm.Typed.Lay) (P:Lvm6.V.PT) (h:staticOk6 (tyBaseOf lay P)=true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 (tyBaseOf lay P) h))) (rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS:=by
  have H:=node6V_Q_fallback (phasesV (inst6 (tyBaseOf lay P) h))
    (fun x q ↦ HdrWF P17 x∧rest6 (tyBaseOf lay P) h x q) trOfS σOfS σlOfS
    fun x q hb ht hr ↦ nodeFacts6_static lay P h _ x q hb ht hr.2
      (decAt_deployed lay P h x q hb (hr.1.pt_len.trans (cdConsts_P17.1:P17.phiVars=Ty.phiVarsE)) hr.2)
  intro vk c x q hwf hok hvk hg
  exact H vk c x q hwf hok hvk ⟨hg.1,hwf,hg.2⟩
theorem node6V_tiOf6_fallback (P:Lvm6.V.PT) (h:staticOk6 (tiOf6 P)=true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 (tiOf6 P) h))) (rest6 (tiOf6 P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_final_fallback Lvm6.Node.LayQ.layQ6 P h
end Lvm6.Node.Asm
end
