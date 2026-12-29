import Lvm6NodeFacts
import Lvm6NodeSignedSlots
import SmallCapsSignedChild
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.Node.Split
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters
theorem childOk_of_nodeFacts6 {Φ:Phases} {trOf:Stack→Trace} {σOf σlOf:Stack→Sig}
    {x:Hdr} {q:Stack} (h:NodeFacts6 Φ trOf σOf σlOf x q) :
    (∃ ws,trOf q=physicalTrace ws∧LayerChildOk Φ x.vk x.c' ws (σOf q)) ∧
      SigOk x.vk (traceDigest []) (σlOf q)=true:=by
  obtain ⟨Ti,L,pw,p,ws,N,B,ks,Yl,Mx,X,hQ,hwf,htw,hE3,hok,hrd,hg,hin,hwl,hinj,hN,hNs,
    hinj',hfl,hks,hbits,hfl',hksL,hbitsL,hProj,hrows,hB,hout,hlink,hBL,hM,hmd,hdec,hvk,hcL,htr,hσ,
    hσl⟩:=h
  have hQ':Ti.Q=Lvm.VF.toProgramF nK 0 (famQ6 Ti.lay):=hQ
  have hOk:OkAt (ctxOf Ti.Q) (memTi Ti L pw p) (famQ6 Ti.lay) ⟨nK,0⟩ :=
    segs_of_tgoodE (famQ6 Ti.lay) nK 0 Ti L pw p hQ' hwf htw hE3 hok hrd hg
  have hl:=famQ6_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size:hashedLen6 P6≤8*ws.length:=by rw [rawStreamSize,hwl]; decide
  have physSize:hashedLen6 signedPlan≤8*ws.length:=by rwa [signedGeometry,← rawStreamSize]
  have hpow:=powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have geom:B=Lvm.KSponge.nBlk (hashedLen6 signedPlan):=by
    rwa [signedGeometry,← rawStreamSize]
  have hd:=signedChildDigest (I:=sigI) hl.1 (by simpa [wordsBytes_length] using physSize)
    hB hout hlink geom hM hmd
  have hs:=hl.2.2.1
  rw [hd,hvk,← hσ] at hs
  have hh:=hl.2.1
  rw [physicalPlan_eq,← physicalTrace,← signedChildHeader,hvk,hcL] at hh
  have hhLink:=hl.1.2.1
  rw [hcL] at hhLink
  have logical:LinkOk6 P6 x.c' (semanticTrace ws):=by
    simpa only [P6,planOf_P17_eq] using hhLink
  rw [hvk] at hdec
  refine ⟨⟨ws,htr,⟨physSize,logical,hh,signedPowOK physSize hpow,hdec,hs⟩⟩,?_⟩
  have hRight:=hl.2.2.2
  rw [hσl,← hvk]
  exact hRight
theorem node6V_Q (Φ:Phases) (rest:Hdr→Stack→Prop) (trOf:Stack→Trace) (σOf σlOf:Stack→Sig)
    (h : ∀ x q,x.b=1→TreeOk q x.h→ rest x q→NodeFacts6 Φ trOf σOf σlOf x q) :
    Stmt.node6V (fun _ => layeredVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf :=
  node6V_layered_of_child Φ rest trOf σOf σlOf fun x q hb ht hr ↦ childOk_of_nodeFacts6 (h x q hb ht hr)
theorem node6V_Q_fallback (Φ:Phases) (rest:Hdr→Stack→Prop) (trOf:Stack→Trace) (σOf σlOf:Stack→Sig)
    (h : ∀ x q,x.b=1→TreeOk q x.h→ rest x q→NodeFacts6 Φ trOf σOf σlOf x q) :
    Stmt.node6V (fun _ => fallbackVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf :=
  node6V_fallback_of_child Φ rest trOf σOf σlOf fun x q hb ht hr ↦ childOk_of_nodeFacts6 (h x q hb ht hr)
end Lvm6.Node.Dep
