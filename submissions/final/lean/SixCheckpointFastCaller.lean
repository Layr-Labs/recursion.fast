import SixCheckpointFastLayers
import SixCheckpointSponge
import SixCheckpointFastSlot
import SixCheckpointTyped
import Lvm6VTwBTy
import Lvm6VTwBFast

section
-- SixCheckpointFastExit
set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Finset

structure ExitF where
  claim : LClaim
  wirePoint : List FE2
  wireValue : FE2
  leafPoint : List FE2
  leafValue : FE2

def ExitF.dec (s : ExitF) : LayerExit :=
  ⟨s.claim.dec, s.wirePoint.map FE2.toE2, s.wireValue.toE2, s.leafPoint.map FE2.toE2, s.leafValue.toE2⟩

def fastThird (h : ℕ) (cl : LClaim) (carry wireMul treeMul : FE2) (root pre : List FE2) : VF ExitF :=
  VF.bind (fE2Sample gC1) fun j =>
  VF.bind (fPackRoundsN gC3 cl.point (cl.value + iotaGB h 3 cl.point cl.W.rc + j * carry)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 2 none)) fun fst =>
  VF.bind (fTreeLast (j * treeMul) root (pre ++ fst.1) fst.2) fun leaf =>
  VF.bind (fSumcheckB gC3 leaf.1 4 (List.replicate 6 none)) fun mid =>
  VF.bind fReadF fun w =>
  VF.bind (fSumcheckB gC3 (mid.2 + j * wireMul * w) 4 (List.replicate 1 none)) fun last =>
  let p := fst.1 ++ mid.1 ++ last.1
  VF.bind (exitTail cl.W vp.2 (p,last.2)) fun tail =>
    VF.pure ⟨tail, fst.1 ++ mid.1, w, leaf.2.1, leaf.2.2⟩

theorem thirdTwin (h : ℕ) (cl : LClaim) (carry wireMul treeMul : FE2) (root pre : List FE2) :
    TwinP (fun out => out.wirePoint.length = 8) ExitF.dec
      (layerThree h cl.dec carry.toE2 wireMul.toE2 treeMul.toE2 (root.map FE2.toE2) (pre.map FE2.toE2))
      (fastThird h cl carry wireMul treeMul root pre) := by
  unfold layerThree fastThird
  simp only [exitTail_eq, fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun j => tw_bindG (tw_packRoundsNE gC3 cl.point _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 2 vp.1) fun fst hf => ?_
  · rw [toE2_add', toE2_mul', ← iotaVal]
  refine tw_bindG (tw_treeLast (j * treeMul) root (pre ++ fst.1) fst.2 _ _ _ _ ?_ rfl ?_ rfl) fun leaf =>
    twP_bind (tw_sumcheckPlainL gC3 4 6 leaf.1) fun mid hm =>
    tw_bindG tw_e2Read fun w =>
    twP_bind (tw_sumcheckPlainLE gC3 4 1 (mid.2 + j * wireMul * w) _ ?_) fun last hl => ?_
  · rw [toE2_mul']
  · simp only [scD, List.map_append]
  · simp only [scD, toE2_add', toE2_mul']
  let p := fst.1 ++ mid.1 ++ last.1
  have hp : p.length = 9 := by simp [p, hf, hm, hl]
  have hpt : (scD fst).1 ++ (scD mid).1 ++ (scD last).1 = p.map FE2.toE2 := by simp [p, scD]
  rw [hpt]
  refine tw_bindG (tw_layerTailMulti5 _ _ (fun k hk => wt5_dot cl p hp hk) vp.2 (p,last.2) hp) fun tail =>
    twP_pure ?_ ?_
  · simp only [ExitF.dec, scD, aeD, List.map_append]
  · show (fst.1 ++ mid.1).length = 8
    rw [List.length_append, hf, hm]

structure AccOutF where
  lam : FE2
  hosts : List FE2
  pt : List FE2
  zs : List FE2
  leafV : FE2

def AccOutF.dec (o : AccOutF) : AccOut :=
  ⟨o.lam.toE2, o.hosts.map FE2.toE2, o.pt.map FE2.toE2, o.zs.map FE2.toE2, o.leafV.toE2⟩

abbrev LayersF := LClaim × RideOutF × AccOutF
def layersDec (r : LayersF) := (r.1.dec,r.2.1.dec,r.2.2.dec)

def fastLayers (phiF : List FE2 → FE2) (h : ℕ) (rx ry : List FE2) (cl : LClaim) (yA yB : FE2) : VF LayersF :=
  VF.bind (fLayersMultiA phiF h rx ry cl yA yB) fun prior =>
  let (priorCl, (x, gamma, wireY), carry, wireMul, (treeMul, root, pre), (lam, hosts, pt)) := prior
  VF.bind (fastThird h priorCl carry wireMul treeMul root pre) fun e =>
    VF.pure (e.claim, ⟨x,gamma,wireY ++ e.wirePoint,e.wireValue⟩, ⟨lam,hosts,pt,e.leafPoint,e.leafValue⟩)

theorem layersTwin (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, (phiF p).toE2 = phi (p.map FE2.toE2)) (h : ℕ) (rx ry : List FE2) (hry : ry.length = 3)
    (cl : LClaim) (yA yB : FE2) : TwinP (fun r => r.2.1.ry.length = 21) layersDec
      (layers phi h (rx.map FE2.toE2) (ry.map FE2.toE2) cl.dec yA.toE2 yB.toE2)
      (fastLayers phiF h rx ry cl yA yB) := by
  unfold layers fastLayers
  refine twP_bind (tw_layers6MultiA phi phiF hphi h rx ry hry cl yA yB) fun prior hp => ?_
  rcases prior with ⟨c,⟨x,g,y⟩,carry,m,⟨tm,root,pre⟩,lam,hosts,pt⟩
  refine twP_bind (thirdTwin h c carry m tm root pre) fun e he => twP_pure ?_ ?_
  · simp only [ExitF.dec,AccOutF.dec,RideOutF.dec,layersDec,lAD,restAD,a3D,List.map_append]
  · show (y ++ e.wirePoint).length = 21
    exact (List.length_append).trans (congrArg₂ Nat.add hp he)

end Lvm6.KBB.Six.Fast

end

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty
open Lvm.Typed (xVars yVars)

structure CoreF where
  head : HeadOutF
  slot : SlotClaimF
  wire : RideOutF
  acc : AccOutF

def CoreF.dec (p : CoreF) : CoreOut :=
  ((p.head.dec, ⟨p.slot.dec.a,p.slot.dec.rs,p.slot.dec.w,p.slot.dec.v⟩),p.wire.dec,p.acc.dec)

def fastCore (phiF : List FE2 → FE2) (h : ℕ) (r sl : List FE2) (yA yB : FE2) : VF CoreF :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun c =>
  VF.bind (fastLayers phiF h rx ry (VBMulti.fFirstMultiB r (sl.take 3) rx ry c) yA yB) fun out =>
    let k := toKFB out.1
    VF.pure ⟨⟨sl,c,out.1,[],c⟩,⟨k.point.take h,k.point.drop h,k.weights,k.value⟩,out.2.1,out.2.2⟩

theorem firstSix (r s rx ry : List FE2) (c : FE2) :
    (VBMulti.fFirstMultiB r s rx ry c).dec = firstClaimB (r.map FE2.toE2) (s.map FE2.toE2)
      (rx.map FE2.toE2) (ry.map FE2.toE2) [] c.toE2 := by
  rw [VBMulti.fFirstMultiB_eq]
  simp only [VBMulti.fFirstMulti,LClaim.dec,WRep.dec,firstClaimB,firstWArrXY_dec,List.getD_nil,
    mul_zero,add_zero,List.map_append,List.map_nil]
  rfl

theorem coreTwin (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, (phiF p).toE2 = phi (p.map FE2.toE2)) (h : ℕ) (r sl : List FE2) (hsl : sl.length = 9)
    (yA yB : FE2) : TwinP (fun p => p.wire.ry.length = 21) CoreF.dec
      (core phi h (r.map FE2.toE2) (sl.map FE2.toE2) yA.toE2 yB.toE2)
      (fastCore phiF h r sl yA yB) := by
  unfold core fastCore
  refine tw_bindG tw_e2Read fun c => ?_
  have hry : (sl.drop 6).length = 3 := by simp [hsl]
  simp only [← List.map_take, ← List.map_drop, ← firstSix]
  refine twP_bind (layersTwin phi phiF hphi h _ _ hry _ yA yB) fun out hw => twP_pure ?_ hw
  have eq := congrArg (fun z : KClaim E2 => z.weights) (toKF_dec out.1)
  simp only [CoreF.dec,layersDec,HeadOutF.dec,SlotClaimF.dec,toKFB_eq,List.map_take,List.map_drop,List.map_nil]
  exact congrArg (fun v => (((⟨sl.map FE2.toE2,c.toE2,out.1.dec,[],c.toE2⟩ : Lvm6.K.HeadOut),
    (⟨out.1.dec.point.take h,out.1.dec.point.drop h,v,out.1.dec.value⟩ : EndOut)),out.2.1.dec,out.2.2.dec)) eq

def phiPermF (ev : List FE2 → FE2) (p : List FE2) := ev (accPermInv.map fun i => p.getD i 0)
theorem phiPermF_dec {Ti : TInst6} (ev : List FE2 → FE2) (ht : PhiOk ev Ti.Q Ti.lay) (p : List FE2) :
    (phiPermF ev p).toE2 = phiAcc Ti (p.map FE2.toE2) := by
  have e : unpermAcc (p.map FE2.toE2) = (accPermInv.map fun i => p.getD i 0).map FE2.toE2 := by
    simp only [unpermAcc,List.map_map,Function.comp_def,toE2_getD]
  rw [phiAcc, e, PhiQE, map_tofE2_toE2, phiPermF, ht]

def fastCaller (phiF : List FE2 → FE2) (h : ℕ) (yA yB : FE2) : VF (List FE2 × List FE2 × CoreF) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fastCore phiF h r sl yA yB) fun o => VF.pure (r,sl.drop 3,o)

def fullCallerDec (o : List FE2 × List FE2 × CoreF) : SpOut × RideOut × AccOut :=
  ((o.1.map FE2.toE2,o.2.1.map FE2.toE2,o.2.2.dec.1),o.2.2.dec.2)

theorem callerTwin (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, (phiF p).toE2 = phi (p.map FE2.toE2)) (h : ℕ) (yA yB : FE2) :
    TwinP (fun o => o.2.2.wire.ry.length = 21) fullCallerDec
      (caller phi h yA.toE2 yB.toE2) (fastCaller phiF h yA yB) := by
  unfold caller fastCaller
  exact tw_bindG (tw_e2Samples _ _) fun r => twP_bind (tw_gPointL _ _) fun sl hsl =>
    twP_bind (coreTwin phi phiF hphi h r sl hsl yA yB) fun o hlen =>
      twP_pure (by simp only [fullCallerDec,List.map_drop]) hlen

structure SpongeF where
  caller : List FE2 × List FE2 × CoreF
  link : List FE2

def SpongeF.dec (o : SpongeF) : SpongeOut :=
  ⟨(fullCallerDec o.caller).1,o.caller.2.2.wire.dec,o.caller.2.2.acc.dec,o.link.map FE2.toE2⟩

def fastSponge (ev : List FE2 → FE2) (yA yB : FE2) : VF SpongeF :=
  VF.bind (fastCaller (phiPermF ev) 13 yA yB) fun r =>
  VF.bind (fE2Samples gC1 18) fun k => VF.pure ⟨r,k⟩

theorem spongeTwin (Ti : TInst6) (ev : List FE2 → FE2) (ht : PhiOk ev Ti.Q Ti.lay) (yA yB : FE2) :
    TwinP (fun o => o.caller.2.2.wire.ry.length = 21) SpongeF.dec
      (sponge Ti yA.toE2 yB.toE2) (fastSponge ev yA yB) := by
  unfold sponge fastSponge
  exact twP_bind (callerTwin _ _ (phiPermF_dec ev ht) _ _ _) fun o hlen =>
    tw_bindG (tw_e2Samples _ _) fun k => twP_pure rfl hlen

end Lvm6.KBB.Six.Fast
