import SixCheckpointFastLayers
import SixCheckpointSponge
import SixCheckpointFastSlot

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
