-- H19 sparse CC port of #140 Lvm6QCVals, Lvm6QCFinV, Lvm6NodeBuildF and G3R24CC.
import R15Values
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm.Typed
open Lvm6.QC Lvm6.BF Lvm6.Node.Dep
variable {c : Ctx} {M : Mem}

def levCall24 (I : Inp) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lp14 j
  levelGenW q.ℓ q.ko q.t (posGen (bOf14 B j) q.h q.c q.kq q.t) (valsGenW14 (j == 0) q.h q.ℓ (q.ko + 1)) 10 q.ℓ
    (P17T24.lvl j) (wdOf14 j) (P17T24.lvl (j + 1)).lv (I.aL j) gate

theorem rep_levCall24 (I : Inp) (B j : ℕ) (gate : Cell) : Rep (levCallF24 I B j gate) (levCall24 I B j gate) := by
  unfold levCallF24 levCall24
  try dsimp only
  exact rep_levelGenW _ _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ _ ↦ rep_valsGenW14 _ _ _ _ _ _ _ _ _)
    _ _ _ _ _ _ _

def ccGI24 (I : Inp) (B : ℕ) (gate : Cell) : BM Unit :=
  ringPhaseGen24 I.svT I.svS I.vs I.aRing >>= fun rp ↦
  levCall24 I B 0 gate >>= fun l0 ↦ levCall24 I B 1 gate >>= fun l1 ↦ levCall24 I B 2 gate >>= fun l2 ↦
  (claimGlueG rp.val l0.1 l0.2.1) >>= fun s1 ↦ (claimGlueG s1 l1.1 l1.2.1) >>= fun s2 ↦
  (claimGlueG s2 l2.1 l2.2.1) >>= fun s3 ↦
  let w0 := wBatchG (claimGs24 I rp) rp.lam
  let w3 := glueGW (glueGW (glueGW w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2) l2.1 l2.2.1 l2.2.2
  finGen 36 31 (posGen (bOf14 B 3) 13 9 3 31) (fun rc ↦ fvGen 13 4 5 rc) (fpGen 5 4) w3 10 2 5 4
    (P17T24.lvl 3) 32 (I.aL 3) s3 gate >>= fun _ ↦ pure ()

theorem rep_ccGIF24 (I : Inp) (B : ℕ) (gate : Cell) : Rep (ccGIF24 I B gate) (ccGI24 I B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_levCall24 _ _ _ _) fun _ ↦ rep_bind (rep_levCall24 _ _ _ _) fun _ ↦
    rep_bind (rep_levCall24 _ _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_finGen _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ ↦ rep_fvGen _ _ _ _ _ _ _)
      (fun _ _ _ ↦ rep_fpGen _ _ _ _ _)
      (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_wBatchG _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _)
      _ _ _ _ _ _ _ _ _) fun _ ↦ rep_pure _

def ccGo24 (o : NodeOut24) (lay : Lay) (tabs : List Lvm.M3.Tab) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre24 o >>= fun pr ↦
  Lvm6.Node.MbC.mbPreG tabs o.ty.mb.alphas o.ty.mb.beta o.ty.mb.point o.ty.mb.values gate >>= fun mo ↦
    ccGI24 (inpReal24 o lay pr.1 pr.2.1 pr.2.2 mo) B gate

theorem rep_ccGoF24 (o : NodeOut24) (lay : Lay) (tabs : List Lvm.M3.Tab) (B : ℕ) (gate : Cell) :
    Rep (ccGoF24 o lay tabs B gate) (ccGo24 o lay tabs B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGIF24 _ _ _

theorem claimGs24_length (I : Inp) (rp : RingPhC) : (claimGs24 I rp).length = 52 := by
  simp [claimGs24, treeClaimGs24]


#print axioms rep_levCall24
#print axioms rep_ccGIF24
#print axioms rep_ccGoF24
#print axioms claimGs24_length
end Lvm6.Node.R14
