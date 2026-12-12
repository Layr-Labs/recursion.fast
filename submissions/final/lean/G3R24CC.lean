import G3R24NodeHar

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Lvm6.Node.T24

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6.QC Lvm6.BF Lvm6.Node.Dep

def levCall24 (I : Inp) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenW q.ℓ q.ko q.t (posGen (bOf B j) q.h q.c q.kq q.t) (valsGenW (j == 0) q.h q.ℓ (q.ko + 1)) 10 q.ℓ
    (P17T24.lvl j) (wdOf j) (P17T24.lvl (j + 1)).lv (I.aL j) gate

theorem rep_levCall24 (I : Inp) (B j : ℕ) (gate : Cell) : Rep (levCallF24 I B j gate) (levCall24 I B j gate) := by
  unfold levCallF24 levCall24
  try dsimp only
  exact rep_levelGenW _ _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ _ ↦ rep_valsGenW _ _ _ _ _ _ _ _ _)
    _ _ _ _ _ _ _

def ccGI24 (I : Inp) (B : ℕ) (gate : Cell) : BM Unit :=
  ringPhaseGen24 I.svT I.svS I.vs I.aRing >>= fun rp ↦
  levCall24 I B 0 gate >>= fun l0 ↦ levCall24 I B 1 gate >>= fun l1 ↦ levCall24 I B 2 gate >>= fun l2 ↦
  levCall24 I B 3 gate >>= fun l3 ↦
  claimGlueG rp.val l0.1 l0.2.1 >>= fun s1 ↦ claimGlueG s1 l1.1 l1.2.1 >>= fun s2 ↦
  claimGlueG s2 l2.1 l2.2.1 >>= fun s3 ↦ claimGlueG s3 l3.1 l3.2.1 >>= fun s4 ↦
  let w0 := wBatchG (claimGs24 I rp) rp.lam
  let w4 := glueGW (glueGW (glueGW (glueGW w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2) l2.1 l2.2.1 l2.2.2)
    l3.1 l3.2.1 l3.2.2
  finGen 8 29 (posGen (bOf B 4) 12 10 2 29) (fun rc ↦ fvGen 12 4 2 rc) (fpGen 2 4) w4 10 2 2 4
    (P17T24.lvl 4) 32 (I.aL 4) s4 gate >>= fun _ ↦ pure ()

theorem rep_ccGIF24 (I : Inp) (B : ℕ) (gate : Cell) : Rep (ccGIF24 I B gate) (ccGI24 I B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_levCall24 _ _ _ _) fun _ ↦ rep_bind (rep_levCall24 _ _ _ _) fun _ ↦
    rep_bind (rep_levCall24 _ _ _ _) fun _ ↦ rep_bind (rep_levCall24 _ _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_finGen _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ ↦ rep_fvGen _ _ _ _ _ _ _)
      (fun _ _ _ ↦ rep_fpGen _ _ _ _ _)
      (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦
        rep_glueGW (fun _ _ _ ↦ rep_wBatchG _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _)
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

end Lvm6.Node.T24
