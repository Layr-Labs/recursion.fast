-- H19 port of #140 G3R24NodeHar
import R15CC
import G3PTree
import Lvm6NodeFinS
import Lvm6NodeBuildF

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.R14

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.BF Lvm6.QK Lvm6.QD Lvm6.Mb
open Lvm6.K (spCaller6)
open Lvm6.Ty (TInst6 typedProgE typedClaimsE phiVarsE PhiQE)
open R9T24

def node6EB24 (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) : BM NodeOut24 :=
  treeG24 .idRC false 17 (List.range 24) 18 aTree24 gate >>= fun t ↦
    spG6 13 aSp24 gate >>= fun s ↦
    ksLinkG6 13 10 lkB lkK1 lkK2 aLink24 gate >>= fun l ↦
      ty6 Ti pubC ain yIn own ownY aTy24 gate >>= fun y ↦ pure ⟨t, s, l, y⟩

theorem rep_node6EF24 (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (gate : Cell) :
    Rep (node6EF24 Ti pubC ain yIn own ownY gate) (node6EB24 Ti pubC ain yIn own ownY gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_spG6 _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_pure _

variable {c : Ctx} {M : Mem}

theorem node6EB24_har (Ti : TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti) (L : Lvm.M3.Lay) (pubC : ℕ → Cell)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = phiVarsE)
    (hown : own.length = phiVarsE) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6EB24 Ti pubC ain yIn own ownY gate) fun o ↦
      Runs M (layItems (treeItems24 18) aTree24) (treeProg24 18) (TreeRep24 M o.tree) ∧
      Runs M (layItems (spItems 13) aSp24) (spCaller6 13) (SpRep M o.sp) ∧
      Runs M (layItems (linkItems 13) aLink24) (ksLinkProgE2 13 10 (rowsBK2 lkB lkK1 lkK2)) (LinkRep M o.link) ∧
      (accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aA aTy24) 2) ((o.ty.zero.rx ++ o.ty.wire.ry).map (ev2 M))
          (scal M (aA aTy24 + 20) (phiVarsE + 1)) (ev2 M (ld2 (aA aTy24 + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) ∧
      (PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems (tyItems ++ mbItems) aTy24)
          (typedProgE Ti L (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
          (fun out ↦ out = typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M))
            (o.ty.relay.rr.map (ev2 M)) (ev2 M o.ty.relay.vR)
              ((mbClaimsG L.nuMain Ti.mbT (busOf M o.ty.mb)).map (·.onStack))))) := by
  unfold node6EB24
  refine hsA_bind ((har_iff _ _ _ _ _).1
    (treeHar24 .idRC (by decide) false 18 (by decide) aTree24 gate) c M hg) fun t ht ↦ ?_
  refine hsA_bind (spHar 13 (by norm_num) aSp24 gate c M hg) fun s hs ↦ ?_
  refine hsA_bind (linkHar 13 10 lkB lkK1 lkK2 (by decide) (by decide) (by decide) aLink24 gate c M hg)
    fun l hl ↦ ?_
  refine hsA_bind (ty6_har Ti hok hlay L pubC ain yIn own ownY hain hown aTy24 gate hg) fun y hy ↦ ?_
  exact hsA_pure ⟨ht, hs, hl, hy⟩

theorem hs_ccPre24 (o : NodeOut24) : Hs c M (ccPre24 o) fun pr ↦ ev2 M pr.1 = 0 ∧ ev2 M pr.2.1 = 1 ∧
    pr.2.2.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.hd.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.hd.δ.getD m pr.1.re, pr.1.re⟩ +
        ev2 M (o.tree.hd.dd.getD m pr.1) := by
  unfold ccPre24
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (QC.hs_eqAtG hz (ev2_one' hone) o.tree.hd.ρ 0) fun e he ↦
      hs_bind (QC.hs_mapB_eq (g := fun m ↦ E2V.eqAtF (o.tree.hd.ρ.map (ev2 M)) 0 *
          ev2 M ⟨o.tree.hd.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.hd.dd.getD m z)) (List.range 4)
        fun m _ ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ ?_) fun tv htv ↦
        hs_pure ⟨QC.ev2_of_zero hz, ev2_one' hone, htv⟩
  rw [ev2_mul hr, he]


#print axioms rep_node6EF24
#print axioms node6EB24_har
#print axioms hs_ccPre24
end Lvm6.Node.R14
