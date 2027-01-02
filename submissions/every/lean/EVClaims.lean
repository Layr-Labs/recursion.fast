import EVLanes

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps

theorem claimsAt_ev {M : Mem} {o : Lvm6.QR.EV.RideOutEV} {Ti : Ty.TInst6}
    {z one : C2} {tv : List C2} {x : Hdr} {c0 : StackClaim6}
    {r : StackClaim6 × List StackClaim6}
    (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hcom : QC.RegAff Ti .com Ti.comW (Dep.regsOf Ti.lay .com))
    (hks : QC.RegAff Ti .ks Ti.ksW (Dep.regsOf Ti.lay .ks))
    (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (hsh : OutShapeEV o) (h0 : Claim0AtEV M c0)
    (hmid : MiddleRep M Ti x o r) (vF vB : C2) :
    List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G)
      (Dep.claimGsEV (Dep.inpReal (outOfRideEV o) Ti.lay z one tv)
        (frob6Cells (laneAt geo2 i2R) vF vB))
      (placeCFrob r.1 (c0 :: r.2)) := by
  obtain ⟨⟨ot, d⟩, ⟨hT, hR, -⟩, hr1, hr2⟩ := hmid
  subst hR
  set I := Dep.inpReal (outOfRideEV o) Ti.lay z one tv
  set fp := frob6Cells (laneAt geo2 i2R) vF vB
  obtain ⟨-, hρ, -, -, hpT, hsT, -⟩ := hT
  obtain ⟨⟨bs, bg, hfsf, hfσ, hwsf, hwσ⟩, -, -⟩ := hlay
  have hsfB : Dep.sflatBgOf Ti.lay = bs := by simp [Dep.sflatBgOf, hfsf]
  have hσb : Dep.sigBgOf Ti.lay = bg := by simp [Dep.sigBgOf, hfσ]
  have hlog : ∀ s, ∀ p ∈ Dep.regsOf Ti.lay s, p.1.log ≤ (o.d.ry.map (ev2 M)).length := by
    intro s p hp
    obtain ⟨rr, hr', rfl⟩ := List.mem_map.mp hp
    rw [List.length_map, hsh.ry]
    exact QD.ok_log hok rr (List.mem_filter.mp hr').1
  have hc0w : QC.ClaimAt (· = M) c0 (QC.eqClaimG Dep.inpD.z0) := by
    intro c' M' hP X gate _
    rw [hP]
    exact hsA_of_hs (hs_mono (QC.hs_eqClaimG Dep.inpD.z0 X gate) fun rr hrr => by rw [hrr, h0.w])
  have hSX : I.spX.map (ev2 M) = (spBitClaim (Lvm6.QR.RStV M o.d)).pt := by
    show (o.d.enPt ++ QC.bitC z one 2 2).map (ev2 M) = o.d.enPt.map (ev2 M) ++ E2V.bitsF 2 2
    rw [List.map_append, QC.bitC_map hz hone]
  have hSVS : I.svS.map (ev2 M) = (spBitClaim (Lvm6.QR.RStV M o.d)).om := by
    show (o.d.enS.take 64).map (ev2 M) = (o.d.enS.map (ev2 M)).take 64
    rw [List.map_take]
  have hrl_len : ((List.range 6).map fun i => (ev2 M (ld2 (frobStartEV + 10 + 12 * i)),
      ev2 M (ld2 (frobStartEV + 13 + 12 * i)))).length = 6 := by simp
  have hfp_frob : QC.ClaimAt (· = M) r.1
      (frobClaimG I.treeX I.svT I.spX I.svS fp.mu (fp.rls.map Prod.snd)) := by
    rw [hr1]
    refine frobClaim_ok (· = M) I.treeX I.svT I.spX I.svS fp.mu (fp.rls.map Prod.snd)
      (by simp [fp, frob6Cells])
      (treeBitClaim ot).pt (treeBitClaim ot).om (spBitClaim (Lvm6.QR.RStV M o.d)).pt
      (spBitClaim (Lvm6.QR.RStV M o.d)).om (treeBitClaim ot).v (spBitClaim (Lvm6.QR.RStV M o.d)).v
      (ev2 M (ld2 (frobStartEV + 1)))
      ((List.range 6).map fun i => (ev2 M (ld2 (frobStartEV + 10 + 12 * i)),
        ev2 M (ld2 (frobStartEV + 13 + 12 * i)))) hrl_len fun M' hM' => ?_
    subst hM'
    refine ⟨hpT, hsT, hSX, hSVS, by rw [inpD_lanes_ev.2.2.2.2]; rfl, ?_⟩
    simp only [fp, frob6Cells, inpD_lanes_ev.2.2.2.2, List.map_map]; rfl
  rw [placeCFrob, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, hr2]
  simp only [Dep.claimGsEV, spClaimsEV, SP.spS, Ty.claimsOnStack, Ty.typedClaimsE,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
  refine .cons hc0w (.cons hfp_frob (forall₂_app (tree_ok_ev x.h hρ)
    (.cons ?_ (forall₂_app (forall₂_map_map _ _ _ fun l _ => ?_)
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))))))
  · exact QC.cOut_ok (· = M) (Lvm6.K.RideP.spOutOf (Lvm6.QR.RStV M o.d)) _ (fun _ hM => by
      rw [hM]; show (o.d.r ++ o.d.ϱm).map (ev2 M) = _; rw [List.map_append]; rfl)
  · exact QC.cTied_ok (· = M) (Lvm6.K.RideP.spOutOf (Lvm6.QR.RStV M o.d)) l _ (fun _ hM => by
      rw [hM]; rfl)
  · exact QC.cY_ok (· = M) (Lvm6.K.RideP.linkOf (Lvm6.QR.RStV M o.d)) _ _ (fun _ hM => by
      rw [hM]; exact ⟨by show (o.d.kchal.drop 12).map (ev2 M) = _; rw [List.map_drop]; rfl, rfl⟩)
  · exact QC.cIn_ok (· = M) (Lvm6.K.RideP.linkOf (Lvm6.QR.RStV M o.d)) _ _ (fun _ hM => by
      rw [hM]; exact ⟨by show (o.d.kchal.drop 12).map (ev2 M) = _; rw [List.map_drop]; rfl, rfl⟩)
  · exact QC.cM_ok (· = M) (Lvm6.K.RideP.linkOf (Lvm6.QR.RStV M o.d)) _ _ (fun _ hM => by
      rw [hM]; exact ⟨by show (o.d.kchal.drop 12).map (ev2 M) = _; rw [List.map_drop]; rfl, rfl⟩)
  · exact QC.cX_ok (· = M) (Lvm6.K.RideP.linkOf (Lvm6.QR.RStV M o.d)) _ _ (fun _ hM => by
      rw [hM]; exact ⟨by show (o.d.kchal.drop 12).map (ev2 M) = _; rw [List.map_drop]; rfl,
        by show (o.d.lpt.take 10).map (ev2 M) = _; rw [List.map_take]; rfl⟩)
  · have hg := QC.sflatClaim_ok (· = M) Ti hok bs hfsf hwsf I.rY
      (o.d.ry.map (ev2 M)) ((o.d.rv.map (ev2 M)).getD 1 0)
      (by rw [List.length_map, hsh.ry]; decide) (fun _ hM => by rw [hM]; rfl)
    rw [← hsfB] at hg; exact hg
  · have hg := QC.sigClaim_ok (· = M) Ti hok bg hfσ hwσ I.rY
      (o.d.ry.map (ev2 M)) ((o.d.rv.map (ev2 M)).getD 2 0)
      (by rw [List.length_map, hsh.ry]; decide) (fun _ hM => by rw [hM]; rfl)
    rw [← hσb] at hg; exact hg
  · exact QC.regClaim_ok (· = M) Ti .com Ti.comW _ hcom I.rY
      (o.d.ry.map (ev2 M)) ((o.d.rv.map (ev2 M)).getD 0 0) (hlog .com) (fun _ hM => by rw [hM]; rfl)
  · exact QC.regClaim_ok (· = M) Ti .ks Ti.ksW _ hks I.rY
      (o.d.ry.map (ev2 M)) ((o.d.rv.map (ev2 M)).getD 3 0) (hlog .ks) (fun _ hM => by rw [hM]; rfl)


end Lvm6.Node2.EV.CCHar
