import G3R24CC
import G3RTypedSpec
import Lvm6NodeFinC

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Fin
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeColsOut24 treeCols24)
open R9T24

variable {M : Mem}

def csOf24 (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) : List StackClaim6 :=
  placeRingOf 12 (ringOf (sl.getD 0 ⟨[], 0⟩) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)))
    (ringOf (sl.getD 1 ⟨[], 0⟩) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))) st

def ClaimsAt24 (I : Dep.Inp) (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) : Prop :=
  List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (claimGs24 I rp) (csOf24 M rp sl st) ∧
    Whir.MA 24 (fun x ↦ (Ring.batch (ev2 M rp.lam) (csOf24 M rp sl st)).1 (x.drop 6 ++ x.take 6))

theorem csOf24_eq (M : Mem) (rp : QC.RingPhC) (sa sb : SliceClaim) (c0 : StackClaim6) (t s : TreeOut)
    (ty : List StackClaim6) (ht : t.claims.length = 12) :
    csOf24 M rp [sa, sb] (stackedOf c0 t s ty) = c0 :: ringOf sa (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) ::
      (t.claims ++ ringOf sb (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M)) :: (s.claims ++ ty)) := by
  have e1 : (stackedOf c0 t s ty).take 1 = [c0] := rfl
  have e2 : ((stackedOf c0 t s ty).drop 1).take 12 = t.claims := by
    show (t.claims ++ (s.claims ++ ty)).take 12 = _
    exact List.take_left' ht
  have e3 : (stackedOf c0 t s ty).drop 13 = s.claims ++ ty := by
    show (t.claims ++ (s.claims ++ ty)).drop 12 = _
    exact List.drop_left' ht
  simp only [csOf24, placeRingOf, e1, e2, e3, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append,
    List.cons_append, List.nil_append, List.append_assoc]

theorem treeClaimGs24_ok {I : Dep.Inp} {ot : TreeOut24} (h : Digest)
    (eR : I.tRho.map (ev2 M) = ot.v.2.1) :
    List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (treeClaimGs24 I) (treeColsOut24 18 h ot).claims := by
  have e8 : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := List.range_add (n := 4) (m := 4)
  simp only [treeClaimGs24, treeColsOut24, treeCols24, e8, List.map_cons, List.map_append, List.map_map,
    List.cons_append, List.append_assoc]
  refine forall₂_app (forall₂_map_map _ _ _ fun m _ ↦ ?_)
    (forall₂_app (forall₂_map_map _ _ _ fun m _ ↦ ?_) (forall₂_map_map _ _ _ fun m _ ↦ ?_))
  · refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.v.2.1 (2 * m) 7 0 (fun _ hM ↦ by rw [hM]; exact eR)).congr
      fun X ↦ ?_
    show eqPt (ot.v.2.1 ++ E2V.bitsF (2 * m) 7) X = eqPt (ot.v.2.1 ++ 0 :: ([] ++ E2V.bitsF m 6)) X
    rw [show (7 : ℕ) = 6 + 1 from rfl, E2V.bitsF_two_mul, List.nil_append]
  · refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.v.2.1 (2 * (4 + m)) 7 0
      (fun _ hM ↦ by rw [hM]; exact eR)).congr fun X ↦ ?_
    show eqPt (ot.v.2.1 ++ E2V.bitsF (2 * (4 + m)) 7) X = eqPt (ot.v.2.1 ++ 0 :: ([] ++ E2V.bitsF (4 + m) 6)) X
    rw [show (7 : ℕ) = 6 + 1 from rfl, E2V.bitsF_two_mul, List.nil_append]
  · refine (QC.eqBitsClaim_ok (· = M) [] [] ((4 + m) * 2 ^ 18) 24 0 (fun _ _ ↦ rfl)).congr fun X ↦ ?_
    show eqPt ([] ++ E2V.bitsF ((4 + m) * 2 ^ 18) 24) X = eqPt (E2V.bitsF 0 18 ++ E2V.bitsF (4 + m) 6) X
    rw [List.nil_append, show (24 : ℕ) = 18 + 6 from rfl, bitsF_hi]

noncomputable abbrev tyClaims24 (Ti : Ty.TInst6) (L : Lvm.M3.Lay) (M : Mem) (o : NodeOut24) : Ty.OpenClaimsE :=
  Ty.typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M)) (o.ty.relay.rr.map (ev2 M))
    (ev2 M o.ty.relay.vR) ((Mb.mbClaimsG L.nuMain Ti.mbT (QD.busOf M o.ty.mb)).map (·.onStack))

theorem claimsAt_real24 {o : NodeOut24} {Ti : Ty.TInst6} {L : Lvm.M3.Lay} {z one : C2} {tv : List C2}
    {mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2} {h : Digest}
    {c0 : StackClaim6} {ot : TreeOut24} {os : K.SpOut} {lk : SP.LinkOut}
    (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hcom : QC.RegAff Ti .com Ti.comW (regsOf24 Ti.lay .com))
    (hks : QC.RegAff Ti .ks Ti.ksW (regsOf24 Ti.lay .ks))
    (hnu : L.nuMain = 24)
    (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (hmo : mo.1.map (QC.partsV M) = (List.range 3).map (Mb.mbPartsG (Ti.mbT)
      (Mb.busResG (Ti.mbT) (QD.busOf M o.ty.mb))))
    (hry : o.ty.wire.ry.length = Lvm.Typed.yVars) (h0 : ∀ X, eqPt (inpD24.z0.map (ev2 M)) X = c0.1 X)
    (hT : TreeRep24 M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk)
    (hpt : ot.en.pt.length = 18 + 6) (hps : os.2.2.2.pt.length = 13 + 6) (rp : QC.RingPhC) :
    ClaimsAt24 (inpReal24 o Ti.lay z one tv mo) M rp [(treeColsOut24 18 h ot).slices, (SP.spSP placement24 os lk).slices]
      (stackedOf c0 (treeColsOut24 18 h ot) (SP.spSP placement24 os lk) (Ty.claimsOnStackAt 14 (tyClaims24 Ti L M o))) := by
  -- the record's fields
  have eZ0 : (inpReal24 o Ti.lay z one tv mo).z0 = inpD24.z0 := by simp only [inpReal24]
  have eTX : (inpReal24 o Ti.lay z one tv mo).treeX = o.tree.en.2.1 := by simp only [inpReal24]
  have eTR : (inpReal24 o Ti.lay z one tv mo).tRho = o.tree.hd.ρ := by simp only [inpReal24]
  have eSX : (inpReal24 o Ti.lay z one tv mo).spX = o.sp.pt ++ QC.bitC z one 6 5 := by simp only [inpReal24]
  have eRS : (inpReal24 o Ti.lay z one tv mo).rS = o.sp.r := by simp only [inpReal24]
  have eRM : (inpReal24 o Ti.lay z one tv mo).rhoM = o.sp.ϱm := by simp only [inpReal24]
  have eRP : (inpReal24 o Ti.lay z one tv mo).rhoP = o.link.shift := by simp only [inpReal24]
  have eLL : (inpReal24 o Ti.lay z one tv mo).lamL = o.link.kchal.drop 13 := by simp only [inpReal24]
  have eRY : (inpReal24 o Ti.lay z one tv mo).rY = o.ty.wire.ry := by simp only [inpReal24]
  have eRR : (inpReal24 o Ti.lay z one tv mo).rrc = o.ty.relay.rr := by simp only [inpReal24]
  have eSB : (inpReal24 o Ti.lay z one tv mo).sigB = Dep.sigBgOf Ti.lay := by simp only [inpReal24]
  have eCQ : (inpReal24 o Ti.lay z one tv mo).comQs = QC.regQs (regsOf24 Ti.lay .com) := by
    simp only [inpReal24]
  have eKQ : (inpReal24 o Ti.lay z one tv mo).ksQs = QC.regQs (regsOf24 Ti.lay .ks) := by
    simp only [inpReal24]
  have eMB : (inpReal24 o Ti.lay z one tv mo).mbP = mo.1 := by simp only [inpReal24]
  -- the representations
  obtain ⟨⟨-, hρ, -⟩, -, -, hpT, -⟩ := hT
  obtain ⟨hr, -, hϱs, -, hpS, -⟩ := hS
  obtain ⟨hkc, hsft, -, -⟩ := hK
  obtain ⟨⟨bs, bg, -, hfσ, -, hwσ⟩, -, -⟩ := hlay
  have hσb : Dep.sigBgOf Ti.lay = bg := by simp [Dep.sigBgOf, hfσ]
  have hpt' : ot.en.pt.length = 24 := hpt
  have hps' : (SP.spSP placement24 os lk).slices.pt.length = 24 := by
    show (os.2.2.2.pt ++ E2V.bitsF 6 5).length = 24
    rw [List.length_append, hps, E2V.bitsF_length]
  have hlog : ∀ s, ∀ p ∈ regsOf24 Ti.lay s, p.1.log ≤ (o.ty.wire.ry.map (ev2 M)).length := by
    intro s p hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    rw [List.length_map, hry]
    exact QD.ok_log hok r (List.mem_filter.mp hr').1
  have hTX : (inpReal24 o Ti.lay z one tv mo).treeX.map (ev2 M) = ot.en.pt := by rw [eTX, hpT]
  have hc0w : QC.ClaimAt (· = M) c0 (QC.eqClaimG inpD24.z0) := by
    intro c' M' hP x gate _
    rw [hP]
    refine hsA_of_hs (hs_mono (QC.hs_eqClaimG inpD24.z0 x gate) fun r hr ↦ ?_)
    rw [hr, h0]
  have hcs := csOf24_eq M rp (treeColsOut24 18 h ot).slices (SP.spSP placement24 os lk).slices c0
    (treeColsOut24 18 h ot) (SP.spSP placement24 os lk)
    (Ty.claimsOnStackAt 14 (tyClaims24 Ti L M o)) (by simp [treeColsOut24, treeCols24])
  refine ⟨?_, ?_⟩
  · rw [hcs]
    simp only [claimGs24, SP.spSP, tyClaims24, Ty.claimsOnStackAt, Ty.typedClaimsE, Mb.mbClaimsG, List.map_cons,
      List.map_nil, List.map_map, List.cons_append, List.nil_append, List.append_assoc]
    refine .cons ?_ (.cons ?_ (forall₂_app (treeClaimGs24_ok h (by rw [eTR, hρ])) (.cons ?_ (.cons ?_ (forall₂_app (forall₂_map_map _ _ _ fun l _ ↦ ?_)
        (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
          (forall₂_map_map _ _ _ fun s hs ↦ ?_))))))))))))))
    -- claim 0
    · rw [eZ0]
      exact hc0w
    -- the tree's ring claim
    · have hR := QC.ringClaim_ok (· = M) 24 (inpReal24 o Ti.lay z one tv mo).treeX rp.ft rp.gt ot.en.pt
        (List.ofFn (treeColsOut24 18 h ot).slices.s) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hTX, rfl, rfl⟩)
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim ot.en.pt.length ot.en.pt _ [] _ _).1 X
      rw [hpt'] <;> rfl
    -- the sponge's ring claim
    · have hSX : (inpReal24 o Ti.lay z one tv mo).spX.map (ev2 M) = (SP.spSP placement24 os lk).slices.pt := by
        rw [eSX, List.map_append, hpS, QC.bitC_map hz hone] <;> rfl
      have hR := QC.ringClaim_ok (· = M) 24 (inpReal24 o Ti.lay z one tv mo).spX rp.fs rp.gs
        (SP.spSP placement24 os lk).slices.pt (List.ofFn (SP.spSP placement24 os lk).slices.s) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hSX, rfl, rfl⟩)
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim (SP.spSP placement24 os lk).slices.pt.length (SP.spSP placement24 os lk).slices.pt _ [] _ _).1 X
      rw [hps'] <;> rfl
    -- claim 16
    · exact QC.eqBitsClaim_ok (· = M) _ (os.1 ++ os.2.2.1.ϱm) 6 5 _ (fun _ hM ↦ by rw [hM]; rw [eRS, eRM, List.map_append, hr, hϱs])
    -- claims 17–41
    · exact QC.eqBitsClaim_ok (· = M) _ os.1 (15 * 32 + l) 11 _ (fun _ hM ↦ by rw [hM]; rw [eRS, hr])
    -- claims 42–45
    · exact cY24_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact cIn24_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cM_okG 24 18 14 7168 (by decide) (· = M) _ _ _ _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact cX24_ok (· = M) lk _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, List.map_take, hsft]⟩)
    -- claim 46
    · exact QC.relayClaim_okG 18 recOff24 (· = M) _ _ _ (fun _ hM ↦ by rw [hM]; rw [eRR])
    -- claim 47
    · have hg := QC.sigClaim_okG 18 recOff24 QD.sigLog QD.sB (by decide) (· = M) Ti hok bg hfσ hwσ (inpReal24 o Ti.lay z one tv mo).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 2 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← hσb, ← eSB] at hg
      exact hg
    -- claims 48, 49
    · have hg := QC.regClaim_ok (· = M) Ti .com Ti.comW _ hcom (inpReal24 o Ti.lay z one tv mo).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 0 0) (hlog .com) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← eCQ] at hg
      exact hg
    · have hg := QC.regClaim_ok (· = M) Ti .ks Ti.ksW _ hks (inpReal24 o Ti.lay z one tv mo).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 3 0) (hlog .ks) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← eKQ] at hg
      exact hg
    -- claims 50–52
    · have hp : QC.partsV M (Dep.mbQs (inpReal24 o Ti.lay z one tv mo) s) =
          Mb.mbPartsG Ti.mbT (Mb.busResG Ti.mbT (QD.busOf M o.ty.mb)) s := by
        have gd : ∀ (l : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2))) (i : ℕ),
            QC.partsV M (l.getD i []) = (l.map (QC.partsV M)).getD i [] := by
          intro l i
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases l[i]? <;> rfl
        rw [Dep.mbQs, eMB, gd, hmo]
        exact QC.getD_range_map _ _ (List.mem_range.mp hs)
      have hg := MbS.mbClaimF_ok (· = M) 24 (Dep.mbQs (inpReal24 o Ti.lay z one tv mo) s) _
        (Mb.mbValueG Ti.mbT (Mb.busResG Ti.mbT (QD.busOf M o.ty.mb)) s) (Mb.busResG Ti.mbT (QD.busOf M o.ty.mb)).point
        (fun _ hM ↦ by rw [hM]; exact hp) (MbS.mbPartsG_pt _ _ s)
      show QC.ClaimAt (· = M) (Mb.sumClaimG L.nuMain _ _).onStack _
      rw [hnu]
      exact hg
  · rw [hcs]
    refine MA_rot (isMA_batch _ _ fun cl hcl ↦ ?_) 24 6
    simp only [List.mem_cons, List.mem_append] at hcl
    rcases hcl with rfl | rfl | hcl | rfl | hcl | hcl
    · exact (fun ν ↦ (isMA_eqPt _ ν).congr (fun p _ ↦ h0 p))
    · exact isMA_ringOf _ _ _
    · simp only [treeColsOut24, List.mem_map] at hcl
      obtain ⟨c', -, rfl⟩ := hcl
      exact (fun ν ↦ isMA_eqPt _ ν)
    · exact isMA_ringOf _ _ _
    · simp only [SP.spSP, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at hcl
      rcases hcl with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
      · exact (fun ν ↦ isMA_eqPt _ ν)
      · exact (fun ν ↦ isMA_eqPt _ ν)
      all_goals
        intro ν
        dsimp only [SP.cYP, SP.cInP, SP.cMP, SP.cXP]
        exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
    · simp only [tyClaims24, Ty.claimsOnStackAt, Ty.typedClaimsE, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with (rfl | rfl) | ((rfl | rfl) | hcl)
      · exact isMA_above _ (isMA_above _ (isMA_eqEvalF _))
      · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
      · exact isMA_regClaimE _ _ _ _ _
      · exact isMA_regClaimE _ _ _ _ _
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcl
        unfold Mb.mbClaimsG at hc'
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc'
        exact isMA_above _ (isMA_sumClaimG _ _ _)

end Lvm6.Node.T24
