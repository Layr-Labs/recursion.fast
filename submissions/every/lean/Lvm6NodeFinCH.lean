-- Wave 1A (RideH1 + FROB6 + P17 WHIR): CC claims, values, lanes, opening layout, and claim 0 at `inpRealH`/`inpDH`.
import Lvm6NodeFinZ
import Lvm6NodeSplitH
import Lvm6NodeBitsH
import Lvm6NodeFinSH

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.RideH1 (RidePreOut stackedClaimsH1)
open Lvm6.RideH1.Q (RidePreOutC RidePreRep)
open Lvm6.QC.Frob6 (FrobPhC frobBundle placeCFrob)

variable {c : Ctx} {M : Mem}

/-- **CC's 48 level-0 claim gadgets compute `cs`** and the batched claim is `MA 22` (at `InpH`). -/
def ClaimsAtH (I : Dep.InpH) (M : Mem) (fp : FrobPhC) (cs : List StackClaim6) : Prop :=
  List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (Dep.claimGsFrob I fp) cs ∧
  Whir.MA 22 (fun y ↦ (Ring.batch (ev2 M fp.lam) cs).1 (y.drop 5 ++ y.take 5))

/-- **`ccPreH`'s cells**: a zero, a one, and tree claims 0..3 values `D⁰_m + eq(ρ, 0)·δ_m`. -/
theorem hs_ccPreH (o : RidePreOutC) : Hs c M (Dep.ccPreH o) fun pr ↦ ev2 M pr.1 = 0 ∧ ev2 M pr.2.1 = 1 ∧
    pr.2.2.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.ρ.map (ev2 M)) 0 * ev2 M ⟨o.δ.getD m pr.1.re, pr.1.re⟩ +
        ev2 M (o.dd.getD m pr.1) := by
  unfold Dep.ccPreH
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (QC.hs_eqAtG hz (ev2_one' hone) o.ρ 0) fun e he ↦
      hs_bind (QC.hs_mapB_eq (g := fun m ↦ E2V.eqAtF (o.ρ.map (ev2 M)) 0 *
          ev2 M ⟨o.δ.getD m z.re, z.re⟩ + ev2 M (o.dd.getD m z)) (List.range 4)
        fun m _ ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ ?_) fun tv htv ↦
        hs_pure ⟨QC.ev2_of_zero hz, ev2_one' hone, htv⟩
  rw [ev2_mul hr, he]

/-- **CC's 48 claim gadgets at `inpRealH` compute `placeCFrob fcl (c0 :: stackedClaimsH1 ...)`**
and the batch is affine in its 22 variables. -/
theorem claimsAt_realH {o : RidePreOutC} {v : RidePreOut} {Ti : Ty.TInst6} {z one : C2} {tv : List C2}
    {h : Digest} {c0 : StackClaim6} {fp : FrobPhC} {μ : E2} {rls : List (E2 × E2)}
    (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hcom : QC.RegAff Ti .com Ti.comW (Dep.regsOfH Ti.lay .com))
    (hks : QC.RegAff Ti .ks Ti.ksW (Dep.regsOfH Ti.lay .ks))
    (hry : o.st.ry.length = Lvm.Typed.yVars)
    (h0 : ∀ X, eqPt (Dep.inpDH.z0.map (ev2 M)) X = c0.1 X)
    (hR : RidePreRep M o v)
    (hμ : ev2 M fp.mu = μ) (hrls : fp.rls.map (fun p ↦ (ev2 M p.1, ev2 M p.2)) = rls)
    (hrlsL : fp.rls.length = 6) :
    ClaimsAtH (Dep.inpRealH o Ti.lay z one tv) M fp
      (placeCFrob (frobBundle v.trBc.pt v.trBc.om v.trBc.v v.spBc.pt v.spBc.om v.spBc.v μ rls).claim
        (c0 :: stackedClaimsH1 h Ti v.δ v.ρ v.dd v.u v.o v.st)) := by
  set I := Dep.inpRealH o Ti.lay z one tv
  have eZ0 : I.z0 = Dep.inpDH.z0 := rfl
  have eTR : I.toInp.tRho = o.ρ := rfl
  have eRS : I.rS = o.st.spR := rfl
  have eRM : I.rhoM = o.st.spOmPt := rfl
  have eRP : I.rhoP = o.st.lkPt := rfl
  have eLL : I.lamL = o.st.kchal.drop 12 := rfl
  have eRY : I.rY = o.st.ry := rfl
  have eSF : I.sflatB = Dep.sflatBgOf Ti.lay := rfl
  have eSB : I.sigB = Dep.sigBgOf Ti.lay := rfl
  have eCQ : I.comQs = QC.regQs (Dep.regsOfH Ti.lay .com) := rfl
  have eKQ : I.ksQs = QC.regQs (Dep.regsOfH Ti.lay .ks) := rfl
  obtain ⟨⟨bs, bg, hfsf, hfσ, hwsf, hwσ⟩, -, -⟩ := hlay
  have hsfB : Dep.sflatBgOf Ti.lay = bs := by simp [Dep.sflatBgOf, hfsf]
  have hσb : Dep.sigBgOf Ti.lay = bg := by simp [Dep.sigBgOf, hfσ]
  have hlog : ∀ s, ∀ p ∈ Dep.regsOfH Ti.lay s, p.1.log ≤ (o.st.ry.map (ev2 M)).length := by
    intro s p hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    rw [List.length_map, hry]
    exact QD.ok_log hok r (List.mem_filter.mp hr').1
  have hc0w : QC.ClaimAt (· = M) c0 (QC.eqClaimG Dep.inpDH.z0) := by
    intro c' M' hP x gate _
    rw [hP]
    refine hsA_of_hs (hs_mono (QC.hs_eqClaimG Dep.inpDH.z0 x gate) fun r hr ↦ ?_)
    rw [hr, h0]
  have hrlL : rls.length = 6 := by rw [← hrls, List.length_map, hrlsL]
  have hflams : (fp.rls.map Prod.snd).length = 6 := by rw [List.length_map, hrlsL]
  have hfrob : QC.ClaimAt (· = M)
      (frobBundle v.trBc.pt v.trBc.om v.trBc.v v.spBc.pt v.spBc.om v.spBc.v μ rls).claim
      (QC.Frob6.frobClaimG I.trPt I.trOm I.spPt I.spOm fp.mu (fp.rls.map Prod.snd)) :=
    QC.Frob6.frobClaim_ok (· = M) I.trPt I.trOm I.spPt I.spOm fp.mu (fp.rls.map Prod.snd) hflams
      v.trBc.pt v.trBc.om v.spBc.pt v.spBc.om v.trBc.v v.spBc.v μ rls hrlL
      (fun M' hM' ↦ by
        subst hM'
        refine ⟨hR.htrBc.1, hR.htrBc.2.1, hR.hspBc.1, hR.hspBc.2.1, hμ, ?_⟩
        rw [← hrls, List.map_map, List.map_map]; rfl)
  let trOut : K.TreeOut := ⟨v.δ, v.ρ, v.dd, v.u, v.o, ⟨[], ⟨0, [], [], []⟩⟩, ⟨[], [], []⟩⟩
  let spHd : K.HeadOut := ⟨v.st.spSl, v.st.spCst, v.st.spCl, v.st.spOmPt, v.st.spCout⟩
  let spO : K.SpOut := (v.st.spR, v.st.spV, (spHd, ⟨[], [], []⟩))
  let lkO : SP.LinkOut := (v.st.kchal, (v.st.lkPt, 0), v.st.lkVals)
  have hplace : placeCFrob (frobBundle v.trBc.pt v.trBc.om v.trBc.v v.spBc.pt v.spBc.om v.spBc.v μ rls).claim
      (c0 :: stackedClaimsH1 h Ti v.δ v.ρ v.dd v.u v.o v.st) =
      c0 :: (frobBundle v.trBc.pt v.trBc.om v.trBc.v v.spBc.pt v.spBc.om v.spBc.v μ rls).claim ::
        stackedClaimsH1 h Ti v.δ v.ρ v.dd v.u v.o v.st := rfl
  refine ⟨?_, ?_⟩
  · rw [hplace]
    simp only [Dep.claimGsFrob, stackedClaimsH1, SP.spS, Ty.claimsOnStack, Ty.typedClaimsE,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    refine .cons ?_ (.cons ?_ (forall₂_app (tree_ok (I := I.toInp) (ot := trOut) h (by rw [eTR, hR.hρ]))
      (.cons ?_ (forall₂_app (forall₂_map_map _ _ _ fun l _ ↦ ?_)
        (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))))))
    · rw [eZ0]; exact hc0w
    · exact hfrob
    · exact QC.cOut_ok (· = M) spO _ (fun _ hM ↦ by
        rw [hM, eRS, eRM, List.map_append, hR.hst.hspR, hR.hst.hspOmPt])
    · exact QC.cTied_ok (· = M) spO l _ (fun _ hM ↦ by rw [hM, eRS, hR.hst.hspR])
    · exact QC.cY_ok (· = M) lkO _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hR.hst.hkc], by rw [eRP, hR.hst.hlkPt]⟩)
    · exact QC.cIn_ok (· = M) lkO _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hR.hst.hkc], by rw [eRP, hR.hst.hlkPt]⟩)
    · exact QC.cM_ok (· = M) lkO _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hR.hst.hkc], by rw [eRP, hR.hst.hlkPt]⟩)
    · exact QC.cX_ok (· = M) lkO _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hR.hst.hkc], by rw [eRP, List.map_take, hR.hst.hlkPt]⟩)
    · have hg := QC.sflatClaim_ok (· = M) Ti hok bs hfsf hwsf I.rY
        (o.st.ry.map (ev2 M)) ((o.st.rv.map (ev2 M)).getD 1 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM, eRY])
      rw [← hsfB, ← eSF, hR.hst.hry, hR.hst.hrv] at hg
      exact hg
    · have hg := QC.sigClaim_ok (· = M) Ti hok bg hfσ hwσ I.rY
        (o.st.ry.map (ev2 M)) ((o.st.rv.map (ev2 M)).getD 2 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM, eRY])
      rw [← hσb, ← eSB, hR.hst.hry, hR.hst.hrv] at hg
      exact hg
    · have hg := QC.regClaim_ok (· = M) Ti .com Ti.comW _ hcom I.rY
        (o.st.ry.map (ev2 M)) ((o.st.rv.map (ev2 M)).getD 0 0) (hlog .com) (fun _ hM ↦ by rw [hM, eRY])
      rw [← eCQ, hR.hst.hry, hR.hst.hrv] at hg
      exact hg
    · have hg := QC.regClaim_ok (· = M) Ti .ks Ti.ksW _ hks I.rY
        (o.st.ry.map (ev2 M)) ((o.st.rv.map (ev2 M)).getD 3 0) (hlog .ks) (fun _ hM ↦ by rw [hM, eRY])
      rw [← eKQ, hR.hst.hry, hR.hst.hrv] at hg
      exact hg
  · rw [hplace]
    refine MA_rot (isMA_batch _ _ fun cl hcl ↦ ?_) 22 5
    simp only [List.mem_cons] at hcl
    rcases hcl with rfl | rfl | hcl
    · exact fun ν ↦ (isMA_eqPt _ ν).congr fun p _ ↦ h0 p
    · intro ν
      exact (Lvm6.FrobK.FrobB.MA.halves rls (Lvm6.FrobK.FrobB.MA.merge
        (Lvm6.FrobK.sliceB_ma ν v.trBc.pt _ v.trBc.v)
        (Lvm6.FrobK.sliceB_ma ν v.spBc.pt _ v.spBc.v) μ)) 0
    · simp only [stackedClaimsH1, List.mem_append] at hcl
      rcases hcl with (hcl | hcl) | hcl
      · simp only [List.mem_map] at hcl
        obtain ⟨c', -, rfl⟩ := hcl
        exact fun ν ↦ isMA_eqPt _ ν
      · simp only [SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
        · exact fun ν ↦ isMA_eqPt _ ν
        · exact fun ν ↦ isMA_eqPt _ ν
        all_goals
          intro ν
          dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
          exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
      · simp only [Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with (rfl | rfl) | (rfl | rfl)
        · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
        · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
        · exact isMA_regClaimE _ _ _ _ _
        · exact isMA_regClaimE _ _ _ _ _

/-- **Stacked values at `inpRealH`**: `(c0 :: stackedClaimsH1 ...).map (·.2) = (inpRealH ...).vs.map (ev2 M)`. -/
theorem vals_realH {o : RidePreOutC} {v : RidePreOut} {Ti : Ty.TInst6} {z one : C2} {tv : List C2}
    {h : Digest} {c0 : StackClaim6}
    (hsh : OutShapeH o) (hz : ev2 M z = 0)
    (htv : tv.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.ρ.map (ev2 M)) 0 * ev2 M ⟨o.δ.getD m z.re, z.re⟩ + ev2 M (o.dd.getD m z))
    (h0 : [c0.2] = Dep.inpDH.y0.map (ev2 M)) (hroot : RootLanes M h)
    (hR : RidePreRep M o v) :
    (c0 :: stackedClaimsH1 h Ti v.δ v.ρ v.dd v.u v.o v.st).map (·.2) =
      (Dep.inpRealH o Ti.lay z one tv).vs.map (ev2 M) := by
  have hzk : kv M z.re = 0 := QC.kv_re_zero hz
  have eK : ∀ x : Cell, ev2 M ⟨x, z.re⟩ = kF (kv M x) := fun x ↦ by rw [QC.ev2_mk, hzk]; rfl
  have eVS : (Dep.inpRealH o Ti.lay z one tv).vs = Dep.inpDH.y0 ++ tv ++
      ((List.range 4).map fun m ↦ o.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2)) ++ [o.st.spCout] ++ o.st.spV ++
      o.st.lkVals ++ [o.st.rv.getD 1 z, o.st.rv.getD 2 z, o.st.rv.getD 0 z, o.st.rv.getD 3 z] := rfl
  have gE : ∀ (l : List C2) (k : ℕ), (l.map (ev2 M)).getD k 0 = ev2 M (l.getD k z) := fun l k ↦ by
    rw [← hz, List.getD_map]
  let trOut : K.TreeOut := ⟨v.δ, v.ρ, v.dd, v.u, v.o, ⟨[], ⟨0, [], [], []⟩⟩, ⟨[], [], []⟩⟩
  let spHd : K.HeadOut := ⟨v.st.spSl, v.st.spCst, v.st.spCl, v.st.spOmPt, v.st.spCout⟩
  let spO : K.SpOut := (v.st.spR, v.st.spV, (spHd, ⟨[], [], []⟩))
  let lkO : SP.LinkOut := (v.st.kchal, (v.st.lkPt, 0), v.st.lkVals)
  have eT : ((K.treeCols 18 h trOut).map fun c ↦ ((fun pt ↦ eqPt c.1 pt, c.2) : StackClaim6)).map (·.2) =
      (tv ++ ((List.range 4).map fun m ↦ o.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2))).map (ev2 M) := by
    simp only [K.treeCols, trOut, List.map_map, List.map_append, htv, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, ← hR.hdd, ← hR.hρ, ← hR.hδ, ← hzk, List.getD_map, gE]
      ring
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [← hR.hdd, gE]
    · refine List.map_congr_left fun m hm ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, hroot m (List.mem_range.mp hm)]
  have eS : (SP.spS spO lkO).claims.map (·.2) = ([o.st.spCout] ++ o.st.spV ++ o.st.lkVals).map (ev2 M) := by
    have hv25 : (List.range 25).map (fun l ↦ v.st.spV.getD l 0) = v.st.spV := by
      have hl : v.st.spV.length = 25 := by rw [← hR.hst.hspV, List.length_map, hsh.spV]
      have := QC.map_range_getD id v.st.spV 0
      rw [hl] at this
      simpa using this
    have hv4 : [v.st.lkVals.getD 0 0, v.st.lkVals.getD 1 0, v.st.lkVals.getD 2 0, v.st.lkVals.getD 3 0] =
        v.st.lkVals := four_getD _ _ (by rw [← hR.hst.hlkVals, List.length_map, hsh.lkVals])
    simp only [SP.spS, spO, spHd, lkO, SP.cOut, SP.cTied, SP.cY, SP.cIn, SP.cM, SP.cX,
      Function.comp_def, List.map_cons, List.map_append, List.map_map, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [hv25, hv4, ← hR.hst.hspCout, ← hR.hst.hspV, ← hR.hst.hlkVals]
  have eY : (Ty.claimsOnStack (Ty.typedClaimsE Ti v.st.ry v.st.rv)).map (·.2) =
      [o.st.rv.getD 1 z, o.st.rv.getD 2 z, o.st.rv.getD 0 z, o.st.rv.getD 3 z].map (ev2 M) := by
    simp only [Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, ← hR.hst.hrv, gE]
    rfl
  rw [eVS]
  change c0.2 :: (((K.treeCols 18 h trOut).map fun c ↦ ((fun pt ↦ eqPt c.1 pt, c.2) : StackClaim6)) ++
      (SP.spS spO lkO).claims ++ Ty.claimsOnStack (Ty.typedClaimsE Ti v.st.ry v.st.rv)).map (·.2) = _
  rw [List.map_append, List.map_append, eT, eS, eY]
  have hc0 : c0.2 :: ([] : List E2) = Dep.inpDH.y0.map (ev2 M) := h0
  simp only [List.map_append, List.append_assoc]
  rw [← List.singleton_append, hc0]

end Lvm6.Node.Fin

namespace Lvm6.Node.Split

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V Lvm6.QK

/-! ## CC's lanes at `inpDH` -/

/-- **`inpDH`'s lanes are the Wave 1A simulation's, as one Boolean**. -/
noncomputable def ccLanesBH : Bool :=
  (Dep.inpDH.aFrob == aFrobH) &&
    decide (Dep.inpDH.z0 = (List.range P17.M).map (QC.ansAt (partLaneH (P17.commitPart.take iOodG)))) &&
    decide (Dep.inpDH.y0 = [ld2 (partLaneH (P17.commitPart.take iY0))]) &&
    (List.range (jF + 1)).all (fun j ↦ aOH j == Dep.inpDH.aL j)

/-- The one kernel evaluation. -/
theorem ccLanesBH_true : ccLanesBH = true := by
  unfold ccLanesBH aFrobH partLaneH Dep.inpDH Dep.geoDH Dep.lanesDH
  rw [Lvm6.planOfH_P17H_eq, Lvm6.sched6H_P17H_eq]
  decide +kernel

theorem ccLanesBH_spec : Dep.inpDH.aFrob = aFrobH ∧
    Dep.inpDH.z0 = (List.range P17.M).map (QC.ansAt (partLaneH (P17.commitPart.take iOodG))) ∧
    Dep.inpDH.y0 = [ld2 (partLaneH (P17.commitPart.take iY0))] ∧
      ∀ j < jF + 1, aOH j = Dep.inpDH.aL j := by
  have h := ccLanesBH_true
  simp only [ccLanesBH, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **The Wave 1A opening's slots are CC's level layouts at `inpDH`**. -/
theorem layO_eqH : layOH =
    (QC.layRounds (P17.lvl 0).gFold 5 (Dep.inpDH.aL 0) ++ QC.layTail 5 16 5 27 (P17.lvl 0) (QC.wdOf 0)
        Whir.mid0.ht Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (Dep.inpDH.aL 0 + 27 * 5)) ++
    ((QC.layRounds (P17.lvl 1).gFold 4 (Dep.inpDH.aL 1) ++ QC.layTail 4 12 3 20 (P17.lvl 1) (QC.wdOf 1)
        Whir.mid1.ht Whir.mid1.wd (P17.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (Dep.inpDH.aL 1 + 27 * 4)) ++
    QC.layFin 261 2 15 8 (P17.lvl 2) 64 12 20 2 5 (Dep.inpDH.aL 2)) := by
  rw [layOH, MidP.lay_of _ midIs0, MidP.lay_of _ midIs1,
    FinP.lay_of _ finIs, ccLanesBH_spec.2.2.2 0 (by decide), ccLanesBH_spec.2.2.2 1 (by decide),
    ccLanesBH_spec.2.2.2 jF (by decide)]
  rfl

end Lvm6.Node.Split

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open Lvm.QLink (laneK)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V LeanVM.Parameters

/-- **Claim 0 at Wave 1A is `inpDH`'s `z₀` and `y₀` cells**. -/
theorem claim0AtH {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws) :
    ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      (∀ X, eqPt (Dep.inpDH.z0.map (ev2 M)) X = c0.1 X) ∧ [c0.2] = Dep.inpDH.y0.map (ev2 M) := by
  set τH := decode6 (planOfH P17H) ws
  set πH := reassemble6 (planOfH P17H) τH
  intro c0 hc
  rw [ccLanesBH_spec.2.1, ccLanesBH_spec.2.2.1]
  have t1 : nxt πH P17.levs τH [.cap 0] (stAtH ws []) = stAtH ws [.cap 0] :=
    (stAtH_append ws [] [.cap 0]).symm
  have t2 : nxt πH P17.levs τH [.B] (stAtH ws [.cap 0]) = stAtH ws [.cap 0, .B] :=
    (stAtH_append ws [.cap 0] [.B]).symm
  have t3 : nxt πH P17.levs τH [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAtH ws [.cap 0, .B]) =
      stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] :=
    (stAtH_append ws [.cap 0, .B] [.G (P17.lvl 0).gOod, .D (P17.M - 1)]).symm
  have eS : segCH ws = segV πH P17.levs τH [.cap 0] (stAtH ws []) ++
      (segV πH P17.levs τH [.B] (stAtH ws [.cap 0]) ++
        (segV πH P17.levs τH [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAtH ws [.cap 0, .B]) ++
          segV πH P17.levs τH [.E 1] (stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]))) := by
    rw [show segCH ws = segV πH P17.levs τH ([.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++
      [.E 1]))) (stAtH ws []) by rw [segCH, segAtH, commitPart_eq]; rfl]
    rw [segV_append, segV_append, segV_append, t1, t2, t3]
  have v3 : segV πH P17.levs τH [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAtH ws [.cap 0, .B]) =
      [V.NV.val πH (.rd (stAtH ws [.cap 0, .B]).1.off 8),
        V.NV.val πH (.draw (aOf τH (stAtH ws [.cap 0, .B]).2))] ++
        (List.range (P17.M - 1)).map
          (fun j ↦ V.NV.val πH (.draw (aOf τH ((stAtH ws [.cap 0, .B]).2 + 1 + j)))) := by
    rw [segV_cons, (item_G πH P17.levs τH _ (stAtH ws [.cap 0, .B])).1, (item_D πH P17.levs τH _ _).1,
      (item_G πH P17.levs τH _ (stAtH ws [.cap 0, .B])).2.2]
  have v4 : segV πH P17.levs τH [.E 1] (stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]) =
      [V.NV.val πH (.rd (stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]).1.off 16)] := by
    rw [(item_E πH P17.levs τH 1 (stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])).1]
    rfl
  obtain ⟨n', hn'⟩ : ∃ e : E, V.NV.val πH (.rd (stAtH ws [.cap 0, .B]).1.off 8) = .e e := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ e : E, V.NV.val πH
      (.rd (stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]).1.off 16) = .e e := ⟨_, rfl⟩
  have hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod
      (Lvm.FS.chalOf (aOf τH (stAtH ws [.cap 0, .B]).2)) := by
    have h0 := inv0H hw
    rw [sched6H_frobSplit, its17, List.flatMap_append, commitPart_eq] at h0
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
    obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0
    obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17) P17.levs streamOk_H hw hM i1
    rw [walk_G_append] at hdrop
    obtain ⟨hn, hg⟩ := getD_of_drop hdrop
    have hpo := powOK6_of_lanes streamOk_H hw hpow _ hn _ _ (by rw [hg])
    rw [show stAtH ws [.cap 0, .B] = nxt πH P17.levs τH [.B] (nxt πH P17.levs τH [.cap 0] (st0H ws)) from
      nxt_cons πH P17.levs τH (.cap 0) [.B] (st0H ws), h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  have hret := commit_ret P17 (Lvm.FS.chalOf (aOf τH (stAtH ws [.cap 0]).2)) n'
    (Lvm.FS.chalOf (aOf τH (stAtH ws [.cap 0, .B]).2)) y'
    (fun j ↦ Lvm.FS.chalOf (aOf τH ((stAtH ws [.cap 0, .B]).2 + 1 + j))) hp
  have eL : segCH ws = [.cap (P17.levs.getD 0 default).ht (P17.levs.getD 0 default).wd] ++
      ([.c (Lvm.FS.chalOf (aOf τH (stAtH ws [.cap 0]).2))] ++
        ([.e n', .c (Lvm.FS.chalOf (aOf τH (stAtH ws [.cap 0, .B]).2))] ++
        (((List.range (P17.M - 1)).map fun j ↦ Lvm.FS.chalOf (aOf τH ((stAtH ws [.cap 0, .B]).2 + 1 + j))).map
          V.Val.c ++ [.e y']))) := by
    rw [eS, (item_cap πH P17.levs τH 0 _).1, (item_B πH P17.levs τH _).1, v3, v4, hn', hy', List.map_map]
    simp only [List.cons_append, List.nil_append]
    rfl
  change afterV (commit6 P17) (segCH ws) = some (.ret c0) at hc
  rw [eL, hret] at hc
  obtain rfl : _ = c0 := VerifierProgram.ret.inj (Option.some.inj hc)
  have h0' : Inv (planOfH P17H) ws (lvOf P17) w06 (st0H ws) (itOfs (lvOf P17) (.cap 0) ++ (its17 [.B] ++
      (its17 [.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ (its17 [.E 1] ++
        its17 (Lvm6.RideH1.Q.preFrobItems ++ (frobPartH ++ P17.openPart)))))) := by
    have h0 := inv0H hw
    have es : sched6H P17H = [.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ ([.E 1] ++
        (Lvm6.RideH1.Q.preFrobItems ++ (frobPartH ++ P17.openPart))))) := by
      rw [sched6H_frobSplit, commitPart_eq]; rfl
    rw [es] at h0
    simpa only [its17, List.flatMap_append, List.flatMap_singleton] using h0
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0'
  have a1 : AtPre [.cap 0] (walk (lvOf P17) w06 ([V.Item.cap 0].flatMap (itOfs (lvOf P17)))).2 := by
    refine ⟨?_, ?_⟩
    · rw [hi1, queriesOf_cons P17.levs (.cap 0)]; rfl
    · rw [hp1, lv0]
      show (0 + 32 * 2 ^ (P17.levs.getD 0 default).lv) / 8 = 0 + 4 * 2 ^ (P17.levs.getD 0 default).lv
      omega
  obtain ⟨w2, i2, a2, -, -, -⟩ := sim_partH hw hM hpow (pre := [.cap 0]) (part := [.B])
    (by intro it h; simp only [List.mem_singleton] at h; subst h; rfl) i1 a1
  obtain ⟨w3, i3, a3, eGD, -, -⟩ := sim_partH hw hM hpow (pre := [.cap 0] ++ [.B])
    (part := [.G (P17.lvl 0).gOod, .D (P17.M - 1)])
    (by intro it h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    i2 a2
  clear i1 a1 i2 a2 h0' hi1 hp1
  have i3' : Inv (planOfH P17H) ws (lvOf P17) w3 (stAtH ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])
      (its17 [.E 1] ++ its17 (Lvm6.RideH1.Q.preFrobItems ++ (frobPartH ++ P17.openPart))) := i3
  have a3' : AtPre [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] w3 := a3
  clear i3 a3
  obtain ⟨_, _, _, eE, _, _⟩ := sim_partH hw hM hpow (part := [.E 1])
    (fun it h ↦ by rw [List.mem_singleton.mp h]; rfl) i3' a3'
  have hl2 : P17.commitPart.take iOodG = [.cap 0, .B] := by rw [commitPart_eq]; rfl
  have hl4 : P17.commitPart.take iY0 = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] := by
    rw [commitPart_eq]; rfl
  have eGD' := eGD
  have eE' := eE
  simp only [segAtH, List.singleton_append, List.cons_append, List.nil_append] at eGD' eE'
  rw [v3, hn'] at eGD'
  rw [v4, hy'] at eE'
  simp only [layItems, List.append_nil, List.map_cons, List.map_nil, List.map_map,
    List.cons_append, List.nil_append, List.forall₂_cons, EvMatch, List.range_one, Nat.mul_zero,
    Nat.add_zero] at eGD' eE'
  obtain ⟨-, hx0, hD⟩ := eGD'
  have hD' := forall₂_map_map_of hD
  obtain ⟨hy0, -⟩ := eE'
  refine ⟨fun X ↦ ?_, ?_⟩
  · refine congrArg (fun z ↦ eqPt z X) ?_
    rw [hl2, show List.range P17.M = List.range ((P17.M - 1) + 1) from rfl,
      List.range_succ_eq_map, List.map_cons,
      List.map_cons, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j hj ↦ ?_)
    · obtain ⟨l0, l1, -⟩ := hx0
      show ev2 M (ld2 (partLaneH [.cap 0, .B] + 1)) = _
      rw [ev2_ld2, e2OfE, l0, l1]
    · obtain ⟨l0, l1, -⟩ := hD' j hj
      simp only [Function.comp_apply, QC.ansAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ev2_ld2, e2OfE, l0, l1, Nat.succ_sub_one]
  · have hy0' : e2OfE y' = ev2 M (ld2 (partLaneH [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])) := hy0
    show [e2OfE y'] = [ld2 (partLaneH (P17.commitPart.take iY0))].map (ev2 M)
    rw [hl4, List.map_cons, List.map_nil, hy0']

end Lvm6.Node.Fin
