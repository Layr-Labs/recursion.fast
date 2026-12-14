-- Child verifier row replay and remaining placement requirement.
import R16Runs
import R16Accept
-- New arithmetic bridge to the actual row verifier, based on #140 G3CopyAcc24.
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2200000
namespace Lvm6.Node.R14
open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Split24 Lvm6.Ty
open Lvm6.V.T24N Lvm6.H19 Lvm6.H19.Deploy R9T24
open Lvm6.V.T24 (treeColsOut24)
attribute [local irreducible] P6T24 progMbT24 opens24 Cert.trace24
theorem node6EB24_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : node6EB24 Ti = node6EB24 Ti' := by
  funext pubC ain yIn own ownY gate
  simp only [node6EB24, ty6_congr h]

open Lvm6.Node.Fin
theorem pointSizes {c : Ctx} {M : Mem} (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (gate : Cell) :
    HsA c M (node6EB24 Ti pubC ain yIn own ownY gate) fun o =>
      o.sp.r.length = 13 ∧ o.sp.ϱm.length = 6 ∧ o.link.shift.length = 13 := by
  have mid (base q : ℕ) (cst seg : C2) (lanes : List C2) :
      Hs c M (treeMidG base q cst seg lanes gate) fun om => om.1.length = 6 := by
    unfold treeMidG
    refine hs_bind (hs_sc2 _ _ _) fun om h => ?_
    iterate 8 refine hs_bind_n fun _ => ?_
    exact hs_pure (sc2_len (o := om) h)
  have sp : HsA c M (spG6 13 aSp24 gate) fun s => s.r.length = 13 ∧ s.ϱm.length = 6 := by
    unfold spG6
    refine hsA_bind (hsA_of_hs (hs_spHeadG_shape _ _)) fun hd h => hsA_bind_n fun _ => ?_
    refine hsA_bind (hsA_of_hs (mid _ _ _ _ _)) fun om ho => hsA_bind_n fun _ => ?_
    exact hsA_pure ⟨h.1,ho⟩
  have lk : Hs c M (ksLinkG6 13 10 lkB lkK1 lkK2 aLink24 gate) fun o => o.shift.length = 13 := by
    unfold ksLinkG6
    iterate 2 refine hs_bind_n fun _ => ?_
    refine hs_bind (hs_sc2 _ _ _) fun sh h => ?_
    iterate 17 refine hs_bind_n fun _ => ?_
    exact hs_pure (sc2_len h)
  unfold node6EB24
  refine hsA_bind_n fun _ => hsA_bind sp fun s hs => hsA_bind (hsA_of_hs lk) fun l hl =>
    hsA_bind_n fun _ => hsA_pure ⟨hs.1,hs.2,hl⟩

def origin (Ti : TInst6) : NodeOut24 :=
  (node6EB24 Ti (pubCOf Ti.lay) ainC yInC ownC ownYC gateC ⟨nK, 0⟩).1

def Deck (Ti : TInst6) : Prop :=
  ∀ {M : Mem}  {o : NodeOut24} (ho : o = origin Ti) {z one : C2} {tv : List C2}
    {mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2} {h : Digest}
    {c0 : StackClaim6} {ot : TreeOut24} {os : K.SpOut} {lk : SP.LinkOut}
    (sizes : o.sp.r.length = 13 ∧ o.sp.ϱm.length = 6 ∧ o.link.shift.length = 13)
    (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hcom : QC.RegAff Ti .com Ti.comW (regsOf24 Ti.lay .com))
    (hks : QC.RegAff Ti .ks Ti.ksW (regsOf24 Ti.lay .ks))
    (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (hmo : mo.1.map (QC.partsV M) = (List.range 3).map (Mb.mbPartsG (Ti.mbT)
      (Mb.busResG (Ti.mbT) (QD.busOf M o.ty.mb))))
    (hry : o.ty.wire.ry.length = Lvm.Typed.yVars) (h0 : ∀ X, eqPt (inpD24.z0.map (ev2 M)) X = c0.1 X)
    (hT : TreeRep24 M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk)
    (hpt : ot.en.pt.length = 18 + 6) (hps : os.2.2.2.pt.length = 13 + 6) (rp : QC.RingPhC),
    ClaimsAt24 (inpReal24 o Ti.lay z one tv mo) M rp [(treeColsOut24 18 h ot).slices, (SP.spSP placement24 os lk).slices]
      (stackedOf c0 (treeColsOut24 18 h ot) (mapped (SP.spSP placement24 os lk)) ((Ty.claimsOnStackAt 14 (tyClaims24 Ti L6 M o)).map cut))

theorem actual_rows {d : Payload} (ok : baseOK d = true) (deck : Deck d.ti) : CheckRows d := by
  intro x q hb hx ha hOk hin hpow hL hH
  have hg := (bound d ok).1
  unfold Rows cells at hOk
  unfold cells at hin hpow
  have hok := staticFactsOk24 hg
  set pw := pwOf d.ti (Lvm6.hdrBytes x)
  set M := memTi d.ti L6 pw (toPair24 q)
  have hpub := nodePub24 hg
  have hfl : M.k (pbC + 1) = 1 := flag_cell hpub L6 x (toPair24 q) hb
  have hgate : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [hfl]
    rfl
  set ws := wsOf M
  have hws : Cert.trace24 q = decode6 P6T24 ws := by rw [Cert.trace24]; exact congrArg (decode6 P6T24) (wsOf_eq24 d.lay d.pt hg pw q).symm
  rw [hws] at hL hH
  have hw : hashedLen6 P6T24 ≤ 8 * ws.length := by
    rw [show ws.length = 2 ^ 18 from wsOf_length M, plan24_eq, R15.Schedule.blocks_P17T24.1]
    decide
  have hM : ∀ j < ws.length, M.k j = laneK ws j := fun j hj => by
    have e := hin.stream j (by rw [show ws.length = 2 ^ 18 from wsOf_length M] at hj; exact hj)
    rwa [show lay6.sb + j = j by simp [lay6, sbC]] at e
  have hN := (famQ24_parts hOk).1
  have hgen : node6EB24 d.ti (pubCOf d.lay) ainC yInC ownC ownYC gateC = nB24 d.lay := by
    unfold nB24
    rw [node6EB24_congr (Ti := d.ti) (Ti' := tiOf24 d.lay) (by rfl)]
  rw [← hgen] at hN
  have hain : ainC.length = phiVarsE := rfl
  have hown : ownC.length = phiVarsE := rfl
  have hhar := node6EB24_har (c := ctxOf (d.ti).Q) (M := M) d.ti hok hg.tyLay L6
    (pubCOf d.lay) ainC yInC ownC ownYC hain hown gateC hgate
  obtain ⟨hT, hSp, hK, _, hTy⟩ := hhar ⟨nK, 0⟩ hN.1 hN.2
  have hshape := hsA_node6EB24_shape (c := ctxOf (d.ti).Q) (M := M) d.ti (pubCOf d.lay)
    ainC yInC ownC ownYC gateC hgate ⟨nK, 0⟩ hN.1 hN.2
  have hsize := pointSizes (c := ctxOf (d.ti).Q) (M := M) d.ti (pubCOf d.lay) ainC yInC ownC ownYC gateC ⟨nK, 0⟩ hN.1 hN.2
  have hTyIn := tyIn_hdr24 d.ti hL hH.1 hin.stream (nodeZero24 hg pw q)
  have hprom := Hdr.promise_pub hpub L6 x (toPair24 q) hx ha
  have hY := Hdr.typedRun_hdr hTyIn (hTy hprom)
  have hCC := (famQ24_parts hOk).2.2.2.2
  rw [← hgen] at hCC
  unfold ccGo24 at hCC
  obtain ⟨hP1, hP23⟩ := Dep.ok_bind' hCC
  obtain ⟨hP2, hP3⟩ := Dep.ok_bind' hP23
  obtain ⟨hz2, hone2, htv⟩ := hs_ccPre24 (c := ctxOf (d.ti).Q) (M := M) _ _ hP1.1
  obtain ⟨hmo, hmv⟩ := MbC.hs_mbPreG (c := ctxOf (d.ti).Q) (M := M) (d.ti).mbT _ _ _ _ gateC _ hP2.1
  rw [← Fin.busResG_eq] at hmo hmv
  have hn := hg.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hn
  have hreg := ccRegsRB24_sound d.lay (progMbT24 d.lay) hn.2
  have hπ : (Cert.signedChild24 q).π = reassemble6 P6T24 (decode6 P6T24 ws) := by
    change reassemble6 P6T24 (Cert.trace24 q) = _
    rw [hws]
  rw [hπ, hws, driverAcc24_eq]

  let i := instanceOf d ok
  have hphi : V.PhiOk (Fold.eval d) d.ti.Q d.ti.lay :=
    fun pt => (congrFun (Fold.eval_eq d) pt).trans ((V.PT.eval8_eq _ pt).trans (V.phiChk_ok hg.layout hg.phi pt))
  have he : data d = erase i := rfl
  rw [he, finish_eq i P17T24 rfl Whir.H19.opening24_actual (Fold.eval d) (fun _ => hg.tyLay)
    (fun _ => hg.regs) (fun _ => hphi) x.vk, headerBytes_native24]
  have hpw (u : Hdr) : (i u).pw = pwOf d.ti (Lvm6.hdrBytes u) := by
    change Cert.pwOfW (QD.pubBase d.ti) (Lvm6.hdrBytes u).toArray = _
    rw [Cert.pwOfW_eq, Cert.pwOfA_toArray]
  let o := (node6EB24 d.ti (pubCOf d.lay) ainC yInC ownC ownYC gateC ⟨nK, 0⟩).1
  refine nodeDecision24_of_runs (inst := i) (vk := x.vk)
    (Py := fun oy => oy = tyClaims24 d.ti L6 M o) hw hM hpow hT hSp hK ?_ ?_
  · dsimp only
    rw [hpw]
    exact hY
  · refine htail_fin24 hw hM hpow (lanesOf_real24 _ _ _ _ _ _) hP3 hgate
      (fun ot os hto hso => ?_) (fun oy hoy => ?_) (fun c0 hc0 ot os lk oy hot hos hlk hoy => ?_)
      (fun c0 hc0 ot os lk oy hot hos hlk hoy rp => ?_)
    · obtain ⟨_, _, _, hpT, _⟩ := hto
      obtain ⟨_, _, _, _, hpS, _⟩ := hso
      rw [← hpT, ← hpS, List.length_map, List.length_map]
      exact ⟨hshape.treePt, hshape.spPt⟩
    · subst oy
      simp [tyClaims24, claimsOnStackAt, typedClaimsE, Mb.mbClaimsG]
    · subst oy
      have hc := claim0At24 hw hM hpow c0 hc0
      exact vals_real24 (Ti := d.ti) (L := L6) hshape hz2 htv hmv
        (by simpa only [commitInputs24.2] using hc.v) (rootLanes_hdr24 hL hin.stream) hot hos hlk
    · subst oy
      have hc := claim0At24 hw hM hpow c0 hc0
      have hpT : ot.en.pt.length = 18 + 6 := by rw [← hot.2.2.2.1, List.length_map]; exact hshape.treePt
      have hpS : os.2.2.2.pt.length = 13 + 6 := by rw [← hos.2.2.2.2.1, List.length_map]; exact hshape.spPt
      exact deck (o := o) rfl hsize hok hg.tyLay hreg.1 hreg.2
        hz2 hone2 hmo hshape.ry (by simpa only [commitInputs24.1] using hc.w) hot hos hlk hpT hpS rp

#print axioms actual_rows
end Lvm6.Node.R14
