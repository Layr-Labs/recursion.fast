import G3C24NodeLinks

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Split24 Lvm6.Ty
open Lvm6.V.T24 (shV24)
open Lvm6.V.T24N

attribute [local irreducible] P6T24 progMbT24

theorem node6EB24_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : node6EB24 Ti = node6EB24 Ti' := by
  funext pubC ain yIn own ownY gate
  simp only [node6EB24, ty6_congr h]

section Deployed

variable (lay : Lay) (P : V.PT) (hg : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))
local notation "hb24" => (typedBusFacts_progMbT24 lay)

include hg in
/-- The arithmetic replay of the child follows from the deployed node and CC rows. -/
theorem nodeDecision24 (x : Hdr) (q : Stack) (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hs : SP.SGood24 q)
    (ht : TGoodE Circuit L6 (hb24).depth (pwOf Circuit (Lvm6.hdrBytes x)) (toPair24 q))
    (ha : AccOkE Circuit (V.accFix x)) :
    F24N (instN Circuit) P P17T24 (Cert.signedChild24 q).π
      (driverAcc24 (Cert.signedChild24 q).π (Cert.trace24 q)) = true := by
  have hok := staticFactsOk24 hg
  set pw := pwOf Circuit (Lvm6.hdrBytes x)
  set M := memTi Circuit L6 pw (toPair24 q)
  have hOk := nodeRows24 lay P hg pw q ht
  have hpub := nodePub24 hg
  have hfl : M.k (pbC + 1) = 1 := flag_cell hpub L6 x (toPair24 q) hb
  have hgate : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [hfl]
    rfl
  obtain ⟨hin, _, _, hpow⟩ := nodeInputs24 lay P pw q hg ht hfl
  obtain ⟨hL, hH, _, _, _⟩ := nodeLinked24 lay P hg x q hb hs ht
  set ws := wsOf M
  have hws : Cert.trace24 q = decode6 P6T24 ws := by rw [show ws = wsOf M from rfl, wsOf_eq24 lay P hg pw q]; rfl
  rw [hws] at hL hH
  have hw : hashedLen6 P6T24 ≤ 8 * ws.length := by
    rw [show ws.length = 2 ^ 18 from wsOf_length M, plan24_eq, R8T24.blocks_P17T24.1]
    decide
  have hM : ∀ j < ws.length, M.k j = laneK ws j := fun j hj => by
    have e := hin.stream j (by rw [show ws.length = 2 ^ 18 from wsOf_length M] at hj; exact hj)
    rwa [show lay6.sb + j = j by simp [lay6, sbC]] at e
  have hN := (famQ24_parts hOk).1
  have hgen : node6EB24 Circuit (pubCOf lay) ainC yInC ownC ownYC gateC = nB24 lay := by
    unfold nB24
    rw [node6EB24_congr (Ti := Circuit) (Ti' := tiOf24 lay) (by rfl)]
  rw [← hgen] at hN
  have hain : ainC.length = phiVarsE := rfl
  have hown : ownC.length = phiVarsE := rfl
  have hhar := node6EB24_har (c := ctxOf (Circuit).Q) (M := M) Circuit hok hg.tyLay L6
    (pubCOf lay) ainC yInC ownC ownYC hain hown gateC hgate
  obtain ⟨hT, hSp, hK, _, hTy⟩ := hhar ⟨nK, 0⟩ hN.1 hN.2
  have hshape := hsA_node6EB24_shape (c := ctxOf (Circuit).Q) (M := M) Circuit (pubCOf lay)
    ainC yInC ownC ownYC gateC hgate ⟨nK, 0⟩ hN.1 hN.2
  have hTyIn := tyIn_hdr24 Circuit hL hH.1 hin.stream (nodeZero24 hg pw q)
  have hprom := Hdr.promise_pub hpub L6 x (toPair24 q) hx ha
  have hY := Hdr.typedRun_hdr hTyIn (hTy hprom)
  have hCC := (famQ24_parts hOk).2.2.2.2
  rw [← hgen] at hCC
  unfold ccGo24 at hCC
  obtain ⟨hP1, hP23⟩ := Dep.ok_bind' hCC
  obtain ⟨hP2, hP3⟩ := Dep.ok_bind' hP23
  obtain ⟨hz2, hone2, htv⟩ := hs_ccPre24 (c := ctxOf (Circuit).Q) (M := M) _ _ hP1.1
  obtain ⟨hmo, hmv⟩ := MbC.hs_mbPreG (c := ctxOf (Circuit).Q) (M := M) (Circuit).mbT _ _ _ _ gateC _ hP2.1
  rw [← Fin.busResG_eq] at hmo hmv
  have hn := hg.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hn
  have hreg := ccRegsRB24_sound lay (progMbT24 lay) hn.2
  have hπ : (Cert.signedChild24 q).π = reassemble6 P6T24 (decode6 P6T24 ws) := by
    change reassemble6 P6T24 (Cert.trace24 q) = _
    rw [hws]
  rw [hπ, hws, driverAcc24_eq]
  have hphi : V.PhiOk P.eval (Circuit).Q (Circuit).lay :=
    V.phiChk_ok (Q := (Circuit).Q) (lay := (Circuit).lay) (P := P) (show (Circuit).lay.Ok (Circuit).Q from hg.layout) hg.phi
  rw [F24N_eq_replay (instN Circuit) P P17T24 rfl (fun _ => hok) (fun _ => hg.tyLay)
    (fun _ => hphi) (fun _ => hg.regs) (maok24 _) x.vk, headerBytes_native24]
  let o := (node6EB24 Circuit (pubCOf lay) ainC yInC ownC ownYC gateC ⟨nK, 0⟩).1
  refine nodeDecision24_of_runs (inst := instN Circuit) (vk := x.vk)
    (Py := fun oy => oy = tyClaims24 Circuit L6 M o) hw hM hpow hT hSp hK ?_ ?_
  · dsimp only
    rw [instPw24]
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
      exact vals_real24 (Ti := Circuit) (L := L6) hshape hz2 htv hmv
        (by simpa only [commitInputs24.2] using hc.v) (rootLanes_hdr24 hL hin.stream) hot hos hlk
    · subst oy
      have hc := claim0At24 hw hM hpow c0 hc0
      have hpT : ot.en.pt.length = 18 + 6 := by rw [← hot.2.2.2.1, List.length_map]; exact hshape.treePt
      have hpS : os.2.2.2.pt.length = 13 + 6 := by rw [← hos.2.2.2.2.1, List.length_map]; exact hshape.spPt
      exact claimsAt_real24 (Ti := Circuit) (L := L6) hok hg.tyLay hreg.1 hreg.2 rfl
        hz2 hone2 hmo hshape.ry (by simpa only [commitInputs24.1] using hc.w) hot hos hlk hpT hpS rp


end Deployed

#print axioms nodeDecision24

end Lvm6.Node.T24
