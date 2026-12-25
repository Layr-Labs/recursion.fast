-- New for lvm6 (WP NODE5a). `NodeFacts6`'s decision `hdec` on the deployed circuit: `dec_fin` at CC's real inputs
-- from the node's runs (`node6E_har`, `famQ6_parts`, `ccPre`, `mbPre`), the guard, and named residual facts.
import Lvm6NodeFinC
import Lvm6NodeFinH
import Lvm6NodeFinZ
import Lvm6NodeTailHP
import Lvm6NodeSignedSlots
import Lvm6RideChain
import Lvm6Node2
import Lvm6NodeFin2

/-!
# `hdec` on the deployed circuit (WP NODE5a)

**`dec_of_node_deployed`**: on a memory where the deployed circuit's rows hold (`OkAt … (famQ6 B.Ti.lay)`), with
`NodeFacts6`'s other hypotheses (`childLink6`'s inputs, the PoW rows), the guard (`staticOk6 B`), the node's header
`x` (flag on, `pw` its public words, `AccOkE` of its accumulator), V1's decision `F6` at the instance map
`inst6 B hB` holds. The proof composes `famQ6_link` (`hw`, `LinkOk6`, the child header's magic), `powLanes6_of_rows`
(`hpow`), `node6E_har` at `famQ6_node` (the phase runs; `hY` by `tyIn_hdr`, `promise_pub`, `typedRun_hdr`),
`famQ6_parts` + `ccPre`/`mbPre`'s HARs (CC at `inpReal`), and `dec_fin` with `claimsAt_real`, `vals_real`.

Claim 0 (`Split.claim0At`) and the root lanes (`Hdr.rootLanes_hdr`) are proved. Stage 2 (M-c7l, B4): the ride run
(`node6E2_har` → `rideSlots_eq` → `rideRun_hdr`) is `dec_fin`'s `hRide` with `Pr := RideRep B.Ti M (n6 …).1`; the
ride output's cells are read through `outOfRide` (`spRep_outOfRide`, `linkRep_outOfRide`, `tyClaims_outOfRide`).
`hshape` (`OutShape (outOfRide (n6 B.Ti.lay ⟨nK, 0⟩).1)`) is discharged by its user with `outShape_n6`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters Lvm.QSig Lvm.QLink LeanVM.Protocol

open Multiproof.SmallCaps

local notation "πW" ws => reassemble6 P6 (semanticTrace ws)

theorem claim0At_layered {M : Mem} {ws : List Word} (size : hashedLen6 P6 ≤ 8*ws.length)
    (view : ∀ j < ws.length, (logicalMem M).k j = laneK ws j) (work : PowLanes6 P6 ws)
    (c0 : StackClaim6) (pass : afterV (commit6 P17) (segC ws) = some (.ret c0)) :
    Claim0At M c0 := by
  have h := Split.claim0At size view work c0 pass
  have fixedZ : inpD.z0.all fixedC2 = true := by decide +kernel
  have fixedY : inpD.y0.all fixedC2 = true := by decide +kernel
  refine ⟨fun x => ?_, ?_⟩
  · rw [← eval2Map_original M inpD.z0 fixedZ]
    exact h.w x
  · rw [← eval2Map_original M inpD.y0 fixedY]
    exact h.v

/-! ## The ride output read through `outOfRide` (generic in the cells) -/

theorem treeRep_outOfRide {M : Mem} {o : Lvm6.QR.RideOutC} {t : K.TreeOut} (h : TreeRep M o.1 t) :
    TreeRep M (Lvm6.Node2.outOfRide o).tree t := h

theorem spRep_outOfRide {M : Mem} (o : Lvm6.QR.RideOutC) :
    SpRep M (Lvm6.Node2.outOfRide o).sp (Lvm6.K.RideP.spOutOf (Lvm6.QR.RStV M o.2)) := by
  unfold SpRep
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem linkRep_outOfRide {M : Mem} (o : Lvm6.QR.RideOutC) :
    LinkRep M (Lvm6.Node2.outOfRide o).link (Lvm6.K.RideP.linkOf (Lvm6.QR.RStV M o.2)) := by
  unfold LinkRep
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem tyClaims_outOfRide {M : Mem} (Ti : Ty.TInst6) (o : Lvm6.QR.RideOutC) :
    Ty.claimsOnStack (Ty.typedClaimsE Ti (Lvm6.QR.RStV M o.2).ry (Lvm6.QR.RStV M o.2).rv) =
      Ty.claimsOnStack (tyClaims Ti M (Lvm6.Node2.outOfRide o)) := rfl

/-- **`hdec` from the node's runs on the deployed circuit.** -/
theorem dec_of_node_deployed {B : V.TyBase6} (hB : V.staticOk6 B = true) {L : Lvm.M3.Lay} (hL : L = Ty.L6)
    {x : Hdr} {p : Column L.nuMain × Column L.nuRec} {ws : List Word} {N : ℕ} {vk : RecursionFast.Digest}
    -- the rows of the deployed circuit (`segs_of_tgoodE`)
    (hOk : OkAt (ctxOf B.Ti.Q) (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p) (famQ6 B.Ti.lay) ⟨nK, 0⟩)
    -- `NodeFacts6`'s `childLink6` inputs and PoW rows
    (hin : QIn6 physicalPlan opensP17 lay6 ws (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p)) (hwl : ws.length = 2 ^ 16)
    (hinj : GInj N) (hN : (ctxOf B.Ti.Q).cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hfl : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigI.flag = 1)
    (hks : SigKSin sigI (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK, 0⟩)).1.1
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hfl' : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigIl.flag = 1)
    (hksL : SigKSinC sigIl (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK, 0⟩)).1.2.pa
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p))
    (hrows : PowRowsHold B.Ti.lay (B.Ti.zOf L (QD.pwOf B.Ti (hdrBytes x)) p.1 p.2))
    -- the node's own accumulator (the A23 promise)
    (hx : x.accIn.1.length = Ty.phiVarsE) (hacc : Ty.AccOkE B.Ti (V.accFix x))
    -- residual facts
    (hshape : OutShape (Lvm6.Node2.outOfRide (n6 B.Ti.lay ⟨nK, 0⟩).1)) :
    F6RV Multiproof.SmallCaps2.vS2 (Lvm6.K.RideP.phasesRW (V.inst6 B hB)) P17 vk
      (πW ws) (accOfV Multiproof.SmallCaps2.vS2 (πW ws) (semanticTrace ws)) = true := by
  set M := memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p with hMdef
  have hS := V.staticOk6_ok hB
  have hok : B.Ti.Ok := ⟨hS.lay, hS.one⟩
  -- `childLink6`: the stream's length, the link, the child header's magic
  have hl := famQ6_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 P6 ≤ 8*ws.length := by rw [rawStreamSize, hwl]; decide
  have physSize : hashedLen6 signedPlan ≤ 8*ws.length := by rwa [signedGeometry, ← rawStreamSize]
  have rawSize : hashedLen6 Lvm6.Plan2.planP2 ≤ 8*ws.length := by simpa only [← Lvm6.Plan2.plan2S_eq] using size
  have rawDecode : decode6 P6 (canonicalWords ws) = semanticTrace ws := by
    change decode6 Lvm6.Plan2.plan2S _ = _
    rw [Lvm6.Plan2.plan2S_eq]
    exact canonicalWords_decode ws physSize rawSize
  have cwSize : hashedLen6 P6 ≤ 8*(canonicalWords ws).length := by simpa using size
  have hM : ∀ j < ws.length, M.k j = laneK ws j := fun j hj ↦ by
    have e := hin.stream j (by rw [hwl] at hj; exact hj)
    rwa [show lay6.sb + j = j by simp [lay6, sbC]] at e
  have memoryView := logicalMem_view hM (by rw [hwl]; decide)
  have hpow : PowLanes6 P6 ws := powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have work := canonicalPowLanes size hpow
  have linked : LinkOk6 P6 (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)) := by
    rw [rawDecode]
    change LinkOk6 Lvm6.Plan2.plan2S _ _
    rw [Lvm6.Plan2.plan2S_eq]
    exact hl.1.2.1
  have hdr : ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)) := by
    rw [rawDecode, signedChildHeader]
    unfold physicalTrace
    rw [← physicalPlan_eq]
    exact hl.2.1
  have prefixCells : ∀ j < 114, M.k (lay6.sb+j) = laneK (canonicalWords ws) j := by
    intro j hj
    have bound : j < (canonicalWords ws).length := by rw [canonicalWords_length, hwl]; omega
    have equality := memoryView j bound
    change M.k (physicalWord j) = _ at equality
    rw [wordBeforeOpenings (by omega)] at equality
    simpa [lay6, sbC] using equality
  rw [← rawDecode]
  have hg : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [show M.k (pbC + 1) = 1 from hfl]
    rfl
  -- the node's families: `node6E`'s runs at `n6`'s output
  have hN6 := famQ6_node hOk
  have eo : Lvm6.Node2.node6E2 B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gateC = n6 B.Ti.lay := by
    rw [n6, Lvm6.Node.Dep.node6E2_congr (Ti := B.Ti) (Ti' := tiOf B.Ti.lay) rfl]
  rw [eo] at hN6
  have hain : ainC.length = Ty.phiVarsE := by simp [ainC]; rfl
  have hown : ownC.length = Ty.phiVarsE := by simp [ownC]; rfl
  have hhar := Lvm6.Node2.node6E2_har B.Ti hok hS.tyLay (pubCOf B.Ti.lay) ainC yInC ownC ownYC hain hown gateC hg
    (c := ctxOf B.Ti.Q)
  rw [eo] at hhar
  -- M-c7j: `hhar`'s stage-2 form replaces stage 1's `⟨hT, hSp, hK, -, hTy⟩` (B4: `Fin.dec_fin` on `RideRep`).
  -- the typed run at the child's header (`hY`)
  have hz : M.k zC = 0 := by
    show (B.Ti.lay.cst? zC).getD _ = 0
    simp [Lvm.Typed.Lay.cst?, hS.node.cst]
  have hTyIn := Hdr.tyIn_hdr B.Ti linked hdr.1 prefixCells hz
  have hprom := Hdr.promise_pub (hS.node.pub : PubCells B.Ti) L x p hx hacc
  -- CC on the real inputs: `ccPre`, then `ccGI (inpReal …)`
  have hCC := (famQ6_parts hOk).2.2.2.2
  unfold ccGo at hCC
  obtain ⟨hP1, hP2⟩ := Dep.ok_bind' hCC
  obtain ⟨hz2, hone2, htv⟩ := hs_ccPre (c := ctxOf B.Ti.Q) (M := M) _ _ hP1.1
  -- B4 (M-c7l): the ride run at the child's header is `dec_fin`'s `hRide` (`Pr := RideRep B.Ti M (n6 …).1`)
  have hrun0 := (hhar ⟨nK, 0⟩ hN6.1 hN6.2).2 hprom
  rw [Lvm6.Node2.rideSlots_eq] at hrun0
  have hrun := Lvm6.Node2.rideRun_hdr hTyIn hrun0
  -- the ride output's cells represent the sponge batch's and the link's outputs and the typed claims
  have hSp6 := spRep_outOfRide (M := M) (n6 B.Ti.lay ⟨nK, 0⟩).1
  have hLk6 := linkRep_outOfRide (M := M) (n6 B.Ti.lay ⟨nK, 0⟩).1
  have hty6 := tyClaims_outOfRide (M := M) B.Ti (n6 B.Ti.lay ⟨nK, 0⟩).1
  refine dec_fin cwSize memoryView work (lanesOf_inpReal _ B.Ti.lay _ _ _)
    (Φ := Lvm6.K.RideP.phasesRW (V.inst6 B hB)) (inst := V.inst6 B hB) rfl rfl rfl rfl
    (Pr := Lvm6.QR.RideRep B.Ti M (n6 B.Ti.lay ⟨nK, 0⟩).1) ?_ hP2 hg ?_ ?_ ?_
  · rw [Lvm6.Node2.hdrOfV_eq]
    exact hrun
  · intro r hr
    obtain ⟨hT, e1, e2⟩ := hr
    have hs := hsh_real hshape (treeRep_outOfRide hT) hSp6
    rw [e1, e2, spS_claims_length, typed_len]
    refine ⟨hs.1, ?_, by norm_num⟩
    simp only [SP.spS, List.length_append, hs.2]
    rfl
  · intro c0 hc0' r hr
    obtain ⟨hT, e1, e2⟩ := hr
    rw [e1, e2, hty6, Lvm6.Node2.hdrOfV_eq]
    exact vals_real hshape hz2 htv (claim0At_layered cwSize memoryView work c0 hc0').v
      (Hdr.rootLanes_hdr linked prefixCells) (treeRep_outOfRide hT) hSp6 hLk6
  · intro c0 hc0' r hr rp
    obtain ⟨hT, e1, e2⟩ := hr
    rw [e1, e2, hty6]
    have hsh := hsh_real hshape (treeRep_outOfRide hT) hSp6
    exact claimsAt_real hok hS.tyLay hS.node.regCom hS.node.regKs hz2 hone2 hshape.ry
      (claim0At_layered cwSize memoryView work c0 hc0').w (treeRep_outOfRide hT) hSp6 hLk6 hsh.1 hsh.2 rp

end Lvm6.Node.Fin

#print axioms Lvm6.Node.Fin.dec_of_node_deployed
