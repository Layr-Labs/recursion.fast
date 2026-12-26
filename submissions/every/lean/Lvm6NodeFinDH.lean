-- New for every H(0) (Δ6 step 4): `hdec` on the deployed H(0) circuit, the twin of `Lvm6NodeFinD`'s
-- `dec_of_node_deployed` (route D), with `Lvm6NodeFin`'s `htail_fin`/`dec_fin` and the header lemmas at H(0).
-- Δ6 swap: the leader modules named here as sources (`Lvm6NodeFinD`) were removed in the swap.
import Lvm6NodeFinCH
import Lvm6NodeSignedSlotsH
import Lvm6NodeFinSH
import Lvm6NodeFinH
import Lvm6NodeTailHP
import Lvm6VGuardAtH
import Lvm6VGuard6H
import Lvm6StmtH
import Lvm6NodeFactsAtH

/-!
# `hdec` on the deployed H(0) circuit (Δ6 step 4, route D)

**`dec_of_node_deployedH`** (`dec_of_node_deployed` at H(0)): on a memory where the deployed H(0) circuit's rows
hold (`OkAt … (famQ6H B.Ti.lay)`), with the H(0) forms of `NodeFacts6H`'s other hypotheses (`childLink6`'s inputs
over `physicalPlanH`/`opensP17H`, `Q_sig`'s bits at `pSH`, the PoW rows at `powAnsH`), the H(0) guard's facts
`o : StaticOk6H B` and the node's header `x` (`AccOkE` of its accumulator), V1's H(0) decision `F6H` at V's phases
for the instance map `inst6H B o` (`V.typedV`, `ringPhase6`, `V.whirV`, as `Stmt.node6VH_deployed` names them)
holds on the H(0) reassembly of the H(0) semantic trace. At `L = L6`, `p = toPair q`, `ws = wsOf M`,
`vk = digAt M.k sigI.vk` its conclusion is `Asm.DecAtH (V.typedV (V.inst6H B o)) ringPhase6 V.whirV B x q`
(`decAtH_of_dec`). Left as a hypothesis, as in the leader: `OutShape (n6H B.Ti.lay ⟨nK, 0⟩).1` (`outShape_n6H`).

The pieces, with the leader's names plus `H`: `tyIn_hdrH`, `rootLanes_hdrH` (the header's words at the stream
cells, over `planOfH P17H`), `htail_finH`, `dec_finH` (CC at inputs with `inpDH`'s lanes), `claim0At_layeredH`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

local notation "PH" => Lvm6.Q.planOfH Lvm6.P17H

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay

/-- `V_S`'s header length at the H(0) schedule: 824 bytes. -/
theorem hdrLen_toVH : V.hdrLen (toVH P17H) = 824 := rfl

/-- The H(0) header view is the leader's (`P17H` and `P17` share `phiVars` and the header length). -/
theorem hdrOf6H_eq (π : ByteArray) : hdrOf6H π = hdrOf6 π := by
  unfold hdrOf6H hdrOf6
  rw [hdrLen_toVH, show V.hdrLen (toV P17) = 824 from rfl]
  rfl

theorem planOfH_get0 : (PH).getD 0 default = ⟨.q0, 7⟩ := by
  rw [Split.planOfH_eq]; rfl

theorem planOfH_get1 : (PH).getD 1 default = ⟨.fs 0 0, seedLen P17⟩ := by
  rw [Split.planOfH_eq]; rfl

theorem planOfH_two : 2 ≤ (PH).length := by
  rw [Split.planOfH_eq]; simp [SplitAt.planAt]

theorem seed_sizeH {c : Digest} {tr : Trace} (hL : LinkOk6 PH c tr) : (qOf tr 1).size = 856 := by
  have h := (hL.2 1 (by rw [hL.1]; exact planOfH_two)).1
  rw [h, planOfH_get1]
  rfl

theorem hdrOf6_lengthH {c : Digest} {tr : Trace} (hL : LinkOk6 PH c tr) : (Lvm6.Q.hdrOf6 tr).length = 824 := by
  rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, seed_sizeH hL]

theorem bodyTo_PH_two (tr : Trace) : bodyTo tr PH 2 = Lvm6.Q.hdrOf6 tr := by
  rw [bodyTo_succ, bodyTo_succ, planOfH_get0, planOfH_get1]
  simp [bodyTo, contrib6, Lvm6.Q.hdrOf6]

theorem bodyTo_PH_from (tr : Trace) : ∀ j, ∃ rest, bodyTo tr PH (j + 2) = Lvm6.Q.hdrOf6 tr ++ rest
  | 0 => ⟨[], by rw [bodyTo_PH_two, List.append_nil]⟩
  | j + 1 => by
    obtain ⟨r, hr⟩ := bodyTo_PH_from tr j
    exact ⟨r ++ _, by rw [show j + 1 + 2 = (j + 2) + 1 by omega, bodyTo_succ, hr, List.append_assoc]⟩

/-- **The H(0) reassembled proof is `HDR ‖ BODY`** (`bl_reassemble` at H(0)). -/
theorem bl_reassembleH (tr : Trace) : ∃ rest, bl (reassemble6 PH tr) = Lvm6.Q.hdrOf6 tr ++ rest := by
  rw [reassemble6, bl_mk]
  have h := bodyTo_PH_from tr ((PH).length - 2)
  rwa [show (PH).length - 2 + 2 = (PH).length by have := planOfH_two; omega] at h

end Lvm6.Node

namespace Lvm6.Node.Hdr

open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm6.Q

/-- **The typed run's inputs are the cells' at the H(0) header** (`tyIn_hdr` at H(0)). -/
theorem tyIn_hdrH (Ti : Ty.TInst6) {M : Mem} {ws : List Word} {c : Digest}
    (hL : LinkOk6 PH c (decode6 PH ws)) (hm : (Lvm6.Q.hdrOf6 (decode6 PH ws)).take 8 = Lvm6.Q.magic6)
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) (hz : M.k Dep.zC = 0) :
    TyIn M Ti (Lvm6.Node.hdrOf6H (reassemble6 PH (decode6 PH ws))) := by
  set H := Lvm6.Q.hdrOf6 (decode6 PH ws) with hH
  have hlen : H.length = 824 := hdrOf6_lengthH hL
  have hx : Lvm6.Node.hdrOf6H (reassemble6 PH (decode6 PH ws)) = hdrView P17 H := by
    obtain ⟨rest, hr⟩ := bl_reassembleH (decode6 PH ws)
    show hdrView P17H ((Lvm.Replay.bl (reassemble6 PH (decode6 PH ws))).take (V.hdrLen (toVH P17H))) = _
    rw [hr, show V.hdrLen (toVH P17H) = H.length by rw [hlen]; rfl, List.take_left]
    rfl
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ ((PH).getD 1 default).len := by
      rw [planOfH_get1]
      simp only [seedLen, hdrLen, cdConsts_P17.1]
      omega
    have hj : Dep.hdrW l < 114 := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := PH) (ws := ws) (by rw [planOfH_get0]) planOfH_two hk]
  have hl8 : H.length = hdrLen P17 := by rw [hlen, hdrLen_P17]
  have hm' : H.take 8 = V.magic6 := hm
  rw [hx]
  refine ⟨?_, ?_⟩
  · have e := pwOf_of_cells P17 Ti H hl8 hm' (fun l ↦ if l < 103 then M.k (Dep.sbC + Dep.hdrW l) else M.k Dep.zC)
      (fun l hl ↦ by
        rw [hdrLen_P17] at hl
        simp only [show l < 103 by omega, ite_true]
        exact hcell l (by omega))
      (fun l hl ↦ by
        rw [hdrLen_P17] at hl
        simp only [show ¬ l < 103 by omega, ite_false, hz])
    rw [← e]
    funext y
    have hb : QD.pubBase (Dep.tiOf Ti.lay) = QD.pubBase Ti := rfl
    simp only [Dep.pubCOf, hb]
    by_cases h : y - QD.pubBase Ti < 103 <;> simp only [h, ite_true, ite_false] <;> rfl
  · have hv : (hdrView P17 H).accIn.1.length = Ty.phiVarsE := by
      simp only [hdrView, List.length_map, List.length_range, cdConsts_P17.1]
      decide
    rw [accFix_eq _ hv, ← accIn_of_cells P17 H M (Dep.sbC + Dep.hdrW 0) (fun l h1 h2 ↦ by
      rw [← hdrW_add]
      exact hcell l (by simp only [hdrAccW, cdConsts_P17.1] at h2; omega))]
    simp only [Dep.ainC, Dep.yInC, List.map_map, Function.comp_def, cdConsts_P17.1]
    refine Prod.ext ?_ ?_
    · show List.map _ _ = List.map _ _
      apply List.map_congr_left
      intro i _
      rw [hdrW_add]
      rfl
    · show QK.ev2 M (Q2.ld2 (Dep.sbC + Dep.hdrW (15 + 86))) = _
      rw [hdrW_add]
      rfl

/-- **The root lanes are the stream's header cells at H(0)** (`rootLanes_hdr` at H(0)). -/
theorem rootLanes_hdrH {M : Mem} {ws : List Word} {c : Digest} (hL : LinkOk6 PH c (decode6 PH ws))
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) :
    Fin.RootLanes M (Lvm6.Node.hdrOf6H (reassemble6 PH (decode6 PH ws))).h := by
  set H := Lvm6.Q.hdrOf6 (decode6 PH ws) with hH
  have hlen : H.length = 824 := hdrOf6_lengthH hL
  have hx : Lvm6.Node.hdrOf6H (reassemble6 PH (decode6 PH ws)) = hdrView P17 H := by
    obtain ⟨rest, hr⟩ := bl_reassembleH (decode6 PH ws)
    show hdrView P17H ((Lvm.Replay.bl (reassemble6 PH (decode6 PH ws))).take (V.hdrLen (toVH P17H))) = _
    rw [hr, show V.hdrLen (toVH P17H) = H.length by rw [hlen]; rfl, List.take_left]
    rfl
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ ((PH).getD 1 default).len := by
      rw [planOfH_get1]
      simp only [seedLen, hdrLen, cdConsts_P17.1]
      omega
    have hj : Dep.hdrW l < 114 := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := PH) (ws := ws) (by rw [planOfH_get0]) planOfH_two hk]
  intro m hm
  rw [hx, Dep.hdrLaneC_eq]
  show K.ofLane (dLane (rdD H 24) m) = FK.toBF64 (M.k (Dep.sbC + Dep.hdrW (3 + m)))
  rw [hcell (3 + m) (by omega)]
  show K.ofLane (dLane (rdD H 24) m) = K.ofLane (K.lane (FK.toBF64 (QSig.w64 (le8 H (8 * (3 + m))).toUInt64)))
  rw [lane_toBF64]
  congr 1
  refine word_ext fun k hk ↦ ?_
  rw [byteOf_dLane _ _ hk, byteOf_le8 _ _ hk]
  have h32 : 8 * m + k < 32 := by omega
  simp only [rdD, Lvm.FS.dg, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h32,
    dite_true, Option.getD_some, getD_drop']
  congr 1
  omega

end Lvm6.Node.Hdr

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Multiproof.SmallCaps

/-! ## CC's tail and the decision at inputs with `inpDH`'s lanes -/

section P18tH

variable {ws : List Word} (hw : hashedLen6 PH ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (logicalMemH M).k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 PH ws)

local notation "πWH" => reassemble6 PH (decode6 PH ws)

include hw hM hpow in
/-- **`dec_of_split_layeredH`'s `htail`** from the CC part at inputs `I` with `inpDH`'s lanes (`htail_fin` at
H(0)): the per-tuple facts at the commitment's claim `c0` only. -/
theorem htail_finH {I : Dep.Inp} (hring : I.aRing = Dep.inpDH.aRing) (hlev : ∀ j, I.aL j = Dep.inpDH.aL j)
    {c : Ctx} {pc : Ptr}
    (hcc : Dep.OkAt c M (terminalCc I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os →
      Pl lk → Py oy →
      [List.ofFn (K.toS 18 (hdrOf6H πWH).h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hdrOf6H πWH).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) =
          I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os →
      Pl lk → Py oy → ∀ rp : QC.RingPhC,
      ClaimsAt I M rp [(K.toS 18 (hdrOf6H πWH).h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 (hdrOf6H πWH).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy))) :
    ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6H πWH).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17H.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17H [t.slices, s.slices] (stackedOf c0 t s ty)) (segRH ws) = some (.ret cl) ∧
        afterV (Whir.whirP cl) (segOH ws) = some (.ret true) := by
  intro c0 hc0 ot os lk oy hot hos hlk hoy
  obtain ⟨rp, l0, l1, s1, s2, hR, h0, n0, h1, n1, g1, g2, hF⟩ :=
    ccG_tail I Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨pR, nR, eR⟩ := ringSlots_layeredH hw hM hpow
  obtain ⟨pW, eW⟩ := openingSlots_layeredH hw hM hpow
  have hring' : I.aRing = aRingH := hring.trans ccLanesBH_spec.1
  rw [← hring'] at pR eR
  rw [layO_eqH, ← hlev 0, ← hlev 1, ← hlev 2] at pW eW
  refine htail_of_cc hR pR nR eR pW eW (rowsF_segOH ws) hsh hty
    (fun ot os lk oy a b c d ↦ hval c0 hc0 ot os lk oy a b c d) (fun ot os lk oy a b c d cl hrep ↦ ?_) ot os lk oy
    hot hos hlk hoy
  have hC := hcl c0 hc0 ot os lk oy a b c d rp
  exact whir_of_ring hrep (· = M) rfl l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2
    n0 n1 _ _ _ h0 h1 s1 s2 g1 g2
    (hF _ (· = M) (ev2 M rp.lam) hC.gad (fun _ h ↦ h ▸ rfl) hC.ma)

include hw hM hpow in
/-- **V1's H(0) decision from the node at inputs `I`** with `inpDH`'s lanes (`dec_fin` at H(0)):
`dec_of_split_layeredH` with `htail_finH`. -/
theorem dec_finH {I : Dep.Inp} (hring : I.aRing = Dep.inpDH.aRing) (hlev : ∀ j, I.aL j = Dep.inpDH.aL j)
    {tyOf : Hdr → Lvm6.Ty.TyInst6} {vk : Digest} {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hT : Runs M (layItems (treeItemsH 18) aTreeH) (K.treeProgH 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSpH) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLinkH) (ksLinkProgE2 12 10 (rowsBK2 Bh 3471 3936)) Pl)
    (hY : Runs M (layItems Lvm6.QD.tyItems aTyH)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6H πWH)).Ti L (tyOf (hdrOf6H πWH)).pw (tyOf (hdrOf6H πWH)).acc) Py)
    {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (terminalCc I Dep.ccbC Dep.gateC) pc)
    (hg : Dep.gateC.val M = 1)
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os →
      Pl lk → Py oy →
      [List.ofFn (K.toS 18 (hdrOf6H πWH).h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hdrOf6H πWH).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) =
          I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os →
      Pl lk → Py oy → ∀ rp : QC.RingPhC,
      ClaimsAt I M rp [(K.toS 18 (hdrOf6H πWH).h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 (hdrOf6H πWH).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy))) :
    F6H (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ringPhase6 (fun _ cl ↦ Whir.whirP cl) P17H vk πWH
      (accOfH P17H πWH (decode6 PH ws)) = true :=
  dec_of_split_layeredH hw hM hpow hL hT hS hK hY (htail_finH hw hM hpow hring hlev hcc hg hsh hty hval hcl)

end P18tH

/-- **Claim 0 at the H(0) cells, on the layered memory** (`claim0At_layered` at H(0)): `claim0AtH` on
`logicalMemH M`, moved to `M` by the fixed cells of `inpDH.z0`, `inpDH.y0`. -/
theorem claim0At_layeredH {M : Mem} {ws : List Word} (size : hashedLen6 PH ≤ 8*ws.length)
    (view : ∀ j < ws.length, (logicalMemH M).k j = Lvm.QLink.laneK ws j) (work : PowLanes6 PH ws)
    (c0 : StackClaim6) (pass : afterV (commit6 P17H) (segCH ws) = some (.ret c0)) :
    (∀ X, eqPt (Dep.inpDH.z0.map (ev2 M)) X = c0.1 X) ∧ [c0.2] = Dep.inpDH.y0.map (ev2 M) := by
  have h := claim0AtH size view work c0 pass
  have fixedZ : Dep.inpDH.z0.all fixedC2H = true := by decide +kernel
  have fixedY : Dep.inpDH.y0.all fixedC2H = true := by decide +kernel
  refine ⟨fun x => ?_, ?_⟩
  · rw [← eval2Map_originalH M Dep.inpDH.z0 fixedZ]
    exact h.1 x
  · rw [← eval2Map_originalH M Dep.inpDH.y0 fixedY]
    exact h.2

/-! ## The decision on the deployed H(0) circuit -/

open Lvm6.Node.Dep
open Lvm.QSig Lvm.QLink LeanVM.Protocol

/-- **`hdec` from the node's runs on the deployed H(0) circuit** (`dec_of_node_deployed` at H(0)). -/
theorem dec_of_node_deployedH {B : V.TyBase6} (o : V.StaticOk6H B) {L : Lvm.M3.Lay} (hL : L = Ty.L6)
    {x : Hdr} {p : Column L.nuMain × Column L.nuRec} {ws : List Word} {N : ℕ} {vk : RecursionFast.Digest}
    -- the rows of the deployed H(0) circuit
    (hOk : OkAt (ctxOf B.Ti.Q) (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p) (famQ6H B.Ti.lay) ⟨nK, 0⟩)
    -- `NodeFacts6H`'s `childLink6` inputs and PoW rows
    (hin : QIn6 physicalPlanH opensP17H lay6 ws (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p))
    (hwl : ws.length = 2 ^ 16)
    (hinj : GInj N) (hN : (ctxOf B.Ti.Q).cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hfl : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigI.flag = 1)
    (hks : SigKSin sigI (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pSH B.Ti.lay ⟨nK, 0⟩)).1.1
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hfl' : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigIl.flag = 1)
    (hksL : SigKSinC sigIl (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pSH B.Ti.lay ⟨nK, 0⟩)).1.2.pa
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlanH lay6 opensP17H
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p))
    (hrows : PowRowsHoldAt powAnsH B.Ti.lay (B.Ti.zOf L (QD.pwOf B.Ti (hdrBytes x)) p.1 p.2))
    -- the node's own accumulator (the A23 promise)
    (hx : x.accIn.1.length = Ty.phiVarsE) (hacc : Ty.AccOkE B.Ti (V.accFix x))
    -- residual facts
    (hshape : OutShape (n6H B.Ti.lay ⟨nK, 0⟩).1) :
    F6H (V.typedV (V.inst6H B o)) ringPhase6 V.whirV P17H vk (reassemble6 PH (semanticTraceH ws))
      (accOfH P17H (reassemble6 PH (semanticTraceH ws)) (semanticTraceH ws)) = true := by
  set M := memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p with hMdef
  have hok : B.Ti.Ok := ⟨o.lay, o.one⟩
  -- `childLink6`: the stream's length, the link, the child header's magic
  have hl := famQ6H_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 PH ≤ 8*ws.length := by rw [rawStreamSizeH, hwl]; decide
  have physSize : hashedLen6 signedPlanH ≤ 8*ws.length := by rw [signedGeometryH, ← rawStreamSizeH]; exact size
  have rawSize : hashedLen6 planP17H ≤ 8*ws.length := by rw [← planOfH_P17H_eq]; exact size
  have rawDecode : decode6 PH (canonicalWordsH ws) = semanticTraceH ws := by
    rw [planOfH_P17H_eq]
    exact canonicalWordsH_decode ws physSize rawSize
  have cwSize : hashedLen6 PH ≤ 8*(canonicalWordsH ws).length := by simpa using size
  have hM : ∀ j < ws.length, M.k j = laneK ws j := fun j hj ↦ by
    have e := hin.stream j (by rw [hwl] at hj; exact hj)
    rwa [show lay6.sb + j = j by simp [lay6, sbC]] at e
  have memoryView := logicalMemH_view hM (by rw [hwl]; decide)
  have hpow : PowLanes6 PH ws := powLanes6H_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have work := canonicalPowLanesH size hpow
  have linked : LinkOk6 PH (digAt M.k sigI.cL) (decode6 PH (canonicalWordsH ws)) := by
    rw [rawDecode, planOfH_P17H_eq]
    exact hl.1.2.1
  have hdr : ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 PH (canonicalWordsH ws)) := by
    rw [rawDecode, signedChildHeaderH]
    unfold physicalTraceH
    rw [← physicalPlanH_eq]
    exact hl.2.1
  have prefixCells : ∀ j < 114, M.k (lay6.sb+j) = laneK (canonicalWordsH ws) j := by
    intro j hj
    have bound : j < (canonicalWordsH ws).length := by rw [canonicalWordsH_length, hwl]; omega
    have equality := memoryView j bound
    change M.k (physicalWordH j) = _ at equality
    rw [wordBeforeOpeningsH (by omega)] at equality
    simpa [lay6, sbC] using equality
  rw [← rawDecode]
  have hg : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [show M.k (pbC + 1) = 1 from hfl]
    rfl
  -- the node's families: `node6EH`'s runs at `n6H`'s output
  have hN6 := famQ6H_node hOk
  have eo : node6EH B.Ti (pubCOfH B.Ti.lay) ainC yInC ownC ownYC gateC = n6H B.Ti.lay := by
    rw [n6H, node6EH_congr (Ti := B.Ti) (Ti' := tiOfH B.Ti.lay) rfl]
  rw [eo] at hN6
  have hain : ainC.length = Ty.phiVarsE := by simp [ainC]; rfl
  have hown : ownC.length = Ty.phiVarsE := by simp [ownC]; rfl
  have hhar := node6EH_har B.Ti hok o.tyLay L (pubCOfH B.Ti.lay) ainC yInC ownC ownYC hain hown gateC hg
    (c := ctxOf B.Ti.Q)
  rw [eo] at hhar
  obtain ⟨hT, hSp, hK, -, hTy⟩ := hhar ⟨nK, 0⟩ hN6.1 hN6.2
  -- the typed run at the child's header (`hY`)
  have hz : M.k zC = 0 := by
    show (B.Ti.lay.cst? zC).getD _ = 0
    simp [Lvm.Typed.Lay.cst?, o.node.cst]
  have hTyIn := Hdr.tyIn_hdrH B.Ti linked hdr.1 prefixCells hz
  have hprom := Hdr.promise_pub (o.node.pub : PubCells B.Ti) L x p hx hacc
  have hY := Hdr.typedRun_hdr hTyIn (hTy hprom)
  -- CC on the real inputs: `ccPre`, then `ccGI (inpRealH …)`
  have hCC := (famQ6H_parts hOk).2.2.2.2
  unfold ccGoH at hCC
  obtain ⟨hP1, hP2⟩ := Dep.ok_bind' hCC
  obtain ⟨hz2, hone2, htv⟩ := hs_ccPre (c := ctxOf B.Ti.Q) (M := M) _ _ hP1.1
  refine dec_finH cwSize memoryView work (by simp only [Dep.inpRealH])
    (fun _ ↦ by simp only [Dep.Inp.aL, Dep.inpRealH]) hL hT hSp hK hY hP2 hg
    (fun ot os hot hos ↦ hsh_real hshape hot hos) (fun oy hoy ↦ by subst hoy; exact hty_real B.Ti _)
    (fun c0 hc0' ot os lk oy hot hos hlk hoy ↦ ?_) (fun c0 hc0' ot os lk oy hot hos hlk hoy rp ↦ ?_)
  · subst hoy
    exact vals_realH hshape hz2 htv (claim0At_layeredH cwSize memoryView work c0 hc0').2
      (Hdr.rootLanes_hdrH linked prefixCells) hot hos hlk
  · subst hoy
    have hsh := hsh_real hshape hot hos
    exact claimsAt_realH hok o.tyLay o.node.regCom o.node.regKs hz2 hone2 hshape.ry
      (claim0At_layeredH cwSize memoryView work c0 hc0').1 hot hos hlk hsh.1 hsh.2 rp

/-- **`dec_of_node_deployedH`'s conclusion at the stack's pair is `DecAtH`** at V's phases for `inst6H B o`. -/
theorem decAtH_of_dec {B : V.TyBase6} (o : V.StaticOk6H B) (x : Hdr) (q : Stack)
    (h : F6H (V.typedV (V.inst6H B o)) ringPhase6 V.whirV P17H
      (digAt (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q)).k sigI.vk)
      (reassemble6 PH (semanticTraceH (wsOf (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q)))))
      (accOfH P17H
        (reassemble6 PH (semanticTraceH (wsOf (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q)))))
        (semanticTraceH (wsOf (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q))))) = true) :
    Asm.DecAtH (V.typedV (V.inst6H B o)) ringPhase6 V.whirV B x q :=
  h

end Lvm6.Node.Fin
