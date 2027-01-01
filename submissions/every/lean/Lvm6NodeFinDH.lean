-- Wave 1A (RideH1 + FROB6 + P17 WHIR): `hdec` on the deployed Wave 1A circuit (`dec_of_node_deployedH`).
import Lvm6NodeFinCH
import Lvm6NodeSignedSlotsH
import Lvm6NodeFinSH
import Lvm6NodeFinH
import Lvm6NodeTailHP
import Lvm6VGuardAtH
import Lvm6VGuard6H
import Lvm6StmtH
import Lvm6NodeFactsAtH

set_option autoImplicit false
set_option maxRecDepth 25000

local notation "PH" => Lvm6.Q.planOfH Lvm6.P17H

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay

/-- `V_S`'s header length at the Wave 1A schedule: 824 bytes. -/
theorem hdrLen_toVH : V.hdrLen (toVH P17H) = 824 := rfl

/-- The Wave 1A header view is the leader's (`P17H` and `P17` share `phiVars` and the header length). -/
theorem hdrOf6H_eq (π : ByteArray) : hdrOf6H π = hdrOf6 π := by
  unfold hdrOf6H hdrOf6
  rw [hdrLen_toVH, show V.hdrLen (toV P17) = 824 from rfl]
  rfl

theorem planOfH_get0 : (PH).getD 0 default = ⟨.q0, 7⟩ := rfl

theorem planOfH_get1 : (PH).getD 1 default = ⟨.fs 0 0, seedLen P17⟩ := rfl

theorem planOfH_two : 2 ≤ (PH).length := by
  simp [planOfH]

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

/-- **The Wave 1A reassembled proof is `HDR ‖ BODY`**. -/
theorem bl_reassembleH (tr : Trace) : ∃ rest, bl (reassemble6 PH tr) = Lvm6.Q.hdrOf6 tr ++ rest := by
  rw [reassemble6, bl_mk]
  have h := bodyTo_PH_from tr ((PH).length - 2)
  rwa [show (PH).length - 2 + 2 = (PH).length by have := planOfH_two; omega] at h

end Lvm6.Node

namespace Lvm6.Node.Hdr

open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm6.Q

/-- **The typed run's inputs are the cells' at the Wave 1A header**. -/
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

/-- **The root lanes are the stream's header cells at Wave 1A**. -/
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
open Lvm6.RideH1 (RidePreOut ridePrefixH1 stackedClaimsH1)
open Lvm6.RideH1.Q (RidePreOutC RidePreRep preFrobItems)
open Lvm6.QC.Frob6 (FrobPhC frobEnd6 batchOnly6 frobBundle placeCFrob layFrobEnd6 layBatchOnly6)
open Multiproof.SmallCaps

/-! ## Wave 1A CC tail (`ccGIH_tail`, `htail_finH`, `dec_finH`) -/

private theorem frobPhaseGen_hs {c : Ctx} {M : Mem} (gRing : ℕ) (vTc vSc : C2) (vs : List C2) (a : ℕ) (gate : Cell) :
    HsA c M (QC.Frob6.frobPhaseGen gRing vTc vSc vs a gate) fun fp ↦
      fp.mu = ld2 (a + 1) ∧
      fp.rls = (List.range 6).map (fun i ↦ (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i))) ∧
      fp.lam = ld2 (a + 92) ∧
      ∀ (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2) (st : List StackClaim6),
        ev2 M vTc = vT → ev2 M vSc = vS → st.map (·.2) = vs.map (ev2 M) →
        let rls := fp.rls.map (fun p ↦ (ev2 M p.1, ev2 M p.2))
        let fcl := (frobBundle ptT omT vT ptS omS vS (ev2 M fp.mu) rls).claim
        ev2 M fp.frobVal = fcl.2 ∧
        ev2 M fp.batchVal = (Ring.batch (ev2 M fp.lam) (placeCFrob fcl st)).2 := by
  unfold QC.Frob6.frobPhaseGen
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦
    hs_bind (hs_g2Mul _ vSc vTc) fun c0 hc0 ↦
    hs_bind (QC.Frob6.hs_valFoldG hz 64 _ c0) fun vF hvF ↦
    hs_bind (QC.hs_hornerG hz _ (placeCFrob vF vs)) fun vB hvB ↦ hs_pure ?_)
  refine ⟨rfl, rfl, rfl, fun ptT omT vT ptS omS vS st hvT hvS hst ↦ ?_⟩
  dsimp only [QC.Frob6.frob6Cells]
  set rlsC := (List.range 6).map (fun i ↦ (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i)))
  set rls := rlsC.map (fun p ↦ (ev2 M p.1, ev2 M p.2))
  have hvF_eq : ev2 M vF = (frobBundle ptT omT vT ptS omS vS (ev2 M (ld2 (a + 1))) rls).claim.2 := by
    unfold frobBundle Lvm6.FrobK.FrobB.claim
    rw [Lvm6.FrobK.FrobB.halves_c]
    simp only [Lvm6.FrobK.FrobB.merge, Lvm6.FrobK.sliceB]
    have hmap : (rlsC.map (fun p ↦ (p.1.val M, p.2.val M))).map
        (fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)) = rls := by
      simp only [rls, List.map_map]; rfl
    show FE2.toE2 (vF.val M) = _
    rw [hvF, Lvm6.FrobK.toE2_valFoldF, hmap, hc0, FE2.toE2_add, FE2.fe2_mul_eq]
    change Lvm6.FrobK.valFold 64 rls (ev2 M (ld2 (a + 1)) * ev2 M vSc + ev2 M vTc) = _
    rw [hvT, hvS, add_comm]
  have hvB_eq : ev2 M vB = (Ring.batch (ev2 M (ld2 (a + 92)))
      (placeCFrob (frobBundle ptT omT vT ptS omS vS (ev2 M (ld2 (a + 1))) rls).claim st)).2 := by
    simp only [Ring.batch]
    have hm : (placeCFrob (frobBundle ptT omT vT ptS omS vS (ev2 M (ld2 (a + 1))) rls).claim st).map (·.2) =
        (placeCFrob vF vs).map (ev2 M) := by
      simp only [placeCFrob, List.map_append, List.map_cons, List.map_take, List.map_drop, hvF_eq, hst]
    rw [← List.length_map (f := fun x : StackClaim6 ↦ x.2), Lvm6.QC.dotF_powersF, hm]
    show FE2.toE2 (vB.val M) = _
    rw [hvB, Lvm6.QC.toE2_polyEvalF, ← Lvm6.QD.map_ev2]
    rfl
  exact ⟨hvF_eq, hvB_eq⟩

/-- **The Wave 1A CC part (`ccGIH I B gate`) at a memory**: `frobPhaseGen` + P17 WHIR (`lev0`, `lev1`, `glue`, `fin`). -/
theorem ccGIH_tail {c : Ctx} {M : Mem} (I : Dep.InpH) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (Dep.ccGIH I B gate) fun _ ↦ ∃ (fp : FrobPhC)
        (l0 l1 : List QC.RndC × QC.TailOutC × List (List C2)) (s1 s2 : C2),
      fp.mu = ld2 (I.aFrob + 1) ∧
      fp.rls = (List.range 6).map (fun i ↦ (ld2 (I.aFrob + 10 + 12 * i), ld2 (I.aFrob + 13 + 12 * i))) ∧
      fp.lam = ld2 (I.aFrob + 92) ∧
      (∀ (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2) (st : List StackClaim6),
        ev2 M I.vT = vT → ev2 M I.vS = vS → st.map (·.2) = I.vs.map (ev2 M) →
        let rls := fp.rls.map (fun p ↦ (ev2 M p.1, ev2 M p.2))
        let fcl := (frobBundle ptT omT vT ptS omS vS (ev2 M fp.mu) rls).claim
        ev2 M fp.frobVal = fcl.2 ∧
        ev2 M fp.batchVal = (Ring.batch (ev2 M fp.lam) (placeCFrob fcl st)).2) ∧
      QC.RunsO M (QC.layRounds (P17.lvl 0).gFold 5 (I.aL 0) ++ QC.layTail 5 16 5 27 (P17.lvl 0) (QC.wdOf 0)
          Whir.mid0.ht Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (I.aL 0 + 27 * 5))
        (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd
          Whir.mid0.i 5 Whir.mid0.vals)
        (fun out ↦ QC.LevelRep M (l0.1, l0.2.1) out ∧ QC.WsRep M l0.2.1.ps l0.2.2 18) ∧ l0.1.length = 5 ∧
      QC.RunsO M (QC.layRounds (P17.lvl 1).gFold 4 (I.aL 1) ++ QC.layTail 4 12 3 20 (P17.lvl 1) (QC.wdOf 1)
          Whir.mid1.ht Whir.mid1.wd (P17.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd
          Whir.mid1.i 4 Whir.mid1.vals)
        (fun out ↦ QC.LevelRep M (l1.1, l1.2.1) out ∧ QC.WsRep M l1.2.1.ps l1.2.2 14) ∧ l1.1.length = 4 ∧
      GlueStep (ko := 16) (t := 27) (n := 2 ^ 25) M fp.batchVal s1 l0.1 l0.2.1 ∧
      GlueStep (ko := 12) (t := 20) (n := 2 ^ 24) M s1 s2 l1.1 l1.2.1 ∧
      ∀ (cs : List Ring.Claim) (Pre : Mem → Prop) (lam : E2),
        List.Forall₂ (fun G cl ↦ QC.ClaimAt Pre cl G) (Dep.claimGsFrob I fp) cs → (∀ M, Pre M → ev2 M fp.lam = lam) →
        Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)) →
        ∀ (rs0 rs1 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 27 (2 ^ 25))
          (o1 : Whir.TailOut E2 12 20 (2 ^ 24)), rs0.length = 5 → rs1.length = 4 → ∀ σ : E2,
          QC.RunsO M (QC.layFin 261 2 15 8 (P17.lvl 2) 64 12 20 2 5 (I.aL 2))
            (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin lam cs rs0 rs1 o0 o1) σ)
            fun out ↦ (Pre M ∧ QC.LevRep M l0.1 l1.1 rs0 rs1 l0.2.1 l1.2.1 o0 o1 l0.2.2 l1.2.2) →
              ev2 M s2 = σ → out = true := by
  unfold Dep.ccGIH
  refine hsA_bind (frobPhaseGen_hs P17.gRing I.vT I.vS I.vs I.aFrob gate) fun fp ⟨hμ, hrls, hlam, hval⟩ ↦ ?_
  refine hsA_bind (hsA_and (lev0_hsA I.toInp B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate))
    fun l0 h0 ↦ ?_
  refine hsA_bind (hsA_and (lev1_hsA I.toInp B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate))
    fun l1 h1 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 16) (t := 27) (n := 2 ^ 25) fp.batchVal l0.1 l0.2.1) fun s1 g1 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 12) (t := 20) (n := 2 ^ 24) s1 l1.1 l1.2.1) fun s2 g2 ↦ ?_
  refine hsA_bind (QC.hsA_pi fun cs ↦ QC.hsA_pi fun Pre ↦ QC.hsA_pi fun lam ↦ QC.hsA_pi fun hGs ↦
    QC.hsA_pi fun hlc ↦ QC.hsA_pi fun hma ↦ fin_hsA (Dep.bOf B 2) cs (Dep.claimGsFrob I fp) lam fp.lam Pre hGs hlc
      hma l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2 (P17.lvl 2) 64 (I.aL 2) s2 gate hg) fun _ hf ↦
    hsA_pure ⟨fp, l0, l1, s1, s2, hμ, hrls, hlam, hval, h0.1, h0.2, h1.1, h1.2, g1, g2, hf⟩

section P18tH

variable {ws : List Word} (hw : hashedLen6 PH ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (logicalMemH M).k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 PH ws)

local notation "πWH" => reassemble6 PH (decode6 PH ws)

include hw hM hpow in
/-- **`dec_of_split_layeredH`'s `htail`** from `ccGIH` at inputs `I` with `inpDH`'s lanes. -/
theorem htail_finH {I : Dep.InpH} (hfrob : I.aFrob = Dep.inpDH.aFrob) (hlev : ∀ j, I.aL j = Dep.inpDH.aL j)
    {inst : Hdr → Ty.TyInst6} {P : RidePreOut → Prop}
    {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (Dep.ccGIH I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    (hval : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ p, P p →
      ev2 M I.vT = p.trBc.v ∧ ev2 M I.vS = p.spBc.v ∧
      (c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st).map (·.2) =
        I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ p, P p →
      ∀ (fp : FrobPhC) (μ : E2) (rls : List (E2 × E2)),
        ev2 M fp.mu = μ → fp.rls.map (fun q ↦ (ev2 M q.1, ev2 M q.2)) = rls → fp.rls.length = 6 →
        ClaimsAtH I M fp
          (placeCFrob (frobBundle p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v μ rls).claim
            (c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st))) :
    ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      ∀ p, P p →
        ∃ μ rls fcl lam cl,
          afterV (frobEnd6 p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v) (segFrobEndH ws) =
            some (.ret (μ, rls, fcl)) ∧
          afterV (batchOnly6 P17.gRing fcl
              (c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st))
              (segBatchH ws) = some (.ret (lam, cl)) ∧
          afterV (Whir.whirP cl) (segOH ws) = some (.ret true) := by
  intro c0 hc0 p hp
  obtain ⟨fp, l0, l1, s1, s2, hμC, hrlsC, hlamC, hvalF, h0, n0, h1, n1, g1, g2, hF⟩ :=
    ccGIH_tail I Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨⟨pF, nF, eF⟩, ⟨pB, nB, eB⟩⟩ := frob_parts_layeredH hw hM hpow
  obtain ⟨pW, eW⟩ := openingSlots_layeredH hw hM hpow
  have hfrob' : I.aFrob = aFrobH := hfrob.trans ccLanesBH_spec.1
  have hbatch' : I.aFrob + 82 = aBatchH := by rw [hfrob', aBatchH_eq]
  rw [← hfrob'] at pF eF
  rw [← hbatch'] at pB eB
  rw [layO_eqH, ← hlev 0, ← hlev 1, ← hlev 2] at pW eW
  obtain ⟨⟨μ, rls, fcl⟩, hEnd, hμE, hrlsE, hfclE⟩ :=
    afterV_of_runsO (QC.Frob6.runsO_frobEnd6 M p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v I.aFrob)
      pF nF eF
  set st := c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st
  obtain ⟨⟨lam, cl⟩, hBat, hlamE, hclE⟩ :=
    afterV_of_runsO (QC.Frob6.runsO_batchOnly6 M P17.gRing (by decide) fcl st (I.aFrob + 82))
      pB nB eB
  dsimp only at hμE hrlsE hfclE hlamE hclE
  have hμEq : ev2 M fp.mu = μ := by rw [hμC, hμE]
  have hrlsEq : fp.rls.map (fun q ↦ (ev2 M q.1, ev2 M q.2)) = rls := by
    rw [hrlsC, hrlsE, List.map_map]; rfl
  have hrlsLen : fp.rls.length = 6 := by rw [hrlsC, List.length_map, List.length_range]
  have hlamEq : ev2 M fp.lam = lam := by
    rw [hlamC, hlamE, show I.aFrob + 82 + 10 = I.aFrob + 92 by omega]
  obtain ⟨hvT, hvS, hstV⟩ := hval c0 hc0 p hp
  obtain ⟨-, hBatchV⟩ := hvalF p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v st hvT hvS hstV
  have hclEq : cl = Ring.batch (ev2 M fp.lam)
      (placeCFrob (frobBundle p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v μ rls).claim st) := by
    rw [hclE, hlamEq, hfclE]
  have hvEq : ev2 M fp.batchVal = cl.2 := by
    rw [hclEq, hBatchV, hμEq, hrlsEq]
  have hC := hcl c0 hc0 p hp fp μ rls hμEq hrlsEq hrlsLen
  have hWr := whir_runsO (ev2 M fp.lam) _ (· = M) rfl l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2
    n0 n1 _ _ _ h0 h1 fp.batchVal s1 s2 (by rw [← hclEq]; exact hvEq) g1 g2
    (hF _ (· = M) (ev2 M fp.lam) hC.1 (fun _ h ↦ h ▸ rfl) hC.2)
  rw [← hclEq] at hWr
  exact ⟨μ, rls, fcl, lam, cl, hEnd, hBat, whir_afterV hWr pW eW (rowsF_segOH ws)⟩

include hw hM hpow in
/-- **V1's Wave 1A decision from the node at inputs `I`** with `inpDH`'s lanes. -/
theorem dec_finH {I : Dep.InpH} (hfrob : I.aFrob = Dep.inpDH.aFrob) (hlev : ∀ j, I.aL j = Dep.inpDH.aL j)
    {inst : Hdr → Ty.TyInst6} {vk : Digest} {P : RidePreOut → Prop}
    (hPre : Runs M (layItems preFrobItems aTreeH)
      (ridePrefixH1 (inst (hdrOf6H πWH)).Ti (inst (hdrOf6H πWH)).pw (inst (hdrOf6H πWH)).acc (rowsBK2 Bh 3471 3936)) P)
    {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (Dep.ccGIH I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    (hval : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ p, P p →
      ev2 M I.vT = p.trBc.v ∧ ev2 M I.vS = p.spBc.v ∧
      (c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st).map (·.2) =
        I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) → ∀ p, P p →
      ∀ (fp : FrobPhC) (μ : E2) (rls : List (E2 × E2)),
        ev2 M fp.mu = μ → fp.rls.map (fun q ↦ (ev2 M q.1, ev2 M q.2)) = rls → fp.rls.length = 6 →
        ClaimsAtH I M fp
          (placeCFrob (frobBundle p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v μ rls).claim
            (c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st))) :
    F6H inst (fun _ cl ↦ Whir.whirP cl) P17H vk πWH (accOfH P17H πWH (decode6 PH ws)) = true :=
  dec_of_split_layeredH hw hM hpow hPre (htail_finH hw hM hpow hfrob hlev hcc hg hval hcl)

end P18tH

/-- **Claim 0 at the Wave 1A cells, on the layered memory**. -/
theorem claim0At_layeredH {M : Mem} {ws : List Word} (size : hashedLen6 PH ≤ 8 * ws.length)
    (view : ∀ j < ws.length, (logicalMemH M).k j = Lvm.QLink.laneK ws j) (work : PowLanes6 PH ws)
    (c0 : StackClaim6) (pass : afterV (commit6 P17H) (segCH ws) = some (.ret c0)) :
    (∀ X, eqPt (Dep.inpDH.z0.map (ev2 M)) X = c0.1 X) ∧ [c0.2] = Dep.inpDH.y0.map (ev2 M) := by
  have h := claim0AtH size view work c0 pass
  have fixedZ : Dep.inpDH.z0.all fixedC2H = true := by
    unfold Dep.inpDH Dep.geoDH Dep.lanesDH
    rw [Lvm6.planOfH_P17H_eq, Lvm6.sched6H_P17H_eq]
    decide +kernel
  have fixedY : Dep.inpDH.y0.all fixedC2H = true := by
    unfold Dep.inpDH Dep.geoDH Dep.lanesDH
    rw [Lvm6.planOfH_P17H_eq, Lvm6.sched6H_P17H_eq]
    decide +kernel
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [← eval2Map_originalH M Dep.inpDH.z0 fixedZ]
    exact h.1 x
  · rw [← eval2Map_originalH M Dep.inpDH.y0 fixedY]
    exact h.2

/-! ## The decision on the deployed Wave 1A circuit -/

open Lvm6.Node.Dep
open Lvm.QSig Lvm.QLink LeanVM.Protocol

/-- **`hdec` from the node's runs on the deployed Wave 1A circuit**. -/
theorem dec_of_node_deployedH {B : V.TyBase6} (o : V.StaticOk6H B) {L : Lvm.M3.Lay} (hL : L = Ty.L6)
    {x : Hdr} {p : Column L.nuMain × Column L.nuRec} {ws : List Word} {N : ℕ} {vk : RecursionFast.Digest}
    (hOk : OkAt (ctxOf B.Ti.Q) (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p) (famQ6H B.Ti.lay) ⟨nK, 0⟩)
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
    (hx : x.accIn.1.length = Ty.phiVarsE) (hacc : Ty.AccOkE B.Ti (V.accFix x))
    (hshape : OutShapeH (n6H B.Ti.lay ⟨nK, 0⟩).1) :
    F6H (V.inst6H B o) V.whirV P17H vk (reassemble6 PH (semanticTraceH ws))
      (accOfH P17H (reassemble6 PH (semanticTraceH ws)) (semanticTraceH ws)) = true := by
  set M := memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p with hMdef
  have hok : B.Ti.Ok := ⟨o.lay, o.one⟩
  have hl := famQ6H_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 PH ≤ 8 * ws.length := by rw [rawStreamSizeH, hwl]; decide
  have physSize : hashedLen6 signedPlanH ≤ 8 * ws.length := by rw [signedGeometryH, ← rawStreamSizeH]; exact size
  have rawSize : hashedLen6 planP17H ≤ 8 * ws.length := by rw [← planOfH_P17H_eq]; exact size
  have rawDecode : decode6 PH (canonicalWordsH ws) = semanticTraceH ws := by
    rw [planOfH_P17H_eq]
    exact canonicalWordsH_decode ws physSize rawSize
  have cwSize : hashedLen6 PH ≤ 8 * (canonicalWordsH ws).length := by simpa using size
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
  have prefixCells : ∀ j < 114, M.k (lay6.sb + j) = laneK (canonicalWordsH ws) j := by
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
  have hN6 := famQ6H_node hOk
  have eo : node6EH B.Ti (pubCOfH B.Ti.lay) ainC yInC ownC ownYC gateC = n6H B.Ti.lay := by
    rw [n6H, node6EH_congr (Ti := B.Ti) (Ti' := tiOfH B.Ti.lay) rfl]
  rw [eo] at hN6
  have hz : M.k zC = 0 := by
    show (B.Ti.lay.cst? zC).getD _ = 0
    simp [Lvm.Typed.Lay.cst?, o.node.cst]
  have hTyIn := Hdr.tyIn_hdrH B.Ti linked hdr.1 prefixCells hz
  have hprom := Hdr.promise_pub (o.node.pub : PubCells B.Ti) L x p hx hacc
  have hpub : ∀ j < 2 ^ 10, (pubCOfH B.Ti.lay (QD.pubBase B.Ti + j)).val M =
      FE.ofK (QD.pwOf B.Ti (hdrBytes (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws)))))
        (QD.pubBase B.Ti + j)) := by
    intro j _
    have hpw := congrFun hTyIn.pw (QD.pubBase B.Ti + j)
    have hsame : pubCOfH B.Ti.lay (QD.pubBase B.Ti + j) = pubCOf B.Ti.lay (QD.pubBase B.Ti + j) := rfl
    rw [hsame, ← hpw]
    unfold pubCOf
    dsimp only
    split_ifs <;> rfl
  have hain : ainC.length = Ty.phiVarsE := by simp [ainC]; rfl
  have hown : ownC.length = Ty.phiVarsE := by simp [ownC]; rfl
  have hhar := node6EH_har B.Ti hok o.tyLay
    (QD.pwOf B.Ti (hdrBytes (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws))))))
    (pubCOfH B.Ti.lay) hpub ainC yInC ownC ownYC hain hown hprom gateC hg (c := ctxOf B.Ti.Q)
  rw [eo] at hhar
  have hPre : Runs M (layItems preFrobItems aTreeH)
      (ridePrefixH1 (V.inst6H B o (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws))))).Ti
        (V.inst6H B o (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws))))).pw
        (V.inst6H B o (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws))))).acc
        (rowsBK2 Bh 3471 3936))
      (RidePreRep M (n6H B.Ti.lay ⟨nK, 0⟩).1) := by
    have h1 := hhar ⟨nK, 0⟩ hN6.1 hN6.2
    show Runs M (layItems preFrobItems aTreeH)
      (ridePrefixH1 B.Ti (QD.pwOf B.Ti (hdrBytes (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws))))))
        (V.accFix (hdrOf6H (reassemble6 PH (decode6 PH (canonicalWordsH ws))))) (rowsBK2 Bh 3471 3936)) _
    rw [← hTyIn.acc]
    exact h1
  have hCC := (famQ6H_parts hOk).2.2.2.2
  unfold ccGoH at hCC
  obtain ⟨hP1, hP2⟩ := Dep.ok_bind' hCC
  obtain ⟨hz2, hone2, htv⟩ := hs_ccPreH (c := ctxOf B.Ti.Q) (M := M) _ _ hP1.1
  refine dec_finH cwSize memoryView work (by simp only [Dep.inpRealH])
    (fun _ ↦ by simp only [Dep.InpH.aL, Dep.inpRealH]) hPre hP2 hg
    (fun c0 hc0' v hv ↦ ?_) (fun c0 hc0' v hv fp μ rls hμ hrls hrlsL ↦ ?_)
  · refine ⟨by simpa only [Dep.inpRealH] using hv.htrBc.2.2, by simpa only [Dep.inpRealH] using hv.hspBc.2.2, ?_⟩
    exact vals_realH hshape hz2 htv (claim0At_layeredH cwSize memoryView work c0 hc0').2
      (Hdr.rootLanes_hdrH linked prefixCells) hv
  · exact claimsAt_realH hok o.tyLay o.node.regCom o.node.regKs hshape.ry
      (claim0At_layeredH cwSize memoryView work c0 hc0').1 hv hμ hrls hrlsL

/-- **`dec_of_node_deployedH`'s conclusion at the stack's pair is `DecAtH`**. -/
theorem decAtH_of_dec {B : V.TyBase6} (o : V.StaticOk6H B) (x : Hdr) (q : Stack)
    (h : F6H (V.inst6H B o) V.whirV P17H
      (digAt (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q)).k sigI.vk)
      (reassemble6 PH (semanticTraceH (wsOf (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q)))))
      (accOfH P17H
        (reassemble6 PH (semanticTraceH (wsOf (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q)))))
        (semanticTraceH (wsOf (memTi B.Ti Ty.L6 (QD.pwOf B.Ti (hdrBytes x)) (Ty.toPair q))))) = true) :
    Asm.DecAtH (V.inst6H B o) V.whirV B x q :=
  h

end Lvm6.Node.Fin
