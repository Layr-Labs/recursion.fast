import G3RPlan
import T24Core

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace Lvm6.V.T24

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V R9T24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

/-- The parent word-field normalization works at every GKR shape. -/
theorem tw_layerSh (sh : KShape) (logSteps step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6Sh sh logSteps step c.dec) (fLayerSh sh logSteps step c) := by
  unfold Lvm6.K.layer6Sh fLayerSh
  refine tw_bind (tw_e2Reads _) fun product ↦ ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s ↦ ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF sh logSteps step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG sh logSteps step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp ↦ ?_
    refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv ↦ ?_
    exact tw_layerTail c s vp.2 lv hlv

theorem tw_layersSh (sh : KShape) (logSteps : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.K.layers6Sh sh logSteps steps c.dec) (fLayersSh sh logSteps steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layerSh sh logSteps step c) fun c' ↦ tw_layersSh sh logSteps steps c'

theorem fFirstSh_dec (sh : KShape) (inst seg lanes output : List FE2) (committed : FE2) :
    (fFirstSh sh inst seg lanes output committed).dec =
      firstClaimSF sh (inst.map FE2.toE2) (seg.map FE2.toE2) (lanes.map FE2.toE2) (output.map FE2.toE2)
        (FE2.toE2 committed) := by
  simp only [fFirstSh, LClaim.dec, WRep.dec, firstClaimSF, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take,
    List.map_drop, List.map_append]

theorem vf_bind_assoc {α β γ : Type} (p : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind p f) g = VF.bind p (fun a ↦ VF.bind (f a) g) := by
  funext π tr
  simp only [VF.bind, Option.bind_assoc]

theorem vf_pure_bind {α β : Type} (a : α) (f : α → VF β) : VF.bind (VF.pure a) f = f a := rfl

/-- The tree step returns just the verifier-visible column and slice claims. -/
def treeCols24 (κ : ℕ) (h : Digest) (v : HeadV24) : List (List E2 × E2) :=
  (List.range 4).map (fun m ↦ (v.2.1 ++ [0] ++ bitsF m 6,
      v.2.2.1.getD m 0 + eqAtF v.2.1 0 * algebraMap K E2 (v.1.getD m 0))) ++
    (List.range 4).map (fun m ↦ (v.2.1 ++ [0] ++ bitsF (4 + m) 6, v.2.2.1.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 6, algebraMap K E2 (K.ofLane (dLane h m))))

def treeColsOut24 (κ : ℕ) (h : Digest) (t : TreeOut24) : Lvm6.TreeOut :=
  ⟨⟨t.en.pt, fun z ↦ t.en.s.getD z 0⟩, (treeCols24 κ h t.v).map fun (p, v) ↦ (fun q ↦ eqPt p q, v)⟩

def treeProgS24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if treeShapeOK24 sh && decide (sh.M = sh.logN + 7) && decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28) then
    treeProg24 (sh.logN + 1) >>= fun out ↦ pure (treeColsOut24 (sh.logN + 1) x.h out)
  else VerifierProgram.fail

theorem tw_treeCols24 (κ : ℕ) (h : Digest) :
    TwinF TreeSF.dec (treeProg24 κ >>= fun t ↦ pure (treeColsOut24 κ h t))
      (VF.bind (fTreeProg24 κ) fun out ↦ VF.pure (toSF24 κ h out)) := by
  simp only [treeProg24, treeHeadProg24, bind_assoc, pure_bind, fTreeProg24, vf_bind_assoc, vf_pure_bind]
  refine tw_bind (tw_kReads 4) fun δ ↦ tw_bind (tw_gPoint _ _) fun ρ ↦ tw_bind (tw_e2Reads 8) fun dd ↦
    tw_bind (tw_e2Sample _) fun u ↦ tw_bind (tw_e2Reads 21) fun o' ↦ tw_bind (tw_gPoint _ _) fun lp ↦ ?_
  simp only [id]
  have hstart := fFirstSh_dec Shape.tape (u :: ρ) [] lp (oLowF u dd ++ o') 0
  simp only [List.map_cons, List.map_nil, List.map_append, map_oLowF, FE2.toE2_zero] at hstart
  rw [show firstClaim24 (δ, ρ.map FE2.toE2, dd.map FE2.toE2, FE2.toE2 u, o'.map FE2.toE2, lp.map FE2.toE2) =
    (fFirstSh Shape.tape (u :: ρ) [] lp (oLowF u dd ++ o') 0).dec from hstart.symm]
  refine tw_bind (tw_layersSh Shape.tape κ (List.range 24) _) fun claim ↦ ?_
  rw [← toKF_dec claim]
  refine tw_bind (tw_treeEnd6 (κ - 4) (toKF claim)) fun en ↦ tw_pure ?_
  have hA : ∀ k : K, tE (algebraMap K FE2 k) = algebraMap K E2 k := toE2_algebraMap
  simp only [toSF24, TreeSF.dec, treeColsF24, treeColsOut24, treeCols24, EndOutF.dec, pcDec,
    List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, ← coe_tE, map_add,
    map_mul, map_zero, map_eqAtF, map_getD, map_bitsF tE, hA]

theorem tw_treeProgS24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    TwinF TreeSF.dec (treeProgS24 sh x) (fTreeProgS24 sh x) := by
  unfold treeProgS24 fTreeProgS24
  split
  · exact tw_treeCols24 _ _
  · intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.V.T24
