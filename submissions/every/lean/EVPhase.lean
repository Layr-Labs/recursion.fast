import EVReplayComplete
import Lvm6NodeTailHP
import Lvm6NodeFinMA
import Lvm6PQ2Bridge
import Lvm6NodeSlots
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge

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

/-! ## Part 2. `Claim0At`, `RootLanes`, `OutShape` for EV10 (zero dependency on legacy `Lvm6NodeSplit`) -/

structure OutShapeEV (o : Lvm6.QR.EV.RideOutEV) : Prop where
  treePt : o.tree.pt.length = 18 + 4
  treeS : o.tree.s.length = 64
  spPt : o.d.enPt.length = 12 + 8
  spS : o.d.enS.length = 65
  spV : o.d.v.length = 25
  vals : o.d.vals.length = 4
  ry : o.d.ry.length = Lvm.Typed.yVars

structure Claim0AtEV (M : Mem) (c0 : StackClaim6) : Prop where
  w : ∀ X, eqPt (Dep.inpD.z0.map (ev2 M)) X = c0.1 X
  v : [c0.2] = Dep.inpD.y0.map (ev2 M)

def RootLanesEV (M : Mem) (h : Digest) : Prop :=
  ∀ m < 4, K.ofLane (dLane h m) = kv M (Dep.hdrLaneC (3 + m))

open Lvm6.FrobK Lvm6.QC
theorem hs_frobPhaseGen_val {c : Ctx} {M : Mem} (gRing : ℕ) (vTc vSc : C2) (vs : List C2)
    (a : ℕ) (gate : Cell) (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2)
    (st : List StackClaim6)
    (hvT : ev2 M vTc = vT) (hvS : ev2 M vSc = vS) (hst : st.map (·.2) = vs.map (ev2 M)) :
    Hs c M (frobPhaseGen gRing vTc vSc vs a gate) fun fp =>
      fp = frob6Cells a fp.frobVal fp.batchVal ∧
      ev2 M fp.batchVal = (Ring.batch (ev2 M (ld2 (a + 92)))
        (placeCFrob (frobBundle ptT omT vT ptS omS vS (ev2 M (ld2 (a + 1)))
          ((List.range 6).map fun i => (ev2 M (ld2 (a + 10 + 12 * i)),
            ev2 M (ld2 (a + 13 + 12 * i))))).claim st)).2 := by
  unfold frobPhaseGen
  refine hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Mul _ vSc vTc) fun c0 hc0 =>
    hs_bind (hs_valFoldG hz 64 _ c0) fun vF hvF =>
    hs_bind (QC.hs_hornerG hz _ (placeCFrob vF vs)) fun vB hvB => hs_pure ⟨rfl, ?_⟩
  set rls := (List.range 6).map fun i => (ev2 M (ld2 (a + 10 + 12 * i)), ev2 M (ld2 (a + 13 + 12 * i)))
  have hvF_eq : ev2 M vF = (frobBundle ptT omT vT ptS omS vS (ev2 M (ld2 (a + 1))) rls).claim.2 := by
    unfold frobBundle FrobB.claim
    rw [FrobB.halves_c]
    simp only [FrobB.merge, sliceB]
    have hmap : (((List.range 6).map fun i => (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i))).map
        (fun p => (p.1.val M, p.2.val M))).map (fun p => (FE2.toE2 p.1, FE2.toE2 p.2)) = rls := by
      simp only [rls, List.map_map]; rfl
    show FE2.toE2 (vF.val M) = _
    rw [hvF, toE2_valFoldF, hmap, hc0, FE2.toE2_add, FE2.fe2_mul_eq]
    change valFold 64 rls (ev2 M (ld2 (a + 1)) * ev2 M vSc + ev2 M vTc) = _
    rw [hvT, hvS, add_comm]
  simp only [Ring.batch]
  have hm : (placeCFrob (frobBundle ptT omT vT ptS omS vS (ev2 M (ld2 (a + 1))) rls).claim st).map (·.2) =
      (placeCFrob vF vs).map (ev2 M) := by
    simp only [placeCFrob, List.map_append, List.map_cons, List.map_take, List.map_drop, hvF_eq, hst]
  rw [← List.length_map (f := fun x : StackClaim6 => x.2), dotF_powersF, hm]
  show FE2.toE2 (vB.val M) = _
  rw [hvB, toE2_polyEvalF, ← map_ev2]
  rfl

end Lvm6.Node2.EV.CCHar
