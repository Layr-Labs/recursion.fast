import SixCheckpointPrograms
import Lvm6QKFollow

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK Lvm6.Ride
open Lvm6 (Item rep rnd Op opsOf opsOf_append)

/-- The last Keccak layer returns the wire and product-tree outputs as well as the new Keccak claim. -/
structure LayerExit where
  claim : KClaim E2
  wirePoint : List E2
  wireValue : E2
  leafPoint : List E2
  leafValue : E2

def layerThree (h : ℕ) (cl : KClaim E2) (carry wireMul treeMul : E2)
    (rootPoint treePrefix : List E2) : VerifierProgram LayerExit :=
  e2Sample gC1 >>= fun join ↦
  packRoundsN gC3 cl.point (cl.value + iotaSB h 3 cl + join * carry) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 2 none) >>= fun first ↦
  WeightedFamily.treeLastW (join * treeMul) rootPoint (treePrefix ++ first.1) first.2 >>= fun leaf ↦
  sumcheckE2 gC3 leaf.1 3 (List.replicate 6 none) >>= fun middle ↦
  e2Read >>= fun wfin ↦
  sumcheckE2 gC3 (middle.2 + join * wireMul * wfin) 3 (List.replicate 1 none) >>= fun last ↦
  let point := first.1 ++ middle.1 ++ last.1
  positionTail cl.weights point vp.2 last.2 >>= fun tail ↦
  pure ⟨tail, first.1 ++ middle.1, wfin, leaf.2.1, leaf.2.2⟩

/-- Query and read schedule. The last of the nine quadratic rounds follows the wiring end value. -/
def layerThreeItems (h : ℕ) : List Item :=
  [.G 1] ++ (rep (h + 3) (rnd 2 2) ++ (rep 2 (rnd 2 2) ++ (treeLastItems ++
    (rep 6 (rnd 2 2) ++ ([.E 1] ++ (rep 1 (rnd 2 2) ++ ([.E 2] ++ [.G 3])))))))

private theorem tail_follows (L : List V.Lev) (w p pt : List E2) (v : E2) :
    Lvm6.QK.FollowsQ (fun c : KClaim E2 ↦ c.point = pt) (positionTail w p pt v)
      (opsOf L [.E 2] ++ opsOf L [.G 3]) := by
  unfold positionTail positionPivot
  exact FollowsQ.bind (fq_e2Reads L 2) fun _ _ ↦ (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ rfl

theorem layerThree_follows (L : List V.Lev) (h : ℕ) (cl : KClaim E2)
    (hp : cl.point.length = h + 3) (carry wireMul treeMul : E2) (rootPoint treePrefix : List E2) :
    Lvm6.QK.FollowsQ (fun out : LayerExit ↦ out.claim.point.length = h + 3 ∧ out.wirePoint.length = 8 ∧
        out.leafPoint.length = rootPoint.length + 1)
      (layerThree h cl carry wireMul treeMul rootPoint treePrefix) (opsOf L (layerThreeItems h)) := by
  unfold layerThreeItems
  simp only [opsOf_append]
  unfold layerThree
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hp])) fun vp hv ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 2 _) fun first hf ↦ ?_
  refine FollowsQ.bind (WeightedFamily.fq_treeLastW L _ _ _ _) fun leaf hl ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 6 _) fun middle hm ↦ ?_
  refine FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 1 _) fun last _ ↦ ?_
  refine (tail_follows L _ _ vp.2 _).bind_ret fun tail ht ↦ ?_
  exact ⟨by simpa [ht] using hv.trans hp, by simp [hf, hm], hl⟩

/-- Four-layer program, with no slot rounds after the input claim. -/
def layers (phi : List E2 → E2) (h : ℕ) (rx ry : List E2) (claim : KClaim E2) (yA yB : E2) :
    VerifierProgram (KClaim E2 × RideOut × AccOut) :=
  layers6MultiA phi h rx ry claim yA yB >>= fun previous ↦
  let (priorClaim, (wireX, gamma, wireY), carry, wireMul, (treeMul, rootPoint, treePrefix),
    (lam, hosts, accPoint)) := previous
  layerThree h priorClaim carry wireMul treeMul rootPoint treePrefix >>= fun out ↦
  pure (out.claim, ⟨wireX, gamma, wireY ++ out.wirePoint, out.wireValue⟩,
    ⟨lam, hosts, accPoint, out.leafPoint, out.leafValue⟩)

end Lvm6.KBB.Six
