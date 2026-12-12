import G3RPlan
import T24Core
import Lvm6QKFollow

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace R9T24

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack Lvm6.QK
open Lvm6.K (gRho gU gSeg layer6Sh layers6Sh)
open Lvm6 (P18 Item rep rnd Follows opsOf opsOf_append)

variable (L : List Lvm6.V.Lev)

theorem fq_layer24 (κ step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = κ - 1 - 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 1 - 3)
      (layer6Sh Shape.tape κ step cl) (opsOf L (P18.layer (κ - 1))) := by
  rw [layer_items]
  simp only [opsOf_append]
  unfold layer6Sh layerTailE2N
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_layers24 (κ : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = κ - 1 - 3 →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 1 - 3) (layers6Sh Shape.tape κ steps cl)
      (opsOf L (rep steps.length (P18.layer (κ - 1))))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, rep_succ, opsOf_append]
    exact FollowsQ.bind (fq_layer24 L κ s cl hpt) fun c hc ↦ fq_layers24 κ steps c hc

/-- The logical tree follows the exact R10 tree transcript. -/
theorem treeProg24_follows (κ : ℕ) (hκ : 2 ≤ κ) : Follows (treeProg24 κ) (opsOf L (treeItems24 κ)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [show treeItems24 κ = [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++
    ([.E 21] ++ ([.G 3, .D 4] ++ (rep 24 (P18.layer (κ - 1)) ++ (rep 11 (rnd 2 2) ++ [.E 64]))))))) by
      simp only [treeItems24, headItems24, treeEndItems, List.append_assoc, List.cons_append, List.nil_append]]
  simp only [opsOf_append, treeProg24, treeHeadProg24, bind_assoc, pure_bind]
  refine FollowsQ.bind (fq_kReads L 4) fun δ _ ↦ FollowsQ.bind (fq_gPoint L _ 5 (κ - 2)) fun ρ hρ ↦
    FollowsQ.bind (fq_e2Reads L 8) fun dd _ ↦ FollowsQ.bind (fq_e2Sample L _ 1) fun u _ ↦
    FollowsQ.bind (fq_e2Reads L 21) fun o _ ↦ FollowsQ.bind (fq_gPoint L _ 3 4) fun lp _ ↦ ?_
  have hp : (firstClaim24 (δ, ρ, dd, u, o, lp)).point.length = κ - 1 - 3 := by
    simp only [firstClaim24, firstClaimSF, List.append_nil, List.length_drop, List.length_cons, hρ]
    omega
  refine FollowsQ.bind ((fq_layers24 L κ (List.range 24) _ hp).congr (by rw [List.length_range])) fun claim _ ↦ ?_
  exact (fq_treeEnd6 L _ claim).bind_ret fun _ _ ↦ trivial

theorem treeProg24_follows_native : Follows (treeProg24 18)
    (opsOf Lvm6.Node.T24.P17T24.levs (Lvm6.Node.T24.treePartT24 Lvm6.Node.T24.P17T24)) :=
  treeProg24_follows _ 18 (by decide)

end R9T24
