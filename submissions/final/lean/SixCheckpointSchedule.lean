import SixCheckpointCaller

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

open Lvm6.Ride

def layerItemsR0 (κ : ℕ) : List Item :=
  [.G 1] ++ ([.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 9 (rnd 2 2) ++ ([.E 5] ++ [.G 3]))))

/-- Layer 1 with the riders: `5 × G(1)` (`τ'`), `G(1)` (`μ`), `G(1)` (`ρ_1`), `κ + 3` pack rounds, two plain
quadratic rounds, the accumulator's end, three plain quadratic rounds, `E(3)`, `G(2)` (`γ`), `G(1)` (`ρ_w`), a tree
boundary, four plain quadratic rounds, the A-layer pivot with the carry `E(3) G(3)`, a tree boundary. -/
def layerItemsR1 (κ : ℕ) : List Item :=
  rep 5 [.G 1] ++ ([.G 1] ++ ([.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 2 (rnd 2 2) ++ (accEndItems ++
    (rep 3 (rnd 2 2) ++ ([.E 3] ++ ([.G 2] ++ ([.G 1] ++ (treeEndItems ++ (rep 4 (rnd 2 2) ++
      (([.E 3] ++ [.G 3]) ++ treeEndItems))))))))))))

/-- Layer 2 with the riders: `G(1)` (`ρ_2`), `κ + 3` pack rounds, five plain quadratic rounds, a tree boundary,
four plain quadratic rounds, the A-layer pivot with the carry `E(3) G(3)`. -/
def layerItemsR2 (κ : ℕ) : List Item :=
  [.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 5 (rnd 2 2) ++ (treeEndItems ++ (rep 4 (rnd 2 2) ++
    ([.E 3] ++ [.G 3])))))


def callerItems (h : ℕ) : List Item :=
  rep h [.G 1] ++ ([.G 4, .D 8] ++ ([.E 1] ++
    ((layerItemsR0 h ++ (layerItemsR1 h ++ layerItemsR2 h)) ++ layerThreeItems h)))

section FollowR

variable (L : List V.Lev)

/-- A check, then a program. -/
theorem fq_req_bind {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] {f : Unit → VerifierProgram α}
    {o : List Op} (hf : FollowsQ Q (f ()) o) : FollowsQ Q (VerifierProgram.require c >>= f) o :=
  (FollowsQ.bind (o₁ := []) (o₂ := o) (fq_require c) fun _ _ ↦ hf).congr (List.nil_append o)

theorem fq_layerTailR (h : ℕ) (wx : ℕ → E2) (pt : List E2) (hpt : pt.length = h + 3) (lv : List E2 × E2) :
    FollowsQ (fun r : KClaim E2 × E2 ↦ r.1.point.length = h + 3) (layerTailR wx pt lv)
      (opsOf L [.E 5] ++ opsOf L [.G 3]) := by
  unfold layerTailR
  exact FollowsQ.bind (fq_e2Reads L 5) fun _ _ ↦ (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ hpt

theorem fq_layer0A (h : ℕ) (rx ry : List E2) (hry : ry.length = 3) (cl : KClaim E2)
    (hpt : cl.point.length = h + 3) (yA yB : E2) :
    FollowsQ (fun r : KClaim E2 × E2 × E2 × E2 × List E2 ↦ r.1.point.length = h + 3)
      (layer0A h rx ry cl yA yB) (opsOf L (layerItemsR0 h)) := by
  unfold layerItemsR0
  simp only [opsOf_append]
  unfold layer0A
  refine fq_req_bind _ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun lam _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρΦ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  have hlen : (rhoPowF (F := E2) ++ ry).length = 9 := by simp [rhoPowF_length, hry]
  refine FollowsQ.bind ((fq_pack L _ 2 (rhoPowF ++ ry) _).congr (by rw [hlen])) fun lv _ ↦ ?_
  exact (fq_layerTailR L h (eqAtF rx) vp.2 (by simp [hvp, hpt]) (lv.2, lv.1)).bind_ret fun t ht ↦ ht

theorem fq_positionCarry (w p pt : List E2) (v : E2) :
    FollowsQ (fun r : KClaim E2 × E2 ↦ r.1.point = pt) (positionCarry w p pt v)
      (opsOf L [.E 3] ++ opsOf L [.G 3]) := by
  unfold positionCarry
  refine FollowsQ.bind (fq_e2Reads L 3) fun m _ ↦ ?_
  unfold positionPivot
  simp only [bind_assoc, pure_bind]
  exact (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ rfl

theorem fq_layer1A (phi : List E2 → E2) (h : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3)
    (K0 m0 lam : E2) (pt25 : List E2) :
    FollowsQ (fun r : KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2 ↦
        r.1.point.length = h + 3)
      (layer1A phi h cl K0 m0 lam pt25) (opsOf L (layerItemsR1 h)) := by
  unfold layerItemsR1
  simp only [opsOf_append]
  unfold layer1A
  refine fq_req_bind _ ?_
  refine FollowsQ.bind (fq_e2Samples L _ 1 5) fun τ' _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun μ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρ1 _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 2 _) fun l2 _ ↦ ?_
  refine FollowsQ.bind (fq_accEnd L _ _ _ _ _) fun ae _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 3 _) fun l3 _ ↦ ?_
  cases WeightedFamily.warp τ' (l2.1 ++ l3.1) with
  | none => trivial
  | some val =>
  obtain ⟨zs, x5⟩ := val
  refine FollowsQ.bind (fq_e2Reads L 3) fun abc _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 2) fun γ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρw _ ↦ ?_
  refine FollowsQ.bind (WeightedFamily.fq_treeEndW L _ _ _ _) fun te _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 4 _) fun l4 _ ↦ ?_
  refine FollowsQ.bind (fq_positionCarry L _ _ vp.2 _) fun t ht ↦ ?_
  exact (WeightedFamily.fq_treeEndW L _ _ _ _).bind_ret fun _ _ ↦ by simp [ht, hvp, hpt]

theorem fq_layer2A (h : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) (K1 σC : E2) (z5 : List E2) :
    FollowsQ (fun r : KClaim E2 × List E2 × E2 × E2 × E2 × List E2 × List E2 ↦ r.1.point.length = h + 3)
      (layer2A h cl K1 σC z5) (opsOf L (layerItemsR2 h)) := by
  unfold layerItemsR2
  simp only [opsOf_append]
  unfold layer2A
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρ2 _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 5 _) fun l5 _ ↦ ?_
  refine FollowsQ.bind (WeightedFamily.fq_treeEndW L _ _ _ _) fun te _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 4 _) fun l4 _ ↦ ?_
  exact (fq_positionCarry L _ _ vp.2 _).bind_ret fun t ht ↦ by simp [ht, hvp, hpt]

theorem fq_layers6MultiA (phi : List E2 → E2) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3) (cl : KClaim E2)
    (hpt : cl.point.length = h + 3) (yA yB : E2) :
    FollowsQ (fun r : KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × (E2 × List E2 × List E2) ×
        (E2 × List E2 × List E2) ↦ r.1.point.length = h + 3)
      (layers6MultiA phi h rx ry cl yA yB) (opsOf L (layerItemsR0 h ++ (layerItemsR1 h ++ layerItemsR2 h))) := by
  unfold layers6MultiA
  rw [opsOf_append, opsOf_append]
  refine FollowsQ.bind (fq_layer0A L h rx ry hry cl hpt yA yB) fun r0 hr0 ↦ ?_
  refine FollowsQ.bind (fq_layer1A L phi h r0.1 hr0 _ _ _ _) fun r1 hr1 ↦ ?_
  exact (fq_layer2A L h r1.1 hr1 _ _ _).bind_ret fun r2 hr2 ↦ hr2


theorem layers_follows (phi : List E2 → E2) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3)
    (cl : KClaim E2) (hpt : cl.point.length = h + 3) (yA yB : E2) :
    FollowsQ (fun out : KClaim E2 × RideOut × AccOut ↦ out.1.point.length = h + 3)
      (layers phi h rx ry cl yA yB)
      (opsOf L ((layerItemsR0 h ++ (layerItemsR1 h ++ layerItemsR2 h)) ++ layerThreeItems h)) := by
  unfold layers
  rw [opsOf_append]
  refine FollowsQ.bind (fq_layers6MultiA L phi h rx ry hry cl hpt yA yB) fun previous hp ↦ ?_
  rcases previous with ⟨priorClaim, ⟨wireX,gamma,wireY⟩, carry, wireMul, ⟨treeMul,root,pre⟩, lam,hosts,pt⟩
  exact (layerThree_follows L h priorClaim hp carry wireMul treeMul root pre).bind_ret fun _ ho ↦ ho.1

theorem caller_follows (phi : List E2 → E2) (h : ℕ) (yA yB : E2) :
    Follows (caller phi h yA yB) (opsOf L (callerItems h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  unfold caller callerItems
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ ?_
  refine FollowsQ.bind (fq_gPoint L _ 4 8) fun sl hsl ↦ ?_
  have hpt : (firstClaimB r (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] (0 : E2)).point.length = h + 3 := by
    simp [firstClaimB,hr,hsl]
  unfold core
  refine (FollowsQ.bind (Q := fun _ ↦ True) (fq_e2Read.congr (ops_E L 1).symm) fun c _ ↦ ?_).bind_ret fun _ _ ↦ trivial
  have hf := layers_follows L phi h ((sl.drop 3).take 3) (sl.drop 6) (by simp [hsl])
    (firstClaimB r (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] c) hpt yA yB
  exact (hf.congr (by simp only [opsOf_append])).bind_ret fun _ _ ↦ trivial

theorem allS_layerR0 (κ : ℕ) : AllS (layerItemsR0 κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
    (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append (allS_rep (allS_rnd 2 2) _)
      (by simp [AllS, simpleB]))))

theorem allS_layerR1 (κ : ℕ) : AllS (layerItemsR1 κ) :=
  allS_append (allS_rep (by simp [AllS, simpleB]) _) (allS_append (by simp [AllS, simpleB])
    (allS_append (by simp [AllS, simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _)
      (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append allS_accEndItems
        (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append (by simp [AllS, simpleB])
          (allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
            (allS_append allS_treeEndItems (allS_append (allS_rep (allS_rnd 2 2) _)
              (allS_append (by simp [AllS, simpleB]) allS_treeEndItems))))))))))))

theorem allS_layerR2 (κ : ℕ) : AllS (layerItemsR2 κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append allS_treeEndItems
      (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB])))))


theorem allS_three (h : ℕ) : AllS (layerThreeItems h) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append allS_treeLastItems
      (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append (by simp [AllS, simpleB])
        (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB])))))))

theorem allS_caller (h : ℕ) : AllS (callerItems h) :=
  allS_append (allS_rep (by simp [AllS, simpleB]) _) (allS_append (by simp [AllS, simpleB])
    (allS_append (by simp [AllS, simpleB]) (allS_append
      (allS_append (allS_layerR0 h) (allS_append (allS_layerR1 h) (allS_layerR2 h))) (allS_three h))))

theorem caller_noCommit (phi : List E2 → E2) (h : ℕ) (yA yB : E2) :
    Stmt.noCommit (caller phi h yA yB) :=
  nc_of_follows (caller_follows [] phi h yA yB) (ops_nocap [] _ (allS_caller h))

end FollowR
end Lvm6.KBB.Six
