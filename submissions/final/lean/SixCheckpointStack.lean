import SixCheckpointCaller
import SixCheckpointBundle
import Lvm6PhBSp

section
-- SixCheckpointSchedule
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

/-- Layer 1 with the riders: `5 × G(1)` (`τ'`), `G(1)` (`μ`), `G(1)` (`ρ_1`), `κ + 3` pack rounds, two plain cubic
rounds, the accumulator's end, three plain cubic rounds, `E(3)`, `G(2)` (`γ`), `G(1)` (`ρ_w`), a tree boundary, four
plain cubic rounds, `E(5) G(3)`, a tree boundary. -/
def layerItemsR1 (κ : ℕ) : List Item :=
  rep 5 [.G 1] ++ ([.G 1] ++ ([.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 2 (rnd 3 2) ++ (accEndItems ++
    (rep 3 (rnd 3 2) ++ ([.E 3] ++ ([.G 2] ++ ([.G 1] ++ (treeEndItems ++ (rep 4 (rnd 3 2) ++
      (([.E 5] ++ [.G 3]) ++ treeEndItems))))))))))))

/-- Layer 2 with the riders: `G(1)` (`ρ_2`), `κ + 3` pack rounds, five plain cubic rounds, a tree boundary, four
plain cubic rounds, `E(5) G(3)`. -/
def layerItemsR2 (κ : ℕ) : List Item :=
  [.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 5 (rnd 3 2) ++ (treeEndItems ++ (rep 4 (rnd 3 2) ++
    ([.E 5] ++ [.G 3])))))


def callerItems (h : ℕ) : List Item :=
  rep h [.G 1] ++ ([.G 4, .D 8] ++ ([.E 1] ++
    ((layerItemsR0 h ++ (layerItemsR1 h ++ layerItemsR2 h)) ++ layerThreeItems h)))

section FollowR

variable (L : List V.Lev)

/-- A check, then a program. -/
theorem fq_req_bind {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] {f : Unit → VerifierProgram α}
    {o : List Op} (hf : QK.FollowsQ Q (f ()) o) : QK.FollowsQ Q (VerifierProgram.require c >>= f) o :=
  (QK.FollowsQ.bind (o₁ := []) (o₂ := o) (QK.fq_require c) fun _ _ ↦ hf).congr (List.nil_append o)

theorem fq_layerTailR (h : ℕ) (wx : ℕ → E2) (pt : List E2) (hpt : pt.length = h + 3) (lv : List E2 × E2) :
    QK.FollowsQ (fun r : KClaim E2 × E2 ↦ r.1.point.length = h + 3) (layerTailR wx pt lv)
      (opsOf L [.E 5] ++ opsOf L [.G 3]) := by
  unfold layerTailR
  exact QK.FollowsQ.bind (QK.fq_e2Reads L 5) fun _ _ ↦ (QK.fq_e2Sample L _ 3).bind_ret fun _ _ ↦ hpt

theorem fq_layer0A (h : ℕ) (rx ry : List E2) (hry : ry.length = 3) (cl : KClaim E2)
    (hpt : cl.point.length = h + 3) (yA yB : E2) :
    QK.FollowsQ (fun r : KClaim E2 × E2 × E2 × E2 × List E2 ↦ r.1.point.length = h + 3)
      (layer0A h rx ry cl yA yB) (opsOf L (layerItemsR0 h)) := by
  unfold layerItemsR0
  simp only [opsOf_append]
  unfold layer0A
  refine fq_req_bind _ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun lam _ ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun ρΦ _ ↦ ?_
  refine QK.FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  have hlen : (rhoPowF (F := E2) ++ ry).length = 9 := by simp [rhoPowF_length, hry]
  refine QK.FollowsQ.bind ((fq_pack L _ 2 (rhoPowF ++ ry) _).congr (by rw [hlen])) fun lv _ ↦ ?_
  exact (fq_layerTailR L h (eqAtF rx) vp.2 (by simp [hvp, hpt]) (lv.2, lv.1)).bind_ret fun t ht ↦ ht

theorem fq_layer1A (phi : List E2 → E2) (h : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3)
    (K0 m0 lam : E2) (pt25 : List E2) :
    QK.FollowsQ (fun r : KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2 ↦
        r.1.point.length = h + 3)
      (layer1A phi h cl K0 m0 lam pt25) (opsOf L (layerItemsR1 h)) := by
  unfold layerItemsR1
  simp only [opsOf_append]
  unfold layer1A
  refine fq_req_bind _ ?_
  refine QK.FollowsQ.bind (fq_e2Samples L _ 1 5) fun τ' _ ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun μ _ ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun ρ1 _ ↦ ?_
  refine QK.FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine QK.FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 2 _) fun l2 _ ↦ ?_
  refine QK.FollowsQ.bind (fq_accEnd L _ _ _ _ _) fun ae _ ↦ ?_
  refine QK.FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 3 _) fun l3 _ ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Reads L 3) fun abc _ ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 2) fun γ _ ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun ρw _ ↦ ?_
  refine QK.FollowsQ.bind (fq_treeEnd L _ _ _ _) fun te _ ↦ ?_
  refine QK.FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 4 _) fun l4 _ ↦ ?_
  refine QK.FollowsQ.bind (fq_layerTailR L h _ vp.2 (by simp [hvp, hpt]) _) fun t ht ↦ ?_
  exact (fq_treeEnd L _ _ _ _).bind_ret fun _ _ ↦ ht

theorem fq_layer2A (h : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) (K1 σC : E2) (z5 : List E2) :
    QK.FollowsQ (fun r : KClaim E2 × List E2 × E2 × E2 × E2 × List E2 × List E2 ↦ r.1.point.length = h + 3)
      (layer2A h cl K1 σC z5) (opsOf L (layerItemsR2 h)) := by
  unfold layerItemsR2
  simp only [opsOf_append]
  unfold layer2A
  refine QK.FollowsQ.bind (QK.fq_e2Sample L _ 1) fun ρ2 _ ↦ ?_
  refine QK.FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine QK.FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 5 _) fun l5 _ ↦ ?_
  refine QK.FollowsQ.bind (fq_treeEnd L _ _ _ _) fun te _ ↦ ?_
  refine QK.FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 4 _) fun l4 _ ↦ ?_
  exact (fq_layerTailR L h _ vp.2 (by simp [hvp, hpt]) _).bind_ret fun t ht ↦ ht

theorem fq_layers6MultiA (phi : List E2 → E2) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3) (cl : KClaim E2)
    (hpt : cl.point.length = h + 3) (yA yB : E2) :
    QK.FollowsQ (fun r : KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × (E2 × List E2 × List E2) ×
        (E2 × List E2 × List E2) ↦ r.1.point.length = h + 3)
      (layers6MultiA phi h rx ry cl yA yB) (opsOf L (layerItemsR0 h ++ (layerItemsR1 h ++ layerItemsR2 h))) := by
  unfold layers6MultiA
  rw [opsOf_append, opsOf_append]
  refine QK.FollowsQ.bind (fq_layer0A L h rx ry hry cl hpt yA yB) fun r0 hr0 ↦ ?_
  refine QK.FollowsQ.bind (fq_layer1A L phi h r0.1 hr0 _ _ _ _) fun r1 hr1 ↦ ?_
  exact (fq_layer2A L h r1.1 hr1 _ _ _).bind_ret fun r2 hr2 ↦ hr2


theorem layers_follows (phi : List E2 → E2) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3)
    (cl : KClaim E2) (hpt : cl.point.length = h + 3) (yA yB : E2) :
    QK.FollowsQ (fun out : KClaim E2 × RideOut × AccOut ↦ out.1.point.length = h + 3)
      (layers phi h rx ry cl yA yB)
      (opsOf L ((layerItemsR0 h ++ (layerItemsR1 h ++ layerItemsR2 h)) ++ layerThreeItems h)) := by
  unfold layers
  rw [opsOf_append]
  refine QK.FollowsQ.bind (fq_layers6MultiA L phi h rx ry hry cl hpt yA yB) fun previous hp ↦ ?_
  rcases previous with ⟨priorClaim, ⟨wireX,gamma,wireY⟩, carry, wireMul, ⟨treeMul,root,pre⟩, lam,hosts,pt⟩
  exact (layerThree_follows L h priorClaim hp carry wireMul treeMul root pre).bind_ret fun _ ho ↦ ho.1

theorem caller_follows (phi : List E2 → E2) (h : ℕ) (yA yB : E2) :
    Follows (caller phi h yA yB) (opsOf L (callerItems h)) := by
  refine QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
  unfold caller callerItems
  simp only [opsOf_append]
  refine QK.FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ ?_
  refine QK.FollowsQ.bind (QK.fq_gPoint L _ 4 8) fun sl hsl ↦ ?_
  have hpt : (firstClaimB r (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] (0 : E2)).point.length = h + 3 := by
    simp [firstClaimB,hr,hsl]
  unfold core
  refine (QK.FollowsQ.bind (Q := fun _ ↦ True) (QK.fq_e2Read.congr (ops_E L 1).symm) fun c _ ↦ ?_).bind_ret fun _ _ ↦ trivial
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
      (allS_append (allS_rep (allS_rnd 3 2) _) (allS_append allS_accEndItems
        (allS_append (allS_rep (allS_rnd 3 2) _) (allS_append (by simp [AllS, simpleB])
          (allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
            (allS_append allS_treeEndItems (allS_append (allS_rep (allS_rnd 3 2) _)
              (allS_append (by simp [AllS, simpleB]) allS_treeEndItems))))))))))))

theorem allS_layerR2 (κ : ℕ) : AllS (layerItemsR2 κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (allS_append allS_treeEndItems
      (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS, simpleB])))))


theorem allS_three (h : ℕ) : AllS (layerThreeItems h) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (allS_append allS_treeLastItems
      (allS_append (allS_rep (allS_rnd 3 2) _) (allS_append (by simp [AllS, simpleB])
        (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS, simpleB])))))))

theorem allS_caller (h : ℕ) : AllS (callerItems h) :=
  allS_append (allS_rep (by simp [AllS, simpleB]) _) (allS_append (by simp [AllS, simpleB])
    (allS_append (by simp [AllS, simpleB]) (allS_append
      (allS_append (allS_layerR0 h) (allS_append (allS_layerR1 h) (allS_layerR2 h))) (allS_three h))))

theorem caller_noCommit (phi : List E2 → E2) (h : ℕ) (yA yB : E2) :
    Stmt.noCommit (caller phi h yA yB) :=
  nc_of_follows (caller_follows [] phi h yA yB) (ops_nocap [] _ (allS_caller h))

end FollowR
end Lvm6.KBB.Six

end

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K Lvm6.SPB Lvm6.KsH
open Finset

/-- Stored output lanes in the two row intervals of each half. -/
def storedWeight (r sl pt : List E2) : E2 :=
  ∑ t ∈ range 2, (eqAtF (r.drop 6) (47 + 64 * t) *
      wLaneB (sl.drop 3) (blkPt r (47 + 64 * t) 6) 200 pt +
    eqAtF (r.drop 10) (3 + 4 * t) *
      wLaneB (sl.drop 3) (blkPt r (3 + 4 * t) 10) 200 pt)

def outputWeight (r sl pt : List E2) : E2 :=
  storedWeight r sl pt + wNextB r sl pt + wMsgB r sl pt

theorem outputWeight_value (r sl : List E2) (hr : r.length = 13) (q : Stack) :
    dotS (outputWeight r sl) q = ∑ l ∈ range 25, lwB (sl.drop 3) l * stepMleK 13 r (yOfB q l) := by
  have hst : dotS (storedWeight r sl) q = ∑ l ∈ range 25, lwB (sl.drop 3) l * yStoreS r q l := by
    unfold storedWeight
    rw [dotS_sum]
    unfold yStoreS
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dotS_add, dotS_smul, dotS_smul,
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by norm_num)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by norm_num)) (by norm_num), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  unfold outputWeight
  rw [dotS_add, dotS_add, hst, dotS_wNextB, dotS_wMsgB, ← sum_lt17,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [yMle r hr q l]
  split_ifs <;> ring

/-- The first four successor slots are read once. The fifth and the output each have two addresses on the logical cube. -/
def middleWeight (r sl pt : List E2) : E2 :=
  (∑ m ∈ range 4, eqAtF (sl.take 3) m * wLaneB (sl.drop 3) r (25 * (m + 1)) pt) +
  segmentWeight (sl.take 3) 4 * wLaneB (sl.drop 3) r 125 pt +
  segmentWeight (sl.take 3) 5 * outputWeight r sl pt

def atSegment (r sl : List E2) (m : ℕ) (v : E2) : KBB.SpOutB :=
  (r, [], ⟨bitsF m 3 ++ sl.drop 3, 0, ⟨0, [], [], []⟩, [], v⟩, ⟨[], [], [], 0⟩)

def oldWeight (r sl : List E2) (m : ℕ) := (cOutD (atSegment r sl m 0)).1

def middleClaim (r sl : List E2) (c : E2) : StackClaim6 :=
  (fun pt => (∑ m ∈ range 4, eqAtF (sl.take 3) m * oldWeight r sl m pt) +
    segmentWeight (sl.take 3) 4 * oldWeight r sl 4 pt + segmentWeight (sl.take 3) 5 * oldWeight r sl 7 pt, c)

set_option maxRecDepth 8000 in
private theorem basisTransfer (r sl : List E2) (m : ℕ) (hr : r.length = 13) (q : Stack) :
    dotS (oldWeight r sl m) q = dotS (cOutB (atSegment r sl m 0)).1 (Dup.dupS q) := by
  exact SPB.dot_cOutD (o := atSegment r sl m 0) hr q

private theorem basisRaw (r sl : List E2) (m : ℕ) (hm : m < 8) :
    (cOutB (atSegment r sl m 0)).1 =
      if m = 7 then outputWeight r sl else wLaneB (sl.drop 3) r (25 * (m + 1)) := by
  have ht : ((bitsF m 3 : List E2) ++ sl.drop 3).take 3 = bitsF m 3 := by
    rw [List.take_append_of_le_length (by simp [bitsF_length]), List.take_of_length_le (by simp [bitsF_length])]
  have hd : ((bitsF m 3 : List E2) ++ sl.drop 3).drop 3 = sl.drop 3 := by simp [List.drop_append, bitsF_length]
  have hmid (pt : List E2) : wMidB r (bitsF m 3 ++ sl.drop 3) pt = wLaneB (sl.drop 3) r (25 * (m+1)) pt := by
    unfold wMidB wLaneB
    rw [Finset.sum_product]
    simp only [ht,hd,mul_assoc]
    simp_rw [← Finset.mul_sum]
    exact sum_eqAtF_bitsF (m := 3) hm _
  have hn : wNextB r (bitsF m 3 ++ sl.drop 3) = wNextB r sl := by funext pt; simp only [wNextB,hd]
  have hw : wMsgB r (bitsF m 3 ++ sl.drop 3) = wMsgB r sl := by funext pt; simp only [wMsgB,hd]
  funext pt
  by_cases h : m = 7
  · subst m
    simp only [atSegment,cOutB,ht,hd,hmid,hn,hw,eqAtF_bitsF_lt (m := 3) (z := 7) (w := 7) (by decide)
      (by decide),ite_true,one_mul,outputWeight,storedWeight]
    change _ + (_ + _) + _ + _ = _
    linear_combination CharTwo.add_self_eq_zero (wLaneB (sl.drop 3) r 200 pt)
  · simp only [atSegment,cOutB,ht,hd,hmid,eqAtF_bitsF_lt (m := 3) hm (by decide : 7 < 2 ^ 3),
      if_neg (Ne.symm h),if_neg h,zero_mul,add_zero]

theorem middleWeight_value (r sl : List E2) (hr : r.length = 13) (q : Stack) :
    dotS (middleWeight r sl) q =
      midSum 13 q (yOfB q) r (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) := by
  have value (m : ℕ) (hm : m < 5) : dotS (wLaneB (sl.drop 3) r (25 * (m + 1))) q =
      laneMix ((sl.drop 3).take 3) (sl.drop 6) (checkpoint 13 q (yOfB q) r m) := by
    rw [dotS_wLaneB _ _ _ hr (by omega)]
    unfold laneMix
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [checkpoint, show m ≠ 5 by omega, ↓reduceIte, lwB, List.drop_drop]
  have hi : dotS (fun pt ↦ ∑ m ∈ range 4, eqAtF (sl.take 3) m * wLaneB (sl.drop 3) r (25 * (m + 1)) pt) q =
      ∑ m ∈ range 4, eqAtF (sl.take 3) m * laneMix ((sl.drop 3).take 3) (sl.drop 6)
        (checkpoint 13 q (yOfB q) r m) := by
    rw [dotS_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [dotS_smul, value m (by have := Finset.mem_range.mp hm; omega)]
  have he : dotS (outputWeight r sl) q =
      laneMix ((sl.drop 3).take 3) (sl.drop 6) (checkpoint 13 q (yOfB q) r 5) := by
    rw [outputWeight_value _ _ hr]
    simp only [laneMix, checkpoint, ite_true, lwB, List.drop_drop]
  unfold middleWeight midSum
  rw [dotS_add, dotS_add, hi, dotS_smul, dotS_smul, he, value 4 (by norm_num)]
  rfl

theorem physicalMiddle {r sl : List E2} (hr : r.length = 13) (q : Stack) (c : E2) :
    (middleClaim r sl c).Holds 22 q ↔ midSum 13 (Dup.dupS q) (yOfB (Dup.dupS q)) r
      (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) = c := by
  change dotS _ q = c ↔ _
  rw [← middleWeight_value r sl hr (Dup.dupS q)]
  apply Iff.of_eq
  apply congrArg (· = c)
  unfold middleWeight middleClaim
  dsimp only
  rw [dotS_add, dotS_add, dotS_sum, dotS_smul, dotS_smul, dotS_add, dotS_add, dotS_sum,
    dotS_smul, dotS_smul, basisTransfer r sl 4 hr q, basisRaw r sl 4 (by decide),
    basisTransfer r sl 7 hr q, basisRaw r sl 7 (by decide)]
  simp only [show (4:ℕ) ≠ 7 by decide,if_false,if_true]
  have hs : (∑ m ∈ range 4, dotS (fun pt => eqAtF (sl.take 3) m * oldWeight r sl m pt) q) =
      ∑ m ∈ range 4, dotS (fun pt => eqAtF (sl.take 3) m * wLaneB (sl.drop 3) r (25 * (m + 1)) pt) (Dup.dupS q) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    rw [dotS_smul, dotS_smul, basisTransfer r sl m hr q, basisRaw r sl m (by omega), if_neg (by omega)]
  rw [hs]

def endClaim (e : EndOut) : SlotClaim := ⟨e.pt,e.rs,e.w,e.v⟩

theorem physicalEnd (e : EndOut) (h : e.pt.length = 13) (q : Stack) :
    (endClaim e).Holds 22 q ↔ SlotTrue6 13 q e.pt e.rs e.w e.v := by
  unfold SlotClaim.Holds endClaim SlotTrue6 sliceMleFB
  dsimp only
  rw [padA_of_length h]
  simp only [SlotClaim.om, slotWtB, K.bitE_eq]

end Lvm6.KBB.Six
