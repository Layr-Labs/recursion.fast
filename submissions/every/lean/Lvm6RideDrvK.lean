-- New for M-f1 (H(0) fold, package F1): the joint program over host layers of either kind and its items: the
-- program follows its items for any kinds `kd` and placement `P` (`treeProgRK_follows`).
import Lvm6RideDrv
import Lvm6RideProgK

/-!
# The joint program on layers of two kinds, and its items

* `rideProgK kd P`: `rideProg` with the tree phase `treeProgRK kd (drv …) P`; `rideProgK_kdK`: at `kdK`, `P2` it is
  `rideProg`.
* `roundItemsRK`, `hostItemsRK kd`, `treeItemsRK kd`: the items per host layer: a `K` layer's are `hostItemsR`; an
  `H` layer's are the head, the 14 equality rounds, nine host rounds (`cntR − 1` values each, `G 2`, joins before,
  ends after), the pivot `E (2 + m)` and `β`.
* **`treeProgRK_follows`**: `treeProgRK kd D P κ` follows `treeItemsRK kd P κ pre` for any driver whose preamble
  follows `pre` and whose end programs follow `Rider.ends` (as `treeProgR_follows`).
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack

/-- **The joint program with host layers of the kinds `kd`, placement `P`.** -/
def rideProgK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK)
    (acc : List E2 × E2) (κ : ℕ) : VerifierProgram (TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6) :=
  treeProgRK kd (drv Ti pw acc) P κ >>= fun r ↦
    pure (r.1, SP.spS (spOutOf r.2) (linkOf r.2), Ty.claimsOnStack (Ty.typedClaimsE Ti r.2.ry r.2.rv))

/-- `rideProg` is the instance `kdH`, `PH` (the H(0) switch). -/
theorem rideProgK_inst (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (κ : ℕ) :
    rideProgK Ride.kdH Ride.PH Ti pw acc κ = rideProg Ti pw acc κ := rfl

/-- **The joint program in WP S's form** at kinds `kd`, placement `P`. -/
noncomputable def rideProgSK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (inst : Lvm6.Hdr → Ty.TyInst6)
    (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram (Lvm6.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6) :=
  if RideShapeOK sh then
    rideProgK kd P (inst x).Ti (inst x).pw (inst x).acc (sh.logN + 1) >>= fun o ↦
      pure (toS (sh.logN + 1) x.h o.1, o.2.1, o.2.2)
  else VerifierProgram.fail

theorem rideProgSK_inst (inst : Lvm6.Hdr → Ty.TyInst6) :
    rideProgSK Ride.kdH Ride.PH inst = rideProgS inst := rfl

/-! ## The items -/

section Tie

open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm6.QK

variable {σ : Type} (L : List V.Lev)

/-- The items of host round `h` of layer `Lh` with its joins and ends (`cntR − 1` values). -/
def roundItemsRK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Lh h : ℕ) : List Item :=
  (startsAt P Lh h).map (fun _ ↦ .G 1) ++ (rnd (cntR kd P Lh h - 1) 2 ++
    (endingAt P Lh h).flatMap (fun s ↦ endItems s.r))

/-- The items of an `H` host layer: product, `s`, the equality rounds, nine host rounds with riders, the pivot
with the riders' claims, `β`. -/
def hostItemsRH (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) : List Item :=
  [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
    ((List.range 9).flatMap (roundItemsRK kd P Lh) ++
    ([.E (2 + (inflightAt P Lh).length)] ++ [.G 2]))))

/-- The items of host layer `Lh` of the kind `kd Lh`. -/
def hostItemsRK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) : List Item :=
  match kd Lh with
  | .K => hostItemsR P κ Lh
  | .H => hostItemsRH kd P κ Lh

/-- The items of the tree phase hosting riders on layers of the kinds `kd`. -/
def treeItemsRK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) (pre : List Item) : List Item :=
  [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++ ([.E 21] ++ ([.G 3, .D 4] ++ (pre ++
    ((List.range 24).flatMap (hostItemsRK kd P κ) ++ (rep 8 (rnd 2 2) ++ [.E 64]))))))))

theorem treeItemsRK_kdK (P : List Ride.Stretch) (κ : ℕ) (pre : List Item) :
    treeItemsRK Ride.kdK P κ pre = treeItemsR P κ pre := rfl

theorem le_foldl_max (l : List ℕ) : ∀ a : ℕ, a ≤ l.foldl max a := by
  induction l with
  | nil => intro a; exact le_rfl
  | cons x xs ih => intro a; exact (le_max_left a x).trans (ih (max a x))

/-- Every round reads at least two coefficients. -/
theorem two_le_cntR (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Lh h : ℕ) : 2 ≤ cntR kd P Lh h := by
  unfold cntR
  split
  · norm_num
  · have h2 : 2 ≤ Ride.hDeg (kd Lh) h := by
      unfold Ride.hDeg; split <;> (try split) <;> norm_num
    have := h2.trans (le_foldl_max ((Ride.ridersAt P Lh h).map fun rk ↦ rk.1.deg rk.2) (Ride.hDeg (kd Lh) h))
    unfold Ride.hostDegK; omega

theorem fq_rideRoundsN (D : Driver σ)
    (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Lh : ℕ) : ∀ (hs : List ℕ) (c : E2)
    (acts : List (Ride.Rider × E2)) (st : St σ),
    FollowsQ (fun _ ↦ True) (rideRoundsN D P Lh (cntR kd P Lh) hs c acts st)
      (opsOf L (hs.flatMap (roundItemsRK kd P Lh)))
  | [], _, _, _ => ⟨rfl, trivial⟩
  | h :: hs, c, acts, st => by
    rw [List.flatMap_cons, opsOf_append, show roundItemsRK kd P Lh h =
      (startsAt P Lh h).map (fun _ ↦ (.G 1 : Item)) ++ ([.E (cntR kd P Lh h - 1)] ++ ([.G 2] ++
        (endingAt P Lh h).flatMap (fun s ↦ endItems s.r))) from rfl, opsOf_append, opsOf_append, opsOf_append]
    simp only [List.append_assoc, rideRoundsN]
    refine FollowsQ.bind (fq_joins L D st _ _ _) fun ja _ ↦ ?_
    refine FollowsQ.bind (fq_roundNone L _ (two_le_cntR kd P Lh h) _) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L _ 2)
      fun _ _ ↦ FollowsQ.bind (fq_ends L D hE _ _ _ _) fun _ _ ↦ ?_
    exact (fq_rideRoundsN D hE kd P Lh hs _ _ _).bind_ret fun _ _ ↦ trivial

theorem fq_pivotR (P : List Ride.Stretch) (Lh : ℕ) (acts : List (Ride.Rider × E2)) (st : St σ)
    (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) :
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point = point) (pivotR P Lh acts st claim s point lv)
      (opsOf L [.E (2 + (inflightAt P Lh).length)] ++ opsOf L [.G 2]) := by
  rw [ops_E, List.replicate_add, ← ops_E L 2, ← ops_E L, List.append_assoc]
  unfold pivotR
  exact FollowsQ.bind (fq_e2Reads L 2) fun _ _ ↦ FollowsQ.bind (fq_e2Reads L _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ rfl

theorem fq_layerRH (D : Driver σ) (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) (cl : KClaim E2) (st : St σ)
    (hpt : cl.point.length = κ - 4) :
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layerRH D kd P κ Lh cl st)
      (opsOf L (hostItemsRH kd P κ Lh)) := by
  unfold hostItemsRH
  simp only [opsOf_append]
  unfold layerRH
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun s _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  exact FollowsQ.bind (fq_rideRoundsN L D hE kd P Lh _ _ _ _) fun rr _ ↦
    fq_mono (fun r hr ↦ by rw [hr, hvp, hpt]) (fq_pivotR L P Lh _ _ cl s vp.2 _)

theorem fq_layerRK (D : Driver σ) (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ Lh : ℕ) (cl : KClaim E2) (st : St σ)
    (hpt : cl.point.length = κ - 4) :
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layerRK kd D P κ Lh cl st)
      (opsOf L (hostItemsRK kd P κ Lh)) := by
  cases hk : kd Lh with
  | K =>
    rw [layerRK_K hk, show hostItemsRK kd P κ Lh = hostItemsR P κ Lh by simp only [hostItemsRK, hk]]
    exact fq_layerR L D hE P κ Lh cl st hpt
  | H =>
    rw [layerRK_H hk, show hostItemsRK kd P κ Lh = hostItemsRH kd P κ Lh by simp only [hostItemsRK, hk]]
    exact fq_layerRH L D hE kd P κ Lh cl st hpt

theorem fq_layersRK (D : Driver σ) (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    ∀ (Ls : List ℕ) (cl : KClaim E2) (st : St σ), cl.point.length = κ - 4 →
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layersRK kd D P κ Ls cl st)
      (opsOf L (Ls.flatMap (hostItemsRK kd P κ)))
  | [], _, _, hpt => ⟨rfl, hpt⟩
  | Lh :: Ls, cl, st, hpt => by
    rw [List.flatMap_cons, opsOf_append]
    exact FollowsQ.bind (fq_layerRK L D hE kd P κ Lh cl st hpt) fun r hr ↦ fq_layersRK D hE kd P κ Ls r.1 r.2 hr

/-- **The program follows its items**, for any kinds, placement, and driver whose preamble follows `pre` and whose
end programs follow `Rider.ends`. -/
theorem treeProgRK_follows (kd : ℕ → Ride.LKind) (D : Driver σ) (pre : List Item)
    (hP : FollowsQ (fun _ ↦ True) D.pre (opsOf L pre))
    (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (P : List Ride.Stretch) (κ : ℕ) (hκ : 4 ≤ κ) :
    Follows (treeProgRK kd D P κ) (opsOf L (treeItemsRK kd P κ pre)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  unfold treeItemsRK
  simp only [opsOf_append]
  unfold treeProgRK
  refine FollowsQ.bind (fq_kReads L 4) fun _ _ ↦ FollowsQ.bind (fq_gPoint L _ 5 (κ - 2)) fun ρ hρ ↦
    FollowsQ.bind (fq_e2Reads L 8) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L _ 1) fun u _ ↦
    FollowsQ.bind (fq_e2Reads L 21) fun _ _ ↦ FollowsQ.bind (fq_gPoint L _ 3 4) fun lanes _ ↦
    FollowsQ.bind hP fun d _ ↦ ?_
  refine FollowsQ.bind (fq_layersRK L D hE kd P κ (List.range 24) _ _ ?_) fun r _ ↦
    (fq_treeEnd6 L _ _).bind_ret fun _ _ ↦ trivial
  show ((u :: ρ).drop 4).length = κ - 4
  rw [List.length_drop, List.length_cons, hρ]; omega

/-- **The tie, for a schedule whose tree items are the program's**: the stage-2 tree phase with its driver follows
the schedule's tree part (`htie` is decided per schedule, e.g. `tie_P2`). -/
theorem rideTree_followsK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch)
    (htie : Ride.itemsOf (Ride.treeEAK kd P preE) = treeItemsRK kd P 18 (Ride.itemsOf preE))
    (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    Follows (treeProgRK kd (drv Ti pw acc) P 18) (opsOf L (Ride.itemsOf (Ride.treeEAK kd P preE))) := by
  rw [htie]
  exact treeProgRK_follows L kd (drv Ti pw acc) _ (fq_drvPre L) (fq_drvEnd L Ti pw acc) P 18 (by norm_num)

/-- **`stage2A`'s tree items are the program's** at `κ = 18` (`P17`: `logN = 17`; kinds `kdH`, placement `PH`). -/
theorem tie_PH : Ride.itemsOf (Ride.treeEAK Ride.kdH Ride.PH preE) =
    treeItemsRK Ride.kdH Ride.PH 18 (Ride.itemsOf preE) := by
  decide +kernel

/-- **The tie**: the stage-2 tree phase with its driver follows `stage2A`'s tree part. -/
theorem rideTree_follows_stage2A (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    Follows (treeProgRK Ride.kdH (drv Ti pw acc) Ride.PH 18)
      (opsOf L (Ride.itemsOf (Ride.treeEAK Ride.kdH Ride.PH preE))) :=
  rideTree_followsK L Ride.kdH Ride.PH tie_PH Ti pw acc

end Tie

end Lvm6.K.RideP
