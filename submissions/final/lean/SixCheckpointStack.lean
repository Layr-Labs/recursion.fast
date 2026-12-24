import SixCheckpointSchedule
import SixCheckpointBundle
import Lvm6PhBSp

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K Lvm6.SPB Lvm6.KsH
open Finset

/-- Stored output lanes in the two row intervals of each half. -/
def storedWeight (r sl pt : List E2) : E2 :=
  ∑ t ∈ range 2,
    ((eqAtF (r.drop 0) (4096 * t + 2873) * wLaneB (sl.drop 3) (blkPt r (4096 * t + 2873) 0) 200 pt +
      eqAtF (r.drop 1) (2048 * t + 1437) * wLaneB (sl.drop 3) (blkPt r (2048 * t + 1437) 1) 200 pt +
      eqAtF (r.drop 2) (1024 * t + 719) * wLaneB (sl.drop 3) (blkPt r (1024 * t + 719) 2) 200 pt +
      eqAtF (r.drop 6) (64 * t + 45) * wLaneB (sl.drop 3) (blkPt r (64 * t + 45) 6) 200 pt +
      eqAtF (r.drop 7) (32 * t + 23) * wLaneB (sl.drop 3) (blkPt r (32 * t + 23) 7) 200 pt) +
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
    rw [dotS_add, dotS_add, dotS_add, dotS_add, dotS_add,
      dotS_smul, dotS_smul, dotS_smul, dotS_smul, dotS_smul, dotS_smul,
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num),
      dotS_wLaneB _ _ _ (blkPt_length r hr _ (by omega)) (by norm_num)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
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
