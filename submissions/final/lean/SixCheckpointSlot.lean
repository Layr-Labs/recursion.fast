import SixCheckpointOpening
import SixCheckpointLayers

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

section EndB

variable (h : ℕ)

theorem states_input (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState h col) 4 m x j =
      (col (x + 2 ^ h * (25 * (segIndexB m) + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState h col (segIndexB m) x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- Slice `z` of slot `o` at the instance point `a` (unpacked, `2 ^ h` instances). -/
def sliceMleFB (col : ℕ → K) (a : List E2) (o z : ℕ) : E2 :=
  ∑ x ∈ range (2 ^ h), eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)

/-- The unpacked input claim on physical segment `m` and instance `x`. -/
def GinFB (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) : E2 :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))

theorem GinFB_eq (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) :
    GinFB h col claim m x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [GinFB, show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- The last two physical segments each receive two independent logical weights. -/
def segmentWeight (p : List E2) (m : ℕ) : E2 :=
  if m < 4 then eqAtF p m else if m < 6 then eqAtF p m + eqAtF p (m + 2) else 0

def slotWtB (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 150 ∧ z < 64 then segmentWeight rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

def SlotTrue6 (col : ℕ → K) (a rs w : List E2) (v : E2) : Prop :=
  ∑ z ∈ range 64, ∑ o ∈ range 150, slotWtB rs w o z * sliceMleFB h col a o z = v

theorem weighted_segments (p : List E2) (v : ℕ → E2) :
    ∑ m ∈ range 8, eqAtF p m * v (segIndexB m) = ∑ m ∈ range 6, segmentWeight p m * v m := by
  rw [sum_padded, show 6 = 4 + 2 by decide, Finset.sum_range_add]
  have hfour : ∑ m ∈ range 4, segmentWeight p m * v m = ∑ m ∈ range 4, eqAtF p m * v m :=
    Finset.sum_congr rfl fun m hm ↦ by simp [segmentWeight, Finset.mem_range.mp hm]
  rw [hfour]
  simp [Finset.sum_range_succ, segmentWeight, add_assoc]

theorem slotSum_eq (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim) :
    ∑ z ∈ range 64, ∑ o ∈ range 150, slotWtB (claim.point.drop h) claim.weights o z *
        sliceMleFB h col (claim.point.take h) o z =
      claimSumB (statesOfB (inState h col) 4) h claim.point claim.weights := by
  let v := fun m ↦ ∑ x ∈ range (2 ^ h), eqAtF (claim.point.take h) x * GinFB h col claim m x
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [claimSumB, show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h)]
  have logical : ∀ m ∈ range 8, ∑ x ∈ range (2 ^ h), eqAtF claim.point (2 ^ h * m + x) *
      ∑ j ∈ range 1600, claim.weights.getD j 0 * bitF (statesOfB (inState h col) 4
        ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * v (segIndexB m) := by
    intro m hm
    have hR : ∀ x ∈ range (2 ^ h),
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (statesOfB (inState h col) 4 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
        eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim (segIndexB m) x) := by
      intro x hx
      have hx' := Finset.mem_range.1 hx
      have hd : (2 ^ h * m + x) / 2 ^ h = m := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
      have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
      conv_lhs => rw [← List.take_append_drop h claim.point]
      rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod]
      have hGin : ∑ j ∈ range 1600, claim.weights.getD j 0 *
          bitF (statesOfB (inState h col) 4 m x j) = GinFB h col claim (segIndexB m) x :=
        Finset.sum_congr rfl fun j hj ↦ by rw [states_input h col m x (Finset.mem_range.1 hj)]
      rw [hGin]
      ring
    exact (Finset.sum_congr rfl hR).trans (Finset.mul_sum ..).symm
  rw [Finset.sum_congr rfl logical, weighted_segments, Finset.sum_comm, show 150 = 6 * 25 by decide,
    sum_range_mulK 6 25]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  symm
  simp only [v, GinFB_eq, sliceMleFB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hml := Finset.mem_range.mp hm
  have hll := Finset.mem_range.mp hl
  have hzl := Finset.mem_range.mp hz
  rw [slotWtB, ite_eq_left (show 25 * m + l < 150 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

end EndB
end Lvm6.KBB.Six
