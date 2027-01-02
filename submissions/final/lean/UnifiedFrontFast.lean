import SparsePack016
import Lvm6KMultiTwB
section
namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
def adjusted (top : Bool) (c : KClaimF) := c.value - paddingF top c
theorem adjusted_dec (top : Bool) (c : KClaimF) :
    (adjusted top c).toE2 = Batch.target top c.dec := by
  rw [adjusted, toE2_sub', paddingF_dec]
  rfl
def bundleF (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjusted false sp.1 + μ * adjusted true sp.2 + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    physicalF false sp.1 k pt + invFrobFE2 k.1 μ * physicalF true sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * planeF o.ry k pt, tK k⟩⟩
end Packed674.Unified.Terminal.Grid
end
section
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
open LeanVM.Protocol.KeccakGkr (inState)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
def padState (top : Bool) :=
  if top then topStateOf 12 (column (fun _ => 0)) (output (fun _ => 0))
  else statesOfB (inState 12 (column (fun _ => 0))) 4
theorem pad_zero (top : Bool) {z j : Nat} (hz : activeZB 12 z) (hj : j < 1600)
    (hne : z ≠ 2051) : padState top (z/4096) (z%4096) j = false := by
  have hm : z/4096 < 6 := hz.1
  have hx : z%4096 < 4096 := Nat.mod_lt _ (by decide)
  have he : padState top (z/4096) (z%4096) j =
      spStateOff 0 12 (endpoint top (fun _ => 0)) (z/4096) (z%4096) j := by
    cases top
    · exact (bottom_endpoint _ _ _ _ hj).symm
    · exact (top_endpoint _ hm hx hj).symm
  rw [he, spStateOff]
  have hw : endpoint top (fun _ => 0) (z%4096 + 2^12*(0+25*(z/4096)+j/64)) = 0 := by
    cases top
    · simp only [endpoint, Bool.false_eq_true, ↓reduceIte, column, zero_add,
        show (2:Nat)^12 = 4096 by decide, Nat.add_mul_mod_self_left, Nat.mod_mod,
        Nat.add_mul_div_left _ _ (by decide : 0 < 4096), Nat.div_eq_of_lt hx, input, output,
        msg, stream, unpackStack32, mul_zero, add_zero, ite_self]
      split_ifs <;> first | (exfalso; omega) | rfl
    · simp [endpoint, unpackStack32]
  rw [hw, show (0 : K).toBitVec = 0 from rfl]
  simp
def padRow (top : Bool) (c : KClaimF) (z : Nat) : FE2 :=
  eqAtF c.point z * ∑ j ∈ range 1600,
    c.weights.toList.getD j 0 * bitF (padState top (z/4096) (z%4096) j)
theorem paddingF_row (top : Bool) (c : KClaimF) : paddingF top c = padRow top c 2051 := by
  unfold paddingF claimSumB
  rw [sum_eq_single 2051]
  · rw [ite_eq_left (by decide : activeZB 12 2051)]
    rfl
  · intro z _ hne
    split
    next hz =>
      refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => ?_)
      change _ * bitF (padState top (z/4096) (z%4096) j) = (0 : FE2)
      rw [pad_zero top hz (mem_range.mp hj) hne]
      simp [bitF]
    · rfl
  · intro hn; exact absurd (mem_range.mpr (by decide)) hn
def padMask (top : Bool) : Finset Nat :=
  (range 1600).filter fun j => padState top 0 2051 j
def bottomMask := padMask false
def topMask := padMask true
def paddingOpt (top : Bool) (c : KClaimF) : FE2 :=
  eqAtF c.point 2051 * ∑ j ∈ (if top then topMask else bottomMask), c.weights.toList.getD j 0
theorem paddingOpt_eq (top : Bool) (c : KClaimF) : paddingOpt top c = paddingF top c := by
  rw [paddingF_row, padRow, paddingOpt, show (if top then topMask else bottomMask) = padMask top by
    cases top <;> rfl, padMask, sum_filter]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  change (if padState top 0 2051 j then _ else _) = _ * bitF (padState top 0 2051 j)
  cases padState top 0 2051 j <;> simp [bitF]
end Packed674.Unified.Terminal.Placement
end
