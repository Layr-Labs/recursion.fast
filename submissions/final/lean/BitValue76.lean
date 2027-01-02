import Sponge76Decode
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
def bitSlice (ry : List FE2) (k : Fin 32) :=
  ∑ i ∈ range 16384, (sumRangeFE2 128 (planePage k (ry.drop 14))).toE2 *
    (eqAtFB ((ry.take 14).map (invFrobFE2 k.val)) i).toE2 *
    ofK2 (Bridge.unpack z (planeStart+i))
private theorem split_point (ry : List FE2) (len : ry.length = 21) (k : Fin 32)
    (i d : Nat) (hi : i < 16384) :
    (invFrobFE2 k.val (eqAtFB (ry.drop 14) d)).toE2 *
      (eqAtFB ((ry.take 14).map (invFrobFE2 k.val)) i).toE2 =
      invFrobE2 k.val (eqAtF (ry.map FE2.toE2) (i+16384*d)) := by
  have n : (ry.take 14).length = 14 := by simp [len]
  have e := eqAtF_append (ry.take 14) (ry.drop 14) (i+16384*d)
  have div : (i+16384*d)/2^14 = d := by omega
  have low : eqAtF (ry.take 14) (i+16384*d) = eqAtF (ry.take 14) i := by
    rw [eqAtF_mod _ (i+16384*d),n,show (i+16384*d)%2^14=i by omega]
  rw [List.take_append_drop,n,div,low] at e
  have map : ((ry.take 14).map (invFrobFE2 k.val)).map FE2.toE2 =
      ((ry.take 14).map FE2.toE2).map (invFrobE2 k.val) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.val x
  rw [← toE2_eqAtF,e,FE2.fe2_mul_eq,invFrobE2_mul,toE2_invFrobFE2,
    eqAtFB_eq,eqAtFB_eq,toE2_eqAtF,toE2_eqAtF,map,← invFrobE2_eqAtF,toE2_eqAtF,mul_comm]
theorem bit_value (ry : List FE2) (len : ry.length = 21) :
    Sponge.evaluate (bitSlice z ry) =
      atPoint (2^21) (ry.map FE2.toE2) (bits (Bridge.unpack z)) := by
  unfold bitSlice atPoint
  simp only [sumRangeFE2_eq,toE2_sum,sum_mul]
  rw [show 2^21 = 16384*128 by decide,sum_range_mulW,sum_comm]
  rw [Sponge.evaluate_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Sponge.evaluate_sum]
  refine sum_congr rfl fun d _ => ?_
  have hi' := mem_range.mp hi
  by_cases hd : 32 ≤ d ∧ d < 45
  · have hb : isBit (i+16384*d) := by unfold isBit page; omega
    let j : Fin 32 := ⟨d-32,by omega⟩
    have e : algebraMap K E2 (bits (Bridge.unpack z) (i+16384*d)) =
        bitOf32 (Bridge.unpack z (planeStart+i)) j := by
      simp only [bits,hb,↓reduceIte,bitOf32,j,
        show (i+16384*d)/page=d by unfold page; omega,
        show (i+16384*d)%page=i by unfold page; omega]
      change (algebraMap K E2 (if _ then 1 else 0)) = _
      split <;> simp_all [planeStart,bitBase,K.lane]
    rw [e,bitOf32_eq_tr32 (Bridge.unpack_low z _),mul_sum,Sponge.evaluate]
    refine sum_congr rfl fun k _ => ?_
    rw [planePage,dite_eq_left hd,FE2.fe2_mul_eq,toE2_tau32FE2,mul_right_comm _ (tau32E2 _),
      split_point ry len k i d hi',mul_assoc,frobE2_mul,frobE2_invFrobE2]
  · have hb : ¬ isBit (i+16384*d) := by unfold isBit page; omega
    simp [bits,hb,Sponge.evaluate,planePage,hd,frobE2_zero]
def combinedSlice (r : Result) (k : Fin 32) :=
  Sponge.slices z r.core.sp.1 r.core.sp.2 r.core.μ.toE2 k +
    invFrobE2 k.val (r.core.μ.toE2 * r.core.μ.toE2) * bitSlice z r.core.wire.ry k
theorem combined_initial (r : Result) (len : r.core.wire.ry.length = 21) :
    Sponge.evaluate (combinedSlice z r) =
      Sponge.observed z r.core.sp.1 r.core.sp.2
        (atPoint (2^21) (r.core.wire.ry.map FE2.toE2) (bits (Bridge.unpack z))) r.core.μ.toE2 := by
  unfold combinedSlice Sponge.observed Sponge.slices
  rw [Sponge.evaluate_add,Sponge.evaluate_mul,bit_value z _ len,Sponge.evaluate_add,Sponge.evaluate_mul]
theorem combined_final (r : Result) :
    Public.decoded z r =
      (∑ k : Fin 32, (r.core.state.weights k).toE2 * combinedSlice z r k) +
      invOnePlusG * (spans.map (unscaled z r.core.wire.ry)).sum + linkValue z r := by
  rw [Public.decoded,Sponge.final_value]
  simp only [combinedSlice,mul_add,sum_add_distrib,Compact.Batch.decode]
  rw [← add_assoc,← add_assoc,add_right_comm _ (invOnePlusG * _)]
  apply congrArg (· + linkValue z r)
  apply congrArg (· + invOnePlusG * (spans.map (unscaled z r.core.wire.ry)).sum)
  apply congrArg (_ + ·)
  simp only [planeFactor,bitSlice,FE2.fe2_mul_eq,toE2_invFrobFE2,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
end
end Trial.Entry.Capture
