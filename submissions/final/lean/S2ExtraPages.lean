import S2ColumnProjection
import PrivateLoops

/-! ## S2ExtraPages: 2-layer `S2` extra-linear-form projection (`projectExtra2L_eq`) and combined
front-claim acceptance (`check2L`), completely decoupled from 3-layer `Columns14.project14`. -/
namespace Packed674.S2.Projection2L
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced Lvm6.Tower32 Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir BEEP Machine Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Packed674.Columns14.Internal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

noncomputable section

def extraProject2L (e : Extra) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let lo0 := lowPoint2L false ws
  let lo1 := lowPoint2L true ws
  BEEP.sumFour (fun k => twist ((4 - k) % 4) (
    e.run (fun i =>
      eqAtFB (lo0.map (twist k)) i * (routedPages2L false ws eq.poly k).getD (i / 256) 0 +
      eqAtFB (lo1.map (twist k)) i * (routedPages2L true ws eq.poly k).getD (i / 256) 0)))
    eq.lambda dualCoordinates.2.2

theorem extraProject2L_def (e : Extra) (eq : Equation) :
    extraProject2L e eq =
      BEEP.sumFour (fun k => twist ((4 - k) % 4) (
        e.pages ((lowPoint2L false eq.alphas.toList).map (twist k))
          (routedPages2L false eq.alphas.toList eq.poly k) +
        e.pages ((lowPoint2L true eq.alphas.toList).map (twist k))
          (routedPages2L true eq.alphas.toList eq.poly k)))
        eq.lambda dualCoordinates.2.2 := by
  have hrun (k : Nat) :
      e.run (fun i =>
        eqAtFB ((lowPoint2L false eq.alphas.toList).map (twist k)) i *
          (routedPages2L false eq.alphas.toList eq.poly k).getD (i / 256) 0 +
        eqAtFB ((lowPoint2L true eq.alphas.toList).map (twist k)) i *
          (routedPages2L true eq.alphas.toList eq.poly k).getD (i / 256) 0) =
      e.pages ((lowPoint2L false eq.alphas.toList).map (twist k))
        (routedPages2L false eq.alphas.toList eq.poly k) +
      e.pages ((lowPoint2L true eq.alphas.toList).map (twist k))
        (routedPages2L true eq.alphas.toList eq.poly k) := by
    apply FE2.toE2_injective
    rw [Extra.run_decode, toE2_add', Extra.pages, Extra.pages, Extra.run_decode, Extra.run_decode,
      ← map_add]
    congr 1
  unfold extraProject2L
  exact congrArg (fun f => BEEP.sumFour f eq.lambda dualCoordinates.2.2)
    (funext fun k => congrArg (twist ((4 - k) % 4)) (hrun k))

theorem extraProject2L_eq (e : Extra) (eq : Equation) (len : eq.alphas.toList.length = 10) :
    (extraProject2L e eq).toE2 = project2LSpec e.claim eq := by
  let ws := eq.alphas.toList
  have hsum_k (k : Fin 4) :
      dualCoordinates.2.2.toE2 * (twists k).symm (
        (e.pages ((lowPoint2L false ws).map (twist k.val)) (routedPages2L false ws eq.poly k.val) +
         e.pages ((lowPoint2L true ws).map (twist k.val)) (routedPages2L true ws eq.poly k.val)).toE2) =
      ∑ idx : Fin totalSlots, column2L (dualWord2L e.claim) idx k *
        (kernel ws idx.val * (eq.poly.getD (idx.val / 1024) 0).toE2) := by
    rw [toE2_add',
      Extra.expanded e _ _ (by simp only [routedPages2L, Array.size_ofFn]),
      Extra.expanded e _ _ (by simp only [routedPages2L, Array.size_ofFn]),
      ← sum_add_distrib, map_sum, mul_sum]
    have hrew : ∀ i ∈ range (2^21),
        dualCoordinates.2.2.toE2 * (twists k).symm
          (cubeWeight e.claim i * kernel ((lowPoint2L false ws).map (twist k.val)) i *
              ((routedPages2L false ws eq.poly k.val).getD (i / 256) 0).toE2 +
           cubeWeight e.claim i * kernel ((lowPoint2L true ws).map (twist k.val)) i *
              ((routedPages2L true ws eq.poly k.val).getD (i / 256) 0).toE2) =
        if live2L i then
          dual ⟨i % 4, Nat.mod_lt _ (by decide)⟩ * (twists k).symm (cubeWeight e.claim i) *
            (kernel ws (toSlot i) * (eq.poly.getD (toSlot i / 1024) 0).toE2)
        else 0 := by
      intro i hi
      have hi' := mem_range.mp hi
      have hfac : cubeWeight e.claim i * kernel ((lowPoint2L false ws).map (twist k.val)) i *
            ((routedPages2L false ws eq.poly k.val).getD (i / 256) 0).toE2 +
          cubeWeight e.claim i * kernel ((lowPoint2L true ws).map (twist k.val)) i *
            ((routedPages2L true ws eq.poly k.val).getD (i / 256) 0).toE2 =
          cubeWeight e.claim i * (
            kernel ((lowPoint2L false ws).map (twist k.val)) i * ((routedPages2L false ws eq.poly k.val).getD (i / 256) 0).toE2 +
            kernel ((lowPoint2L true ws).map (twist k.val)) i * ((routedPages2L true ws eq.poly k.val).getD (i / 256) 0).toE2) := by
        ring
      rw [hfac, map_mul, mul_left_comm, pair_weight_at ws len eq.poly k i hi']
      split <;> [ring; simp]
    rw [sum_congr rfl hrew, sum_live_eq_sum_slots]
    refine sum_congr rfl fun idx _ => ?_
    rw [column2L, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : usedSlot idx.val
    · have hf := fromSlot_spec idx.isLt hu u.isLt
      have hmod : (⟨fromSlot idx.val u.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u :=
        Fin.ext hf.2.2.2
      rw [ite_eq_left hu, dualWord2L, ite_eq_left hu, hf.2.2.1, hmod]
    · rw [ite_eq_right hu, dualWord2L, ite_eq_right hu, map_zero, mul_zero, zero_mul]
  rw [extraProject2L_def, sumFour_eq]
  unfold project2LSpec
  have hterm (k : Fin 4) :
      eq.lambda.toE2 ^ k.val * (dualCoordinates.2.2.toE2 *
        (twist ((4 - k.val) % 4)
          (e.pages ((lowPoint2L false ws).map (twist k.val)) (routedPages2L false ws eq.poly k.val) +
           e.pages ((lowPoint2L true ws).map (twist k.val)) (routedPages2L true ws eq.poly k.val))).toE2) =
      ∑ idx : Fin totalSlots,
        (eq.lambda.toE2 ^ k.val * column2L (dualWord2L e.claim) idx k) *
          (kernel ws idx.val * (eq.poly.getD (idx.val / 1024) 0).toE2) := by
    rw [twist_inverse k, hsum_k k, mul_sum]
    refine sum_congr rfl fun idx _ => ?_
    ring
  rw [sum_congr rfl (fun k _ => hterm k), sum_comm]
  refine sum_congr rfl fun idx _ => ?_
  rw [sum_mul]

theorem combined2L_word (e : Extra) (c : FClaim) (idx : Fin totalSlots) (u : Fin 4) :
    dualWord2L (e.combined c) idx u = dualWord2L c idx u + dualWord2L e.claim idx u := by
  unfold dualWord2L cubeWeight
  simp only [Extra.combined_dec]
  split <;> simp

theorem combined2L_projection (e : Extra) (c : FClaim) (eq : Equation) :
    project2LSpec (e.combined c) eq = project2LSpec c eq + project2LSpec e.claim eq := by
  unfold project2LSpec
  rw [← sum_add_distrib]
  refine sum_congr rfl fun idx _ => ?_
  rw [← add_mul]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  congr 1
  unfold column2L
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [combined2L_word, map_add, mul_add]

theorem check2L {x : Hdr} {r : Packed674.Compact.Result} {e : Extra} {eq : Equation}
    (ok : (r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 10 && decide (numBands ≤ eq.poly.size) &&
      fastProject2L r eq + extraProject2L e eq == eq.required) = true) :
    eq.alphas.toList.length = 10 ∧ numBands ≤ eq.poly.size ∧
    project2LSpec (e.combined (r.claim x)) eq = eq.required.toE2 := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hb, ht⟩, len⟩, sz⟩, valid⟩ := ok
  have n : eq.alphas.toList.length = 10 := by rw [Array.length_toList, len]
  refine ⟨n, sz, ?_⟩
  rw [combined2L_projection, ← fastProject2L_eq x r (r.mle x) eq n hb ht,
    ← extraProject2L_eq e eq n, ← toE2_add', valid]

end
end Packed674.S2.Projection2L
