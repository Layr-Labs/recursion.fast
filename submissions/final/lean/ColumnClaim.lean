import ColumnMLE

namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

/-- Executable version over the verifier's word field. -/
def physical (c : FClaim) : FClaim := ⟨eval c.f, c.v⟩

theorem physical_dec (c : FClaim) : (physical c).dec.1 = eval c.dec.1 := by
  funext p
  simp only [physical,FClaim.dec,eval,← coe_tE,map_list_sum,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply,term,coe_tE,toE2_mul',toE2_eqAtF,
    ← List.map_drop,← List.map_take,List.map_append,map_toE2_ofE2,← Grid.cube_map,Ty.boolPt_eq_bitsF]

theorem physical_mle (c : FClaim) (h : Ring.Claim.Mle 21 c.dec) :
    Ring.Claim.Mle 21 (physical c).dec := by
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  rw [physical_dec]
  exact eval_ma (Grid.from_mle h)

theorem physical_cube (c : FClaim) (i : Nat) (hi : i < 2^21) :
    (physical c).dec.1 (boolPt 21 i) = place (fun j => c.dec.1 (boolPt 21 j)) i := by
  rw [physical_dec,eval_cube _ i hi]

/-- An arbitrary physical witness is projected back to the supported pages.
No promise about an adversary's padding is needed. -/
theorem logical_holds (c : FClaim) (q : Stack) :
    (physical c).dec.Holds 21 q ↔ c.dec.Holds 21 (restore q) := by
  let w := fun i => c.dec.1 (boolPt 21 i)
  let f := fun i => algebraMap K E2 (restore q i)
  have hf : Supported f := by
    intro i _ h
    simp [f,restore,h]
  have termEq (i : Nat) (hi : i < 2^21) :
      (physical c).dec.1 (boolPt 21 i) * algebraMap K E2 (q i) = place f i * place w i := by
    rw [physical_cube c i hi]
    by_cases h : used (i/1024)
    · obtain ⟨_,hl,ht⟩ := source_spec hi h
      simp [place,w,f,h,restore,hl,ht,mul_comm]
    · simp [place,h]
  unfold StackClaim6.Holds
  rw [Fin.sum_univ_eq_sum_range (fun i => (physical c).dec.1 (boolPt 21 i) *
        algebraMap K E2 (q i)) (2^21),
      Fin.sum_univ_eq_sum_range (fun i => c.dec.1 (boolPt 21 i) *
        algebraMap K E2 (restore q i)) (2^21),
      sum_congr rfl (fun i h => termEq i (mem_range.mp h)),dot f w hf]
  simp only [w,f,mul_comm]
  rfl

theorem honest_holds (c : FClaim) (q : Stack) (h : Supported q) :
    (physical c).dec.Holds 21 (place q) ↔ c.dec.Holds 21 q := by
  rw [logical_holds]
  unfold StackClaim6.Holds
  simp only [restore_place q h (Fin.isLt _)]

end Packed674.Columns14
