import Checks
namespace Trial
open Lvm Lvm.Loop.Build Lvm6 Lvm6.V LeanVM.Parameters LeanVM.Protocol.Whir
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable def dotAt (cs : List FK) (s : List FE2) (n : Nat) : E2 :=
  ∑ j ∈ Finset.range n, FE2.toE2 (s.getD j 0) * algebraMap K E2 (FK.toBF64 (cs.getD j 0))
private theorem high_part (a : FK) (d k r : Nat) (cs : List FK) (s : List FE2)
    (hk : k ≤ 20) (hr : r ≤ 8) (small : r ≤ 2^k)
    (coeff : ∀ i < r, cs.getD i 0 =
      fastMul ((nwF a).getD d 0) (novN (nwF a) i k)) :
    dotAt cs s r = FE2.toE2 (highEvalF d r s (nwF a)) := by
  rw [dotAt,highEvalF,toE2_mul',toE2_ofK',toE2_sumR,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [coeff i h,fastMul_eq,FK.toBF64_mul,map_mul,toE2_mul',toE2_ofK',
    novN_eq a i k hk (lt_of_lt_of_le h small),
    novN_eq a i 3 (by decide) (lt_of_lt_of_le h hr)]
  ac_rfl
theorem row_coefficients (x : Nat) (s : List FE2) :
    (coefficients x 15 7).length = 7 ∧
    dotAt (coefficients x 15 7) s 7 = FE2.toE2 (highEvalF 15 7 s (nwF (kOf x))) := by
  constructor
  · simp [coefficients]
  apply high_part _ _ 3 _ _ _ (by decide) (by decide) (by decide)
  intro i hi
  simp [coefficients,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi : i < (List.range 7).length)]
theorem final_coefficients (x : Nat) (s : List FE2) :
    (coefficients x 9 518).length = 518 ∧
    dotAt (coefficients x 9 518) s 518 =
      FE2.toE2 (fpolyEvalF 9 6 s (nwF (kOf x))) := by
  let a := kOf x
  let w := nwF a
  let lo := (List.range 512).map fun i => novN w i 9
  let hi := (List.range 6).map fun i => fastMul (w.getD 9 0) (novN w i 9)
  have size : lo.length = 512 := by simp [lo]
  have eq : coefficients x 9 518 = lo ++ hi := rfl
  rw [eq]
  constructor
  · simp [size,hi]
  rw [dotAt,show 518 = 512 + 6 by decide,Finset.sum_range_add,fpolyEvalF,toE2_add',toE2_sumR]
  congr 1
  · refine Finset.sum_congr rfl fun i h => ?_
    have lt : i < 512 := Finset.mem_range.mp h
    rw [toE2_mul',toE2_ofK',List.getD_eq_getElem?_getD (l := lo ++ hi),
      List.getElem?_append_left (by omega)]
    simp [lo,List.getElem?_map,List.getElem?_eq_getElem
      (by simpa using lt : i < (List.range 512).length),a,w]
  · have hh := high_part a 9 9 6 hi (s.drop 512) (by decide) (by decide) (by decide)
      (by
        intro i h
        simp [hi,w,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem
          (by simpa using h : i < (List.range 6).length)])
    rw [show (2:Nat)^9 = 512 by decide, ← hh,dotAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop,
      List.getElem?_append_right (by omega : lo.length ≤ 512+i),size,Nat.add_sub_cancel_left]
end Trial
