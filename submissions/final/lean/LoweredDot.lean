import SpeedProjection

namespace Packed674.Columns14.Internal.Lowered
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- A separate argument boundary keeps both tables outside the lookup loop.
private def product (v t : Pages) (m : Nat) : Built Pages :=
  ⟨fun i => m2B (v i) (t (i/m))⟩

/-- Cache the five middle digits and the remaining high digits separately. -/
def high (q : List FE2) : Built Pages :=
  let p := q.drop 2
  let v := (eqTable (p.take 5)).read
  let t := (eqTable (p.drop 5)).read
  let m := 2^(p.take 5).length
  product v t m

theorem high_eq (q : List FE2) : (high q).read = eqAtFB (q.drop 2) := by
  funext i
  simp only [high,product,eqTable_eq,cacheEq_eq,m2B_mul,eqAtFB_eq,← eqAtF_append,List.take_append_drop]

private theorem page_eq (routes : Array (Option Nat)) (ls top : Pages) (vals : Array FE2) (j : Nat) (hj : j < 8192) :
    (routedProducts routes ls top vals).getD (j%8192) 0 =
      top (j%4) * tileWeightAt routes ls vals (j/4) := by
  rw [routedProducts_eq,routeArrayAt,Nat.mod_eq_of_lt hj,Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]
  simp only [tileWeightAt]
  split <;> simp only [mul_zero,mul_assoc]

private theorem collapse_aux (q : List FE2) (hq : 2 ≤ q.length) (tile top p : Pages)
    (support : ∀ j < 8192, p j = top (j%4) * tile (j/4))
    (a b n : Nat) (h : 4*b+4*n ≤ 8192) :
    ScalarRank.dot (ScalarRank.raw (high q).read) tile a b n *
      sumRangeFE2 4 (fun i => m2B ((eqTable (q.take 2)).read i) (top i)) =
    ScalarRank.dot (ScalarRank.raw (fun i => m2B ((eqTable (q.take 7)).read i)
      ((eqTable (q.drop 7)).read (i/2^(q.take 7).length))))
      p (4*a) (4*b) (4*n) := by
  have hs (k : Nat) : eqAtF q k = eqAtF (q.take 2) (k%4) * eqAtF (q.drop 2) (k/4) := by
    have ht : (q.take 2).length = 2 := by simp [Nat.min_eq_left hq]
    conv_lhs => rw [← List.take_append_drop 2 q,eqAtF_append,eqAtF_mod (q.take 2),ht]
    rfl
  simp only [ScalarRank.dot_eq,sumRangeFE2_eq,high_eq,eqTable_eq,cacheEq_eq,m2B_mul,
    eqAtFB_eq,← eqAtF_append,List.take_append_drop]
  rw [sum_range_mulW 4 n,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [support (4*b+(j+4*i)) (by omega), hs,
    show (4*a+(j+4*i))%4 = j by omega, show (4*a+(j+4*i))/4 = a+i by omega,
    show (4*b+(j+4*i))%4 = j by omega, show (4*b+(j+4*i))/4 = b+i by omega]
  ac_rfl

/-- Every aligned group of four pages shares a tile. The two low wire digits
contract against the same four top coefficients throughout the window. -/
theorem collapse (q : List FE2) (hq : 2 ≤ q.length) (ls top : Pages) (vals : Array FE2)
    (a b n : Nat) (h : 4*b+4*n ≤ 8192) :
    ScalarRank.dot (ScalarRank.raw (high q).read) (tileWeight ls vals) a b n *
      sumRangeFE2 4 (fun i => m2B ((eqTable (q.take 2)).read i) (top i)) =
    ScalarRank.dot (ScalarRank.raw (fun i => m2B ((eqTable (q.take 7)).read i)
      ((eqTable (q.drop 7)).read (i/2^(q.take 7).length))))
      (fun i => (routedProducts routes ls top vals).getD (i%8192) 0) (4*a) (4*b) (4*n) := by
  exact collapse_aux q hq (tileWeight ls vals) top _ (page_eq routes ls top vals) a b n h

end Packed674.Columns14.Internal.Lowered
