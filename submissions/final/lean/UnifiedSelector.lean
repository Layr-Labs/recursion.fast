import Lvm6MultiaffBase

namespace Packed674.Unified
open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front Lvm6 Finset
set_option autoImplicit false

/-- The extra high bit selects the original row address space. -/
def region (m : ℕ) (b : Bool) (q : Stack) : Stack :=
  fun i => if b then q (2^m + i) else q i

def bit (b : Bool) : E2 := if b then 1 else 0

def extendSlice (b : Bool) (s : SliceClaim) : SliceClaim :=
  ⟨s.pt ++ [bit b], s.s⟩

def extendClaim (m : ℕ) (b : Bool) (c : StackClaim6) : StackClaim6 :=
  ⟨fun p => c.1 (p.take m) * eqPt [bit b] (p.drop m), c.2⟩

theorem cube_halves (m : ℕ) (f : List E2 → ℕ → E2) :
    ∑ i : Fin (2^(m+1)), f (boolPt (m+1) i) i =
    (∑ i : Fin (2^m), f (boolPt m i ++ [0]) i) +
    (∑ i : Fin (2^m), f (boolPt m i ++ [1]) (2^m+i.val)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (boolPt (m+1) i) i) _,
      Fin.sum_univ_eq_sum_range (fun i => f (boolPt m i ++ [0]) i) _,
      Fin.sum_univ_eq_sum_range (fun i => f (boolPt m i ++ [1]) (2^m+i)) _,
      pow_succ, Nat.mul_two, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [boolPt, List.range_succ, Nat.testBit_lt_two_pow (mem_range.mp hi)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have low : boolPt m (2^m+i) = boolPt m i := by
      unfold boolPt
      exact List.map_congr_left fun j hj => by rw [Nat.testBit_two_pow_add_gt (List.mem_range.mp hj)]
    have high : boolPt (m+1) (2^m+i) = boolPt m (2^m+i) ++ [1] := by
      simp [boolPt, List.range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (mem_range.mp hi)]
    rw [high, low]

theorem select_bit (a b : Bool) : eqPt [bit a] [bit b] = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [eqPt, bit] <;> exact CharTwo.add_self_eq_zero _

theorem split_eq (x y : List E2) (a b : E2) (h : x.length = y.length) :
    eqPt (x ++ [a]) (y ++ [b]) = eqPt x y * eqPt [a] [b] := by
  unfold eqPt
  rw [List.zipWith_append h, List.prod_append]

theorem slice_region (m : ℕ) (b : Bool) (s : SliceClaim) (hs : s.pt.length = m) (q : Stack) :
    (extendSlice b s).Holds (m+1) q ↔ s.Holds m (region m b q) := by
  unfold SliceClaim.Holds extendSlice
  apply forall_congr'
  intro z
  rw [cube_halves m (fun p i => eqPt (s.pt ++ [bit b]) p * bitE (q i) z)]
  have split (i : ℕ) (a d : E2) :=
    split_eq s.pt (boolPt m i) d a (by simp [hs, boolPt])
  cases b <;> simp [split, region, bit, show eqPt [0] [0] = 1 from select_bit false false,
    show eqPt [0] [1] = 0 from select_bit false true, show eqPt [1] [0] = 0 from select_bit true false,
    show eqPt [1] [1] = 1 from select_bit true true]

theorem claim_region (m : ℕ) (b : Bool) (c : StackClaim6) (q : Stack) :
    (extendClaim m b c).Holds (m+1) q ↔ c.Holds m (region m b q) := by
  unfold StackClaim6.Holds
  rw [cube_halves m (fun p i => (extendClaim m b c).1 p * algebraMap K E2 (q i))]
  have len (i : ℕ) : (boolPt m i).length = m := by simp [boolPt]
  cases b <;> simp [extendClaim, List.drop_left' (len _), List.take_left' (len _),
    region, bit, show eqPt [0] [0] = 1 from select_bit false false,
    show eqPt [0] [1] = 0 from select_bit false true, show eqPt [1] [0] = 0 from select_bit true false,
    show eqPt [1] [1] = 1 from select_bit true true]

theorem extend_multiaffine (m : ℕ) (b : Bool) (c : StackClaim6) (hc : c.Multiaffine m) :
    (extendClaim m b c).Multiaffine (m+1) := by
  intro pt hpt
  rw [cube_halves m (fun p _ => (extendClaim m b c).1 p * eqPt p pt)]
  have len (i : ℕ) : (boolPt m i).length = m := by simp [boolPt]
  have hp : (pt.take m).length = m := by simp [hpt]
  have factor (i : ℕ) (a : E2) :
      eqPt (boolPt m i ++ [a]) pt = eqPt (boolPt m i) (pt.take m) * eqPt [a] (pt.drop m) := by
    conv_lhs => rw [← List.take_append_drop m pt]
    unfold eqPt
    rw [List.zipWith_append ((len i).trans hp.symm), List.prod_append]
  cases b <;> simp [extendClaim, List.drop_left' (len _), List.take_left' (len _), factor,
    bit, show eqPt [0] [0] = 1 from select_bit false false,
    show eqPt [0] [1] = 0 from select_bit false true, show eqPt [1] [0] = 0 from select_bit true false,
    show eqPt [1] [1] = 1 from select_bit true true, hc _ hp, Finset.sum_mul, mul_assoc]

end Packed674.Unified
