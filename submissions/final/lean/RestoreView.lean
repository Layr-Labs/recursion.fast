import StackGrid

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm6 Packed674.Unified.Terminal
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
noncomputable section

def recover (z pub : Nat → K) (i : Nat) : K :=
  if 3 ≤ i ∧ i < 11 then z (247837+(i-3))
  else if 15 ≤ i ∧ i < 105 then z (accStart+(i-15))
  else pub i

theorem redirected (s : Stack) (pub : Nat → K) :
    Placement.view s pub ∘ redirect =
    Placement.view s (recover (Placement.view s pub) pub) := by
  funext i
  simp only [Function.comp_apply,redirect]
  have at_pub (h : 1116160 ≤ i) (k : i < 1117184) (f : Nat → K) :
      Placement.view s f i = f (i-1116160) := by
    unfold Placement.view
    rw [ite_eq_right (show ¬ i < Placement.trY by change ¬ i < 1048576; omega),
      ite_eq_right (show ¬ i < Placement.sigY by change ¬ i < 1114112; omega),
      ite_eq_right (show ¬ i < Placement.pubY by exact Nat.not_lt.mpr h),ite_eq_left (show i < Placement.xsY from k)]
    rfl
  by_cases hi : 1116160 ≤ i ∧ i < 1117184
  · rw [at_pub hi.1 hi.2]
    unfold recover
    split_ifs <;> first | omega | (apply congrArg (Placement.view s pub); omega) |
      exact at_pub hi.1 hi.2 pub
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    unfold Placement.view
    by_cases h : i < Placement.pubY
    · simp only [h,ite_true]
    · have k : ¬ i < Placement.xsY := by
        change ¬ i < 1116160 at h
        change ¬ i < 1117184
        omega
      simp only [k,ite_false]

theorem restore_good (x original : Hdr) (s : Stack)
    (header : recover (Placement.view s (publicWords x)) (publicWords x) = publicWords original)
    (claimed : original.accIn = acc (Placement.view s (publicWords x)))
    (h : good x s) : Grid.matrix original ∧ parentSponge s ∧
      Ty.WiringRelE program liveLay (restoredWords s (publicWords original)) := by
  obtain ⟨a,b,c⟩ := h
  rw [redirected,header] at c
  refine ⟨?_,b,c⟩
  unfold Grid.matrix
  rw [claimed]
  exact a

end
end Packed674.Shared.PrivateGrid
