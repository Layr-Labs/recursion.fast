import LvmNovelBasis

set_option autoImplicit false
namespace Lvm6.Subfield32
open LeanVM.Parameters

/-- Add the indicated source bit into a set of target bits. The target mask omits the source, so the same operation reverses it. -/
structure Shear where
  bit : Nat
  targets : Nat
  deriving DecidableEq, Repr

namespace Shear

def Good (s : Shear) : Prop := s.targets < 2^64 ∧ s.targets.testBit s.bit = false
instance (s : Shear) : Decidable s.Good := inferInstanceAs (Decidable (_ ∧ _))

def run (s : Shear) (a : Nat) : Nat := if a.testBit s.bit then a ^^^ s.targets else a

theorem invol (s : Shear) (hg : s.Good) (a : Nat) : s.run (s.run a) = a := by
  unfold run
  cases h : a.testBit s.bit <;> simp [h, Nat.testBit_xor, hg.2, Nat.xor_assoc]

theorem additive (s : Shear) (a b : Nat) : s.run (a ^^^ b) = s.run a ^^^ s.run b := by
  unfold run
  cases h : a.testBit s.bit <;> cases k : b.testBit s.bit <;> simp [h,k,Nat.testBit_xor]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases s.targets.testBit i <;> decide

theorem bounded (s : Shear) (hg : s.Good) {a : Nat} (ha : a < 2^64) : s.run a < 2^64 := by
  unfold run
  split
  · exact Nat.xor_lt_two_pow ha hg.1
  · exact ha

end Shear

def change : List Shear → Nat → Nat
  | [], a => a
  | s::ss, a => change ss (s.run a)

theorem change_inj {ss : List Shear} (hg : ∀ s ∈ ss, s.Good) : Function.Injective (change ss) := by
  induction ss with
  | nil => exact fun _ _ eq => eq
  | cons s ss ih =>
    intro a b h
    have hs := hg s (by simp)
    have h' : s.run a = s.run b := ih (fun v hv => hg v (by simp [hv])) h
    simpa [s.invol hs] using congrArg s.run h'

theorem change_xor (ss : List Shear) (a b : Nat) : change ss (a ^^^ b) = change ss a ^^^ change ss b := by
  induction ss generalizing a b with
  | nil => rfl
  | cons s ss ih => simp only [change, Shear.additive, ih]

theorem change_bounded {ss : List Shear} (hg : ∀ s ∈ ss, s.Good) {a : Nat} (ha : a < 2^64) :
    change ss a < 2^64 := by
  induction ss generalizing a with
  | nil => exact ha
  | cons s ss ih =>
    exact ih (fun v hv => hg v (by simp [hv])) (s.bounded (hg s (by simp)) ha)

end Lvm6.Subfield32
