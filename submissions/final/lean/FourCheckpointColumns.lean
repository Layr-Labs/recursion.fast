import LvmKeccakLinear
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Lvm6.KBB.Four

section Columns

variable {F : Type} [Field F] [CharP F 2]

abbrev Columns (F : Type) := ZMod 5 → ZMod 64 → F

/-- On column parities, theta adds two translated copies. Negative strides give its transpose. -/
def parityPass (a : ZMod 5) (b : ZMod 64) (v : Columns F) : Columns F :=
  fun x z ↦ v x z + v (x-a) z + v (x+a) (z-b)

/-- Squaring a pass doubles its shifts because the two translations commute. -/
theorem parityPass_sq (a : ZMod 5) (b : ZMod 64) (v : Columns F) :
    parityPass a b (parityPass a b v) = parityPass (a+a) (b+b) v := by
  funext x z
  simp only [parityPass, sub_add_cancel, add_sub_cancel_right,
    sub_sub, add_assoc]
  linear_combination (v (x-a) z + v (x+a) (z-b) + v x (z-b)) *
    (CharTwo.add_self_eq_zero (1:F))

private theorem pass_twice (n : ℕ) (v : Columns F) :
    parityPass n n (parityPass n n v) = parityPass (2*n) (2*n) v := by
  simp only [parityPass_sq, two_mul]

/-- At stride 64 the bit coordinate stops moving; the 5-cycle pass has an explicit inverse. -/
private theorem pass_last (v : Columns F) :
    parityPass 128 128 (parityPass 64 64 v) = v := by
  have h64 : (64 : ZMod 64) = 0 := by decide
  have h128 : (128 : ZMod 64) = 0 := by decide
  have c1 : (64 : ZMod 5) = 4 := by decide
  have c2 : (128 : ZMod 5) = 3 := by decide
  funext x z
  simp only [parityPass, h64, h128, c1, c2, sub_eq_add_neg, neg_zero, add_zero, add_assoc]
  have x4 : (-(4:ZMod 5)) = 1 := by decide
  have x3 : (-(3:ZMod 5)) = 2 := by decide
  simp only [x4, x3]
  -- Reduce only the finite column shifts, leaving the field vector arbitrary.
  simp only [show (2+1 : ZMod 5) = 3 by decide, show (2+4 : ZMod 5) = 1 by decide,
    show (3+1 : ZMod 5) = 4 by decide, show (3+4 : ZMod 5) = 2 by decide]
  linear_combination (v (x+1) z + v (x+2) z + v (x+3) z + v (x+4) z) *
    (CharTwo.add_self_eq_zero (1:F))

/-- Seven passes recover parities at the preceding checkpoint. -/
def recoverColumns (v : Columns F) : Columns F :=
  parityPass 128 128 (parityPass 32 32 (parityPass 16 16 (parityPass 8 8
    (parityPass 4 4 (parityPass 2 2 (parityPass 1 1 v))))))

theorem recover_parities (v : Columns F) :
    recoverColumns (parityPass 1 1 v) = v := by
  unfold recoverColumns
  have p1 := pass_twice 1 v
  have p2 := pass_twice 2 v
  have p4 := pass_twice 4 v
  have p8 := pass_twice 8 v
  have p16 := pass_twice 16 v
  have p32 := pass_twice 32 v
  norm_num1 at p1 p2 p4 p8 p16 p32
  rw [p1, p2, p4, p8, p16, p32]
  exact pass_last v

theorem parities_recover [Finite F] (v : Columns F) :
    parityPass 1 1 (recoverColumns v) = v := by
  have inv : Function.LeftInverse (recoverColumns (F := F)) (parityPass 1 1) :=
    recover_parities
  obtain ⟨u, rfl⟩ := Finite.surjective_of_injective inv.injective v
  rw [recover_parities]

/-- Reflection of both cyclic coordinates exchanges a shift with its transpose. -/
def reflectColumns (v : Columns F) : Columns F := fun x z ↦ v (-x) (-z)

theorem reflect_reflect (v : Columns F) : reflectColumns (reflectColumns v) = v := by
  funext x z
  simp [reflectColumns]

theorem reflect_pass (a : ZMod 5) (b : ZMod 64) (v : Columns F) :
    reflectColumns (parityPass a b v) = parityPass (-a) (-b) (reflectColumns v) := by
  funext x z
  simp only [reflectColumns, parityPass, sub_eq_add_neg, neg_add, neg_neg]

/-- Inverse parity pass for a vector of public column weights. -/
def recoverWeights (v : Columns F) : Columns F := reflectColumns (recoverColumns (reflectColumns v))

theorem recover_weights (v : Columns F) :
    recoverWeights (parityPass (-1) (-1) v) = v := by
  simp only [recoverWeights, reflect_pass, neg_neg, recover_parities, reflect_reflect]

theorem weights_recover [Finite F] (v : Columns F) :
    parityPass (-1) (-1) (recoverWeights v) = v := by
  have inv : Function.LeftInverse (recoverWeights (F := F)) (parityPass (-1) (-1)) :=
    recover_weights
  obtain ⟨u, rfl⟩ := Finite.surjective_of_injective inv.injective v
  rw [recover_weights]

abbrev LaneGrid (F : Type) := ZMod 5 → Fin 5 → ZMod 64 → F

def colParities (v : LaneGrid F) : Columns F := fun x z ↦ ∑ y, v x y z

/-- Mixing a parity correction into all five rows also mixes it into their sum. -/
def mixColumns (v : LaneGrid F) (d : Columns F) : LaneGrid F :=
  fun x y z ↦ v x y z + d x z

theorem col_mix (v : LaneGrid F) (d : Columns F) :
    colParities (mixColumns v d) = colParities v + d := by
  funext x z
  simp only [colParities, mixColumns, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Pi.add_apply]
  have five (t : F) : 5 • t = t := by
    rw [show (5:ℕ) = 2+2+1 by decide, add_nsmul, add_nsmul, one_nsmul, two_nsmul,
      CharTwo.add_self_eq_zero, zero_add]
  rw [five]

/-- The state transform using the specified column pass. The forward theta uses (1,1);
the public weight transform uses (-1,-1). -/
def mixPass (a : ZMod 5) (b : ZMod 64) (v : LaneGrid F) : LaneGrid F :=
  let p := colParities v
  mixColumns v (parityPass a b p + p)

private theorem add_cancel_pair (a b : F) : a+b+b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem col_mixPass (a : ZMod 5) (b : ZMod 64) (v : LaneGrid F) :
    colParities (mixPass a b v) = parityPass a b (colParities v) := by
  rw [mixPass, col_mix]
  funext x z
  simp only [Pi.add_apply]
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

def unmixPass (recover : Columns F → Columns F) (v : LaneGrid F) : LaneGrid F :=
  mixColumns v (recover (colParities v) + colParities v)

theorem unmix_mix (a : ZMod 5) (b : ZMod 64) (recover : Columns F → Columns F)
    (inv : Function.LeftInverse recover (parityPass a b)) (v : LaneGrid F) :
    unmixPass recover (mixPass a b v) = v := by
  rw [unmixPass, col_mixPass, inv]
  funext x y z
  simp only [mixPass, mixColumns, Pi.add_apply]
  rw [show ∀ h p q : F, h + (p + q) + (q + p) = h by
    intro h p q
    rw [add_assoc, add_assoc p q, ← add_assoc q q, CharTwo.add_self_eq_zero, zero_add,
      CharTwo.add_self_eq_zero, add_zero]]

end Columns

end Lvm6.KBB.Four
