import Subfield32Novel
import LvmFieldKCorrect
import Mathlib.Algebra.Field.Subfield.Basic

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000000
namespace Lvm6.Subfield32
open LeanVM.Parameters

noncomputable def low : Subfield K := (iterateFrobenius K 2 32).eqLocusField (RingHom.id K)

def genSquares : Array Nat := #[0xb8c446ceee050a0a, 0xe59371a0b19f7702, 0x58ac9a23d208ac45, 0xfcc2ab3699fc7c7d, 0x4136253abfe763cc, 0xf54e22c979ae21e7, 0x13ebf348686a228f, 0x0f300ef40372f695, 0x07026204520f47a1, 0x10c30038cc7945b1, 0x4b576536101134c1, 0xb7b6abc7d8bb26c6, 0xe781f39faea42189, 0x5995840c03709c07, 0xadd8cfad80e0077e, 0xeb6c39c77714be65, 0x0fa3da6034886597, 0x0211ec3079bc9d15, 0x152d5e4c5a217611, 0x0bef6f6bb909b671, 0x43f11b479e12cfb6, 0xf124061f4de3f4c8, 0x174a39b554cc4c06, 0x0bd6e6fc618db6bf, 0x12b12a8a58cf4525, 0x0a2ae74e7abbc2bd, 0x13e82fee4dc2f24d, 0x0b214ac43e040b4d, 0x03e36c0ab6ee61e1, 0x45644822cf7152ad, 0xe1ffc8b0a7c42826, 0x580950107286b355, 0xb8c446ceee050a0a]
theorem genStep : ∀ j : Fin 32, Lvm.FK.sqN genSquares[j.val]! = genSquares[j.val+1]! := by decide
theorem frobN_succ' (n a : Nat) : Lvm.FK.frobN (n+1) a = Lvm.FK.sqN (Lvm.FK.frobN n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (Lvm.FK.sqN a)

theorem genTrace (n : Nat) (hn : n ≤ 32) : Lvm.FK.frobN n genSquares[0]! = genSquares[n]! := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frobN_succ', ih (by omega)]
    exact genStep ⟨n, by omega⟩

def coord (i : Nat) : Lvm.FK := ⟨coordinates[i]!.toUInt64⟩

end Lvm6.Subfield32
