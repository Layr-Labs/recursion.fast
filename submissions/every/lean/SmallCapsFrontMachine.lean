import SmallCapsDense
import ShortFrontRecoverFold
import SmallCapsRestore

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord rDensePos denseBase)

def layoutWord (j : Nat) : Nat :=
  if j < 5489 then j
  else if j < 5545 then j + 9450
  else if j < 6625 then j + 14130
  else j + 17842

theorem frontSlots_length : frontSlots.length = 6670 := by
  decide +kernel

/-- Every logical word is a stored aligned word before the stream, or one of the 667 coded fields. -/
theorem frontSlots_kind :
    frontSlots.all (fun w => decide ((w.2 = 8 ∧ w.1 % 8 = 0 ∧ w.1+8 ≤ 47968) ∨ (w.2 = 0 ∧ w.1 < 667))) = true := by
  decide +kernel

theorem codedSpecs_length : codedSpecs.length = 667 := by decide +kernel

theorem frontWords_range (i : Nat) (hi : i < 6670) : layoutWord i < 24512 := by
  unfold layoutWord
  split_ifs <;> omega

theorem layoutWord_strict : StrictMono layoutWord := by
  intro a b h
  unfold layoutWord
  split_ifs <;> omega

end Multiproof.SmallCaps
