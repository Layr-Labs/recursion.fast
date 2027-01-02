import SmallCapsDense
import ShortFrontRecoverFold
import SmallCapsRestore

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord rDensePos denseBase)

def layoutWord (j : Nat) : Nat :=
  if j < 8190 then j
  else if j < 8270 then j + 6300
  else if j < 9339 then j + 10348
  else j + 12900

theorem frontSlots_length : frontSlots.length = 9384 := by
  decide +kernel

/-- Every logical word is a stored aligned word before the checkpoint, one of the 967 coded fields,
or a derived word. -/
theorem frontSlots_kind :
    frontSlots.all (fun w => decide ((w.2 = 8 ∧ w.1 % 8 = 0 ∧ w.1+8 ≤ 65576) ∨ (w.2 = 0 ∧ w.1 < 967) ∨
      w.2 = 9)) = true := by
  decide +kernel

theorem codedSpecs_length : codedSpecs.length = 967 := by decide +kernel

theorem frontWords_range (i : Nat) (hi : i < 9384) : layoutWord i < 22284 := by
  unfold layoutWord
  split_ifs <;> omega

theorem layoutWord_strict : StrictMono layoutWord := by
  intro a b h
  unfold layoutWord
  split_ifs <;> omega

end Multiproof.SmallCaps
