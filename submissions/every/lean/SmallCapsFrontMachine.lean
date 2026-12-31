import SmallCapsDense
import ShortFrontRecoverFold
import SmallCapsRestore

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord rDensePos denseBase)

def layoutWord (j : Nat) : Nat :=
  if j < 5747 then j
  else if j < 5803 then j + 4950
  else if j < 6371 then j + 8086
  else j + 10746

theorem frontSlots_length : frontSlots.length = 6411 := by
  decide +kernel

/-- Every logical word is a stored aligned word before the stream, or one of the 960 coded fields. -/
theorem frontSlots_kind :
    frontSlots.all (fun w => decide ((w.2 = 8 ∧ w.1 % 8 = 0 ∧ w.1+8 ≤ 43104) ∨ (w.2 = 0 ∧ w.1 < 960))) = true := by
  decide +kernel

theorem codedSpecs_length : codedSpecs.length = 960 := by decide +kernel

theorem frontWords_range (i : Nat) (hi : i < 6411) : layoutWord i < 17157 := by
  unfold layoutWord
  split_ifs <;> omega

theorem layoutWord_strict : StrictMono layoutWord := by
  intro a b h
  unfold layoutWord
  split_ifs <;> omega

end Multiproof.SmallCaps
