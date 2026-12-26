import SmallCapsFillLayout
import SmallCapsFillLate

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase)

attribute [local irreducible] fillSources reqs fillTab

theorem layeredFill_word (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hs : raw.size = 178272)
    (dense : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 9384 →
      rd s.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0)
    (e : Bool × Nat × Nat) (he : e ∈ fillTab) :
    cpV (extractorInput c p L).toArray s.M (relocatedSource e) =
      cpV (extractorInput c raw L).toArray s.M e := by
  rcases e with ⟨b,src,dst⟩
  cases b
  · have h := List.all_eq_true.mp fillWords_checked _ he
    simp only [fillWordOk, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨before,fit⟩ := h
    have behind := List.all_eq_true.mp fillTab_late _ he
    simp only [fillLate, Bool.false_eq_true, if_false, decide_eq_true_eq] at behind
    let j := localOffset (8*(src-5))/8
    have ⟨_, bound, addr⟩ := layoutWord_local fit (by decide : (8:Nat) ≠ 0) (j := 0) (by norm_num)
    have kept : fillHi ≤ 8*j := localOffset_late fit (by decide : (8:Nat) ≠ 0) behind.1
    have under : 8*j+8 ≤ tailLo := localOffset_below fit (by decide : (8:Nat) ≠ 0) behind.2
    have offset : layoutWord j = src-5 := by simpa [j] using addr
    have range : j < 9384 := by simpa [j] using bound
    change rd s.M (denseBase+j) = (extractorInput c raw L).toArray.getD src 0
    have below := frontWords_range j range
    rw [offset] at below
    rw [dense j kept under range, offset, show src = 5+(src-5) by omega, getD_toArray,
      tape_getD_proof c raw L (by omega), ← List.getD_eq_getElem _ 0, Nat.add_sub_cancel_left]
  · rfl

end Multiproof.SmallCaps
