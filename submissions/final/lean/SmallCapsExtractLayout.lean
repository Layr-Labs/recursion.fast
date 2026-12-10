import SmallCapsFrontMachine
import Lvm6XChain
import Lvm6P17Memo

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase)

def localOffset (off : Nat) : Nat :=
  if off < 60064 then off
  else if off < 133776 then off - 73200
  else if off < 179856 then off - 110640
  else off - 139408

def compactMsg (p : Nat) : Nat × Nat :=
  let m := msg6 P17 p
  (if m.2 = 0 then 0 else localOffset m.1, m.2)

def chainEntry (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg p).2), toWord (5+(compactMsg p).1/8), 0, 0]

def chainTable : List Word := (List.range (nCh6 P17+1)).flatMap chainEntry

def recoverPacked : XIR := recoverList frontSlots.zipIdx

def fallbackSlots : List ((Nat × Nat) × Nat) :=
  (List.range 8697).map fun i => ((8*layoutWord i, 8), i)

def recoverFallback : XIR := recoverList fallbackSlots

def allowedMsg (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 60064) ∨
      (133264 ≤ m.1 ∧ m.1+m.2 ≤ 133776) ∨
      (171216 ≤ m.1 ∧ m.1+m.2 ≤ 179856) ∨
      (208624 ≤ m.1 ∧ m.1+m.2 ≤ 208984)))

instance (m : Nat × Nat) : Decidable (allowedMsg m) := by
  unfold allowedMsg
  infer_instance

theorem msgs_kept : (msgs6 P17).all (fun m => decide (allowedMsg m)) = true := by
  decide +kernel

theorem layoutWord_local {m : Nat × Nat} (kept : allowedMsg m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset m.1 % 8 = 0 ∧ localOffset m.1/8+j < 8697 ∧
    layoutWord (localOffset m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 60064 := by omega
    have h₂ : m.1 / 8+j < 7508 := by omega
    simp [localOffset, h₁, layoutWord, h₂, ha]
    omega
  · have a : ¬ m.1 < 60064 := by omega
    have b : m.1 < 133776 := by omega
    have x : ¬ (m.1-73200)/8+j < 7508 := by omega
    have y : (m.1-73200)/8+j < 7572 := by omega
    simp [localOffset, a, b, layoutWord, x, y]
    omega
  · have a : ¬ m.1 < 60064 := by omega
    have b : ¬ m.1 < 133776 := by omega
    have c : m.1 < 179856 := by omega
    have x : ¬ (m.1-110640)/8+j < 7508 := by omega
    have y : ¬ (m.1-110640)/8+j < 7572 := by omega
    have z : (m.1-110640)/8+j < 8652 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega
  · have a : ¬ m.1 < 60064 := by omega
    have b : ¬ m.1 < 133776 := by omega
    have c : ¬ m.1 < 179856 := by omega
    have x : ¬ (m.1-139408)/8+j < 7508 := by omega
    have y : ¬ (m.1-139408)/8+j < 7572 := by omega
    have z : ¬ (m.1-139408)/8+j < 8652 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega

end Multiproof.SmallCaps
