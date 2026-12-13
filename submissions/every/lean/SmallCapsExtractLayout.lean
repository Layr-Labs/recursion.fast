import SmallCapsFrontMachine
import Lvm6XChain
import Lvm6P17Memo

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase)

def localOffset (off : Nat) : Nat :=
  if off < 30360 then off
  else if off < 101672 then off - 70800
  else if off < 141928 then off - 102416
  else off - 129040

def compactMsg (p : Nat) : Nat × Nat :=
  let m := msg6 P17 p
  (if m.2 = 0 then 0 else localOffset m.1, m.2)

def chainEntry (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg p).2), toWord (5+(compactMsg p).1/8), 0, 0]

def chainTable : List Word := (List.range (nCh6 P17+1)).flatMap chainEntry

def recoverPacked : XIR := recoverList frontSlots.zipIdx

def fallbackSlots : List ((Nat × Nat) × Nat) :=
  (List.range 4984).map fun i => ((8*layoutWord i, 8), i)

def recoverFallback : XIR := recoverList fallbackSlots

def allowedMsg (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 30360) ∨
      (101160 ≤ m.1 ∧ m.1+m.2 ≤ 101672) ∨
      (133288 ≤ m.1 ∧ m.1+m.2 ≤ 141928) ∨
      (168552 ≤ m.1 ∧ m.1+m.2 ≤ 168912)))

instance (m : Nat × Nat) : Decidable (allowedMsg m) := by
  unfold allowedMsg
  infer_instance

theorem msgs_kept : (msgs6 P17).all (fun m => decide (allowedMsg m)) = true := by
  decide +kernel

theorem layoutWord_local {m : Nat × Nat} (kept : allowedMsg m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset m.1 % 8 = 0 ∧ localOffset m.1/8+j < 4984 ∧
    layoutWord (localOffset m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 30360 := by omega
    have h₂ : m.1 / 8+j < 3795 := by omega
    simp [localOffset, h₁, layoutWord, h₂, ha]
    omega
  · have a : ¬ m.1 < 30360 := by omega
    have b : m.1 < 101672 := by omega
    have x : ¬ (m.1-70800)/8+j < 3795 := by omega
    have y : (m.1-70800)/8+j < 3859 := by omega
    simp [localOffset, a, b, layoutWord, x, y]
    omega
  · have a : ¬ m.1 < 30360 := by omega
    have b : ¬ m.1 < 101672 := by omega
    have c : m.1 < 141928 := by omega
    have x : ¬ (m.1-102416)/8+j < 3795 := by omega
    have y : ¬ (m.1-102416)/8+j < 3859 := by omega
    have z : (m.1-102416)/8+j < 4939 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega
  · have a : ¬ m.1 < 30360 := by omega
    have b : ¬ m.1 < 101672 := by omega
    have c : ¬ m.1 < 141928 := by omega
    have x : ¬ (m.1-129040)/8+j < 3795 := by omega
    have y : ¬ (m.1-129040)/8+j < 3859 := by omega
    have z : ¬ (m.1-129040)/8+j < 4939 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega

end Multiproof.SmallCaps
