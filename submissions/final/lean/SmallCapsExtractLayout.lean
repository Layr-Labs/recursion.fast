import SmallCapsFrontMachine
import Lvm6XChain
import Lvm6P17Memo

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase)

def localOffset (off : Nat) : Nat :=
  if off < 62544 then off
  else if off < 132680 then off - 68640
  else if off < 175696 then off - 109248
  else off - 126528

def compactMsg (p : Nat) : Nat × Nat :=
  let m := msg6 P17 p
  (if m.2 = 0 then 0 else localOffset m.1, m.2)

def chainEntry (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg p).2), toWord (5+(compactMsg p).1/8), 0, 0]

def chainTable : List Word := (List.range (nCh6 P17+1)).flatMap chainEntry

def recoverPacked : XIR := recoverList frontSlots.zipIdx

def fallbackSlots : List ((Nat × Nat) × Nat) :=
  (List.range 8341).map fun i => ((8*layoutWord i, 8), i)

def recoverFallback : XIR := recoverList fallbackSlots

def allowedMsg (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 62544) ∨
      (131184 ≤ m.1 ∧ m.1+m.2 ≤ 132680) ∨
      (173288 ≤ m.1 ∧ m.1+m.2 ≤ 175696) ∨
      (192976 ≤ m.1 ∧ m.1+m.2 ≤ 193256)))

instance (m : Nat × Nat) : Decidable (allowedMsg m) := by
  unfold allowedMsg
  infer_instance

theorem msgs_kept : (msgs6 P17).all (fun m => decide (allowedMsg m)) = true := by
  decide +kernel

theorem layoutWord_local {m : Nat × Nat} (kept : allowedMsg m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset m.1 % 8 = 0 ∧ localOffset m.1/8+j < 8341 ∧
    layoutWord (localOffset m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 62544 := by omega
    have h₂ : m.1 / 8+j < 7818 := by omega
    simp [localOffset, h₁, layoutWord, h₂, ha]
    omega
  · have a : ¬ m.1 < 62544 := by omega
    have b : m.1 < 132680 := by omega
    have x : ¬ (m.1-68640)/8+j < 7818 := by omega
    have y : (m.1-68640)/8+j < 8005 := by omega
    simp [localOffset, a, b, layoutWord, x, y]
    omega
  · have a : ¬ m.1 < 62544 := by omega
    have b : ¬ m.1 < 132680 := by omega
    have c : m.1 < 175696 := by omega
    have x : ¬ (m.1-109248)/8+j < 7818 := by omega
    have y : ¬ (m.1-109248)/8+j < 8005 := by omega
    have z : (m.1-109248)/8+j < 8306 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega
  · have a : ¬ m.1 < 62544 := by omega
    have b : ¬ m.1 < 132680 := by omega
    have c : ¬ m.1 < 175696 := by omega
    have x : ¬ (m.1-126528)/8+j < 7818 := by omega
    have y : ¬ (m.1-126528)/8+j < 8005 := by omega
    have z : ¬ (m.1-126528)/8+j < 8306 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega

end Multiproof.SmallCaps
