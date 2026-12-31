import SmallCapsFrontMachine
import NonceCode
import Lvm6XChain
import Lvm6P17Memo

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase)

def localOffset (off : Nat) : Nat :=
  if off < 45976 then off
  else if off < 86024 then off - 39600
  else if off < 115656 then off - 64688
  else off - 85968

def compactMsg (p : Nat) : Nat × Nat :=
  let m := msg6 P17 p
  (if m.2 = 0 then 0 else localOffset m.1, m.2)

def chainEntry (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg p).2), toWord (5+(compactMsg p).1/8), 0, 0]

def chainTable : List Word := (List.range (nCh6 P17+1)).flatMap chainEntry

/-- The stored words of the front, with their logical index. -/
def staticSlots : List ((Nat × Nat) × Nat) := frontSlots.zipIdx.filter fun x => x.1.2 == 8

/-- The coded fields, in stream order: code and logical index. -/
def codedSlots : List (NonceCode.Spec × Nat) :=
  (frontSlots.zipIdx.filter fun x => x.1.2 == 0).map fun x => (codedSpecs.getD x.1.1 ⟨0, 0, 0⟩, x.2)

/-- Restore the stored words, then decode the coded fields. -/
def recoverPacked : XIR := .seq (recoverList staticSlots) (NonceCode.decodeFront streamBase codedSlots)

theorem codedSlots_specs : codedSlots.map Prod.fst = codedSpecs := by decide +kernel

/-- The `i`-th coded field is the logical word that names it. -/
theorem codedSlots_index :
    frontSlots.zipIdx.all (fun x => x.1.2 != 0 || (codedSlots.map Prod.snd).getD x.1.1 6411 == x.2) = true := by
  decide +kernel

theorem codedSlots_length : codedSlots.length = 960 := by decide +kernel

def fallbackSlots : List ((Nat × Nat) × Nat) :=
  (List.range 6411).map fun i => ((8*layoutWord i, 8), i)

def recoverFallback : XIR := recoverList fallbackSlots

def allowedMsg (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 45976) ∨
      (85576 ≤ m.1 ∧ m.1+m.2 ≤ 86024) ∨
      (111112 ≤ m.1 ∧ m.1+m.2 ≤ 115656) ∨
      (136936 ≤ m.1 ∧ m.1+m.2 ≤ 137256)))

instance (m : Nat × Nat) : Decidable (allowedMsg m) := by
  unfold allowedMsg
  infer_instance

theorem msgs_kept : (msgs6 P17).all (fun m => decide (allowedMsg m)) = true := by
  decide +kernel

theorem layoutWord_local {m : Nat × Nat} (kept : allowedMsg m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset m.1 % 8 = 0 ∧ localOffset m.1/8+j < 6411 ∧
    layoutWord (localOffset m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 45976 := by omega
    have h₂ : m.1 / 8+j < 5747 := by omega
    simp [localOffset, h₁, layoutWord, h₂, ha]
    omega
  · have a : ¬ m.1 < 45976 := by omega
    have b : m.1 < 86024 := by omega
    have x : ¬ (m.1-39600)/8+j < 5747 := by omega
    have y : (m.1-39600)/8+j < 5803 := by omega
    simp [localOffset, a, b, layoutWord, x, y]
    omega
  · have a : ¬ m.1 < 45976 := by omega
    have b : ¬ m.1 < 86024 := by omega
    have c : m.1 < 115656 := by omega
    have x : ¬ (m.1-64688)/8+j < 5747 := by omega
    have y : ¬ (m.1-64688)/8+j < 5803 := by omega
    have z : (m.1-64688)/8+j < 6371 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega
  · have a : ¬ m.1 < 45976 := by omega
    have b : ¬ m.1 < 86024 := by omega
    have c : ¬ m.1 < 115656 := by omega
    have x : ¬ (m.1-85968)/8+j < 5747 := by omega
    have y : ¬ (m.1-85968)/8+j < 5803 := by omega
    have z : ¬ (m.1-85968)/8+j < 6371 := by omega
    simp [localOffset, a, b, c, layoutWord, x, y, z]
    omega

end Multiproof.SmallCaps
