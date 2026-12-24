import PackedDigest
namespace Lvm6.Balanced.LatePoint
open RecursionFast Finset Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
abbrev Block (l : Fin 3) (L : Log) := HiddenGroup l L → Digest
abbrev Completion (L : Log) := Block 0 L × Block 1 L × Block 2 L
def three (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L)) : Finset (Completion L) :=
  (a ×ˢ (univ ×ˢ univ)) ∪ (univ ×ˢ (b ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ c))
theorem triple_count (bits : Nat) (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^bits ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^bits ≤ Fintype.card (Block 1 L))
    (hc : c.card * 2^bits ≤ Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^bits ≤ 3 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) ha
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) hb
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) hc
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

def markedSet (l : Fin 3) : Finset (Block l []) := univ.filter fun a => MarkedFamily (iid l a)
def repeatedSet (l : Fin 3) : Finset (Block l []) := univ.filter fun a => Repeats 16 (iid l a)
def markedAny := three [] (markedSet 0) (markedSet 1) (markedSet 2)
def repeatedAny := three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)

private theorem add_joint {m r t n : Nat} (a : m * 2^256 ≤ 3*n) (b : r * 2^288 ≤ 3*n)
    (h : t ≤ m+r) : t * 2^288 ≤ (3 * 2^32 + 3) * n := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add _ b
  rw [show (2:Nat)^288 = 2^256 * 2^32 by decide, ← Nat.mul_assoc,
    Nat.mul_right_comm 3 (2^32) n]
  exact Nat.mul_le_mul_right _ a

theorem markedSet_bound (l : Fin 3) :
    (markedSet l).card * 2^256 ≤ Fintype.card (Block l []) := marked_digest l

theorem repeatedSet_bound (l : Fin 3) :
    (repeatedSet l).card * 2^288 ≤ Fintype.card (Block l []) := repeated_digest l

private theorem combine (L : Log) (a b : Finset (Completion L))
    (ha : a.card * 2^256 ≤ 3 * Fintype.card (Completion L))
    (hb : b.card * 2^288 ≤ 3 * Fintype.card (Completion L)) :
    (a ∪ b).card * 2^288 ≤ (3 * 2^32 + 3) * Fintype.card (Completion L) :=
  add_joint ha hb (card_union_le a b)

theorem joint :
    (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)).card * 2^288 ≤
      (3 * 2^32 + 3) * Fintype.card (Completion []) :=
  combine [] (three [] (markedSet 0) (markedSet 1) (markedSet 2))
     (three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2))
     (triple_count 256 [] _ _ _ (markedSet_bound 0) (markedSet_bound 1) (markedSet_bound 2))
     (triple_count 288 [] _ _ _ (repeatedSet_bound 0) (repeatedSet_bound 1) (repeatedSet_bound 2))

end
end Lvm6.Balanced.LatePoint
