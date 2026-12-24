import SmallCapsFrontMachine

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast

theorem foldl_concat (g : Nat × Nat → ByteArray) :
    ∀ (slots : List (Nat × Nat)) (acc : ByteArray),
      slots.foldl (fun acc f => acc ++ g f) acc = acc ++ concat (slots.map g)
  | [], acc => by simp [concat]
  | f :: rest, acc => by
    rw [List.foldl_cons, foldl_concat g rest]
    change acc ++ g f ++ concat (rest.map g) = acc ++ (g f ++ concat (rest.map g))
    rw [ByteArray.append_assoc]

theorem assemble_eq (g : Nat × Nat → ByteArray) (slots : List (Nat × Nat)) :
    assemble g slots = concat (slots.map g) := by
  unfold assemble
  rw [foldl_concat, ByteArray.empty_append]

theorem expandedFront_words {packed front : Proof} (h : expandFront packed = some front) :
    front = concat (frontSlots.map (frontPiece packed (codedValues packed))) := by
  unfold expandFront at h
  split at h
  · contradiction
  · rw [← assemble_eq]
    exact (Option.some.inj h).symm

end Multiproof.SmallCaps
