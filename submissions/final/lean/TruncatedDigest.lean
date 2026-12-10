import RecursionFast.Library.Security

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- Clear bytes 24–26, the least-significant 24 bits of the last packed word.
The full answer and its projection are adjacent under the extractor's
lexicographic ordering on the four little-endian words. -/
def kept (i : Fin 32) : Prop := i.val < 24 ∨ 27 ≤ i.val

instance (i : Fin 32) : Decidable (kept i) := by
  unfold kept
  infer_instance

def trimDigest (d : Digest) : Digest :=
  ((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)

def trailingBytes (d : Digest) (j : Fin 3) : Fin 256 :=
  digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩

theorem trimDigest_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest d) i = if kept i then digestEquiv d i else 0 := by
  have top := i.isLt
  obtain ⟨j, hj⟩ := i
  rcases (show j = 24 ∨ j = 25 ∨ j = 26 ∨ j < 24 ∨ 27 ≤ j by omega) with
    h | h | h | h | h
  · subst j; simp [trimDigest, digestEquiv, kept]
  · subst j; simp [trimDigest, digestEquiv, kept]
  · subst j; simp [trimDigest, digestEquiv, kept]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    simp [trimDigest, digestEquiv, kept, h, x24, x25, x26]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    simp [trimDigest, digestEquiv, kept, h, x24, x25, x26]

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  apply digestEquiv.injective
  funext i
  by_cases low : kept i <;> simp [trimDigest_byte,low]

theorem restore_injective {a b : Digest} (front : trimDigest a = trimDigest b)
    (back : trailingBytes a = trailingBytes b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases low : kept i
  · simpa only [trimDigest_byte,ite_eq_left low] using congrArg (fun d => digestEquiv d i) front
  · simp only [kept, not_or, not_lt] at low
    let j : Fin 3 := ⟨i.val - 24, by have := i.isLt; omega⟩
    have index : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [trailingBytes,index] using congrFun back j

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> 24) <<< 24

end Multiproof.TruncatedMerkle
