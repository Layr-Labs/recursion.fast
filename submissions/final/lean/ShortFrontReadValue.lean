import CompactEndian
import Lvm6XTop

namespace ShortFrontAligned
open RecursionFast Lvm.X

private theorem pack_word_at (bytes : List UInt8) {w : Nat} (hw : w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0 = toWord (ofLE ((bytes.drop (8 * w)).take 8)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]

def eight (p : Proof) (offset : Nat) : List UInt8 := (p.data.toList.drop offset).take 8

theorem eight_len (p : Proof) (offset : Nat) (h : offset + 8 ≤ p.size) :
    (eight p offset).length = 8 := by
  unfold eight
  rw [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data, Nat.min_eq_left (by omega)]

theorem physical_word_bits (c : Digest) (p : Proof) (L : Log) (index : Nat)
    (h : index < (p.size + 7) / 8) :
    (extractorInput c p L).toArray.getD (5 + index) 0 =
      toWord (ofLE (eight p (8 * index))) := by
  rw [getD_toArray, tape_getD_proof c p L h, ← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact h)]
  rfl

theorem mask_word_eight (w : Word) : w &&& toWord (256 ^ 8 - 1) = w := by
  rw [show toWord (256 ^ 8 - 1) = BitVec.allOnes 64 by decide]
  exact BitVec.and_allOnes

/-- The arithmetic performed by the dense-prefix input restoration. -/
def restoredValue (I : Array Word) (pos width : Nat) : Word :=
  let first := I.getD (5 + pos / 8) 0
  let off := pos % 8
  let joined := if off = 0 then first
    else (first >>> (8 * off)) + (I.getD (5 + pos / 8 + 1) 0 <<< (64 - 8 * off))
  joined &&& toWord (256 ^ width - 1)

end ShortFrontAligned
