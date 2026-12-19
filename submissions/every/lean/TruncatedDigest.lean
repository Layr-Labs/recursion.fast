import RecursionFast.Library.Security

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- Clear bytes 24–26 and the low nibble of byte 27: the least-significant 28 bits of the last
packed word. Clearing a trailing prefix of the fourth 64-bit word preserves lexicographic word
order on the log's sorted answer index. -/
def trimByte27 (b : UInt8) : UInt8 := b &&& 0xF0

theorem trimByte27_toNat (b : UInt8) : (trimByte27 b).toNat = b.toNat / 16 * 16 := by
  revert b; decide

theorem trimByte27_idempotent (b : UInt8) : trimByte27 (trimByte27 b) = trimByte27 b := by
  revert b; decide

theorem trimByte27_inj {a b : UInt8} (h1 : trimByte27 a = trimByte27 b)
    (h2 : a.toNat % 16 = b.toNat % 16) : a = b := by
  have ha := trimByte27_toNat a
  have hb := trimByte27_toNat b
  have hnat : (trimByte27 a).toNat = (trimByte27 b).toNat := congrArg UInt8.toNat h1
  exact UInt8.toFin_inj.mp (Fin.ext (by change a.toNat = b.toNat; omega))

def kept (i : Fin 32) : Prop := i.val < 24 ∨ 28 ≤ i.val

instance (i : Fin 32) : Decidable (kept i) := by
  unfold kept
  infer_instance

/-- **Labels are full digests** (logCap = 2^120): the label of a digest is the digest itself. Kept as a name so
that the readers' statements keep their form; `trimDigest d = d` holds by `rfl`. -/
def trimDigest (d : Digest) : Digest := d

theorem trimDigest_eq (d : Digest) : trimDigest d = d := rfl

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := rfl

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

/-- A label word is the whole word (full digests). -/
def wordLabel (w : BitVec 64) : BitVec 64 := w

theorem wordLabel_eq (w : BitVec 64) : wordLabel w = w := rfl

end Multiproof.TruncatedMerkle
