import ProjectedTapeWords
import Lvm6QLinkBridge

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.QLink

/-- At 256-bit labels the label of a digest is the digest itself. -/
theorem trimDigest_full (d : Digest) : trimDigest d = d := rfl

/-- **A parent's four lanes, compared in full, are its label**: if the four words at `a` equal the four
words at `b`, which carry the digest `d`, they carry `d`'s label. -/
theorem full_digest_slice {d : Digest} {ws : List Word} {a b : Nat}
    (source : d.toList = wordsBytes ((ws.drop b).take 4))
    (ha : a+4 ≤ ws.length) (hb : b+4 ≤ ws.length)
    (eq : ∀ l < 4, lw ws (a+l) = lw ws (b+l)) :
    wordsBytes ((ws.drop a).take 4) = (trimDigest d).toList := by
  rw [trimDigest_full, source, slice_eq ha hb eq]

end Multiproof.TruncatedMerkle
