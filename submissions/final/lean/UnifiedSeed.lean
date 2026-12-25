import UnifiedForest

namespace Packed674.FiatShamir
open RecursionFast Lvm6 Lvm6.Inner4Ary Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem header_read (p : Proof) (sz : headerBytes ≤ p.size) (i : ℕ) (bound : i+32 ≤ headerBytes) :
    readDigestAt (p.extract 0 headerBytes) i = readDigestAt p i := by
  apply Vector.ext
  intro k hk
  have limit : i + k < min headerBytes p.data.size - 0 := by
    change headerBytes ≤ p.data.size at sz
    omega
  simp only [readDigestAt,Vector.getElem_ofFn,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
    Array.getElem?_extract,limit,↓reduceIte,Nat.zero_add]

/-- Every input used by the interactive verifier is a function of the
    first authenticated transcript message. This includes the public key. -/
theorem seed_valid {π : Proof} {h : Header} (read : parse π = some h)
    (valid : validHeader h = true) :
    ValidSeedHdr4 (transcriptHeader h) 0 (nodeHeader h,treeHeader h) := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  cases Option.some.inj read
  simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
  have sz : headerBytes ≤ π.size := by rw [valid.1.1.1]; decide
  have bound : 7 < min headerBytes π.data.size - 0 := by
    change headerBytes ≤ π.data.size at sz
    have : headerBytes = 952 := rfl
    omega
  refine ⟨?_,?_,rfl,?_⟩
  · have eq : (π.extract 0 8).data.getD 7 0 = 50 := by rw [bad.2]; decide
    have b : 7 < min 8 π.data.size - 0 := by
      change headerBytes ≤ π.data.size at sz
      have : headerBytes = 952 := rfl
      omega
    simpa only [transcriptHeader,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
      Array.getElem?_extract,b,bound,↓reduceIte] using eq
  · simp only [transcriptHeader,ByteArray.size_extract,min_eq_left sz,Nat.sub_zero]
  · simp only [seedPair,transcriptHeader,nodeHeader,treeHeader,ByteArray.extract_extract,
      Nat.zero_add,min_eq_left (by decide : 920 ≤ headerBytes),
      header_read π sz 72 (by decide),header_read π sz 104 (by decide),
      header_read π sz 136 (by decide),header_read π sz 168 (by decide)]

end Packed674.FiatShamir
