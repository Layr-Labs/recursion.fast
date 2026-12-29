import RecursionFast.Library.Security

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- **The trim width `k`** of tag-0 labels: a label is the digest with the least-significant `k` bits of its
fourth packed (little-endian) 64-bit word cleared, that is the low `k` bits of byte 24 (`k < 8`).
`k = 4`: 252-bit labels (logCap `2^120`). This is the one constant the trim width is read from. -/
def trimBits : Nat := 4

/-- Clear the low `trimBits` bits of a byte (byte 24 of a digest). Clearing a trailing prefix of the
fourth 64-bit word preserves lexicographic word order on the log's sorted answer index. -/
def trimByte (b : UInt8) : UInt8 := (b >>> trimBits.toUInt8) <<< trimBits.toUInt8

theorem trimByte_toNat (b : UInt8) : (trimByte b).toNat = b.toNat / 2 ^ trimBits * 2 ^ trimBits := by
  revert b; decide

theorem trimByte_idempotent (b : UInt8) : trimByte (trimByte b) = trimByte b := by
  revert b; decide

theorem trimByte_inj {a b : UInt8} (h1 : trimByte a = trimByte b)
    (h2 : a.toNat % 2 ^ trimBits = b.toNat % 2 ^ trimBits) : a = b := by
  have ha := trimByte_toNat a
  have hb := trimByte_toNat b
  have hnat : (trimByte a).toNat = (trimByte b).toNat := congrArg UInt8.toNat h1
  have da := Nat.div_add_mod a.toNat (2 ^ trimBits)
  have db := Nat.div_add_mod b.toNat (2 ^ trimBits)
  exact UInt8.toFin_inj.mp (Fin.ext (by
    change a.toNat = b.toNat
    rw [ha, hb, Nat.mul_comm (a.toNat / _), Nat.mul_comm (b.toNat / _)] at hnat
    omega))

/-- **The tag-0 label** of a digest: byte 24 trimmed (`trimByte`), every other byte kept. -/
def trimDigest (d : Digest) : Digest :=
  d.set 24 (trimByte (d[24]'(by decide))) (by decide)

/-- The bits a label drops: the low `trimBits` bits of byte 24. -/
def trailingBits (d : Digest) : Fin (2 ^ trimBits) :=
  ⟨(d[24]'(by decide)).toNat % 2 ^ trimBits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem trimDigest_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest d) i =
      if i.val = 24 then (trimByte (d[24]'(by decide))).toFin
      else digestEquiv d i := by
  rcases i with ⟨j, hj⟩
  by_cases h : j = 24
  · subst j; simp [trimDigest, digestEquiv]
  · have h' : (24 : Nat) ≠ j := fun e => h e.symm
    simp [trimDigest, digestEquiv, h, h', Vector.getElem_set]

theorem trimDigest_get24 (d : Digest) :
    (trimDigest d)[24]'(by decide) = trimByte (d[24]'(by decide)) := by
  simp [trimDigest]

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  apply digestEquiv.injective
  funext i
  by_cases h24 : i.val = 24
  · simp only [trimDigest_byte, h24, ite_true, trimDigest_get24, trimByte_idempotent]
  · simp only [trimDigest_byte, h24, ite_false]

theorem restore_injective {a b : Digest} (front : trimDigest a = trimDigest b)
    (back : trailingBits a = trailingBits b) : a = b := by
  apply digestEquiv.injective
  funext i
  have hfront := congrArg (fun d => digestEquiv d i) front
  simp only [trimDigest_byte] at hfront
  by_cases h24 : i.val = 24
  · rw [if_pos h24, if_pos h24] at hfront
    have ht : trimByte (a[24]'(by decide)) = trimByte (b[24]'(by decide)) := UInt8.toFin_inj.mp hfront
    have hrem : (a[24]'(by decide)).toNat % 2 ^ trimBits = (b[24]'(by decide)).toNat % 2 ^ trimBits :=
      congrArg Fin.val back
    have heq : a[24]'(by decide) = b[24]'(by decide) := trimByte_inj ht hrem
    have hi : i = ⟨24, by decide⟩ := Fin.ext h24
    subst hi
    exact congrArg UInt8.toFin heq
  · rwa [if_neg h24, if_neg h24] at hfront

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

/-- The fourth packed word of a label: the word with its low `trimBits` bits cleared. -/
def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> trimBits) <<< trimBits

/-! ### Controls (252-bit labels, `trimBits = 4`) -/

/-- A sample digest: byte `i` is `0xA0 + i % 16` (bytes 0 and 16 are `0xA0`; byte 24 is `0xA8`, its low nibble nonzero). -/
private def ctlDigest : Digest := Vector.ofFn fun i => (0xA0 + i.val % 16).toUInt8

/-- Positive: the label clears exactly the low nibble of byte 24. -/
theorem ctl_trimDigest_pos : trimDigest ctlDigest = ctlDigest.set 24 0xA0 (by decide) := by decide

/-- Negative: bytes 25–27 and 31 are kept (the previous, narrower label also cleared 25–26 and the low nibble of 27). -/
theorem ctl_trimDigest_keeps :
    (trimDigest ctlDigest)[25] = ctlDigest[25] ∧ (trimDigest ctlDigest)[26] = ctlDigest[26] ∧
      (trimDigest ctlDigest)[27] = ctlDigest[27] ∧ (trimDigest ctlDigest)[31] = ctlDigest[31] ∧
      (trimDigest ctlDigest)[27] ≠ ctlDigest[27] &&& 0xF0 := by decide

/-- The label of a digest with byte 24 replaced depends only on the replacement's trim. -/
theorem kfix_trim_set (d : Digest) (b c : UInt8) (h : trimByte b = trimByte c) :
    trimDigest (d.set 24 b (by decide)) = trimDigest (d.set 24 c (by decide)) := by
  simp [trimDigest, h]

/-- The fibre: the 16 digests that differ in byte 24's low nibble share one label… -/
theorem ctl_fibre_same : ∀ i j : Fin 16,
    trimDigest (ctlDigest.set 24 (0xA0 + i.val.toUInt8) (by decide)) =
      trimDigest (ctlDigest.set 24 (0xA0 + j.val.toUInt8) (by decide)) := by
  have h : ∀ i : Fin 16, trimByte (0xA0 + i.val.toUInt8) = 0xA0 := by decide
  intro i j
  exact kfix_trim_set _ _ _ ((h i).trans (h j).symm)
/-- …and bit 4 of byte 24 is not in it. -/
theorem ctl_fibre_bit4 :
    trimDigest (ctlDigest.set 24 0xB0 (by decide)) ≠ trimDigest (ctlDigest.set 24 0xA0 (by decide)) := by decide

/-- `trimByte`: positive and negative. -/
theorem ctl_trimByte : trimByte 0xFF = 0xF0 ∧ trimByte 0x0F = 0 ∧ trimByte 0x10 = 0x10 := by decide

/-- `wordLabel`: clears 4 bits, not the former trim's 28. -/
theorem ctl_wordLabel :
    wordLabel 0xFFFFFFFFFFFFFFFF#64 = 0xFFFFFFFFFFFFFFF0#64 ∧
      wordLabel 0xFFFFFFFFFFFFFFFF#64 ≠ 0xFFFFFFFFF0000000#64 := by decide

end Multiproof.TruncatedMerkle
