import RecursionFast.Library.Security

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-! # 252-bit labels

A label is a digest with the low nibble of byte 24 cleared: the least-significant 4 bits of the fourth packed 64-bit
word (bits 4 to 63 of that word are kept). Clearing a trailing prefix of the fourth word preserves lexicographic word
order on the log's sorted answer index. A projected value has `2^4` preimages (`card_trim_fiber`). -/

/-- Clear the low nibble of a byte. -/
def trimByte24 (b : UInt8) : UInt8 := b &&& 0xF0

theorem trimByte24_toNat (b : UInt8) : (trimByte24 b).toNat = b.toNat / 16 * 16 := by
  revert b; decide

theorem trimByte24_idempotent (b : UInt8) : trimByte24 (trimByte24 b) = trimByte24 b := by
  revert b; decide

theorem trimByte24_inj {a b : UInt8} (h1 : trimByte24 a = trimByte24 b)
    (h2 : a.toNat % 16 = b.toNat % 16) : a = b := by
  have ha := trimByte24_toNat a
  have hb := trimByte24_toNat b
  have hnat : (trimByte24 a).toNat = (trimByte24 b).toNat := congrArg UInt8.toNat h1
  exact UInt8.toFin_inj.mp (Fin.ext (by change a.toNat = b.toNat; omega))

/-- **The label of a digest**: the low nibble of byte 24 cleared (252 bits kept). -/
def trimDigest (d : Digest) : Digest :=
  d.set 24 (trimByte24 (d[24]'(by decide))) (by decide)

/-- The cleared bits. -/
def trailingBits (d : Digest) : Fin 16 :=
  ⟨(d[24]'(by decide)).toNat % 16, Nat.mod_lt _ (by decide)⟩

theorem trimDigest_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest d) i =
      if i.val = 24 then (trimByte24 (d[24]'(by decide))).toFin else digestEquiv d i := by
  rcases i with ⟨j, hj⟩
  by_cases h : j = 24
  · subst j; simp [trimDigest, digestEquiv]
  · have x : 24 ≠ j := fun e => h e.symm
    simp [trimDigest, digestEquiv, h, x]

theorem trimDigest_get24 (d : Digest) :
    (trimDigest d)[24]'(by decide) = trimByte24 (d[24]'(by decide)) := by
  simp [trimDigest]

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  apply digestEquiv.injective
  funext i
  by_cases h24 : i.val = 24
  · simp only [trimDigest_byte, h24, ite_true, trimDigest_get24, trimByte24_idempotent]
  · simp [trimDigest_byte, h24]

theorem restore_injective {a b : Digest} (front : trimDigest a = trimDigest b)
    (back : trailingBits a = trailingBits b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases h24 : i.val = 24
  · have hfront := congrArg (fun d => digestEquiv d ⟨24, by decide⟩) front
    simp only [trimDigest_byte, ite_true] at hfront
    have ht : trimByte24 (a[24]'(by decide)) = trimByte24 (b[24]'(by decide)) :=
      UInt8.toFin_inj.mp hfront
    have hrem : (a[24]'(by decide)).toNat % 16 = (b[24]'(by decide)).toNat % 16 :=
      congrArg Fin.val back
    have heq : a[24]'(by decide) = b[24]'(by decide) := trimByte24_inj ht hrem
    have hi : i = ⟨24, by decide⟩ := Fin.ext h24
    subst hi
    exact congrArg UInt8.toFin heq
  · have hfront := congrArg (fun d => digestEquiv d i) front
    simpa only [trimDigest_byte, h24, ite_false] using hfront

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

/-- A label word: the fourth packed word with its low 4 bits cleared. -/
def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> 4) <<< 4

/-! ## Fibres of the projection -/

set_option maxRecDepth 1500
attribute [local irreducible] Finset.univ

/-- At most `2^4` digests have a given label. -/
theorem card_trim_fiber (t : Digest) :
    (Finset.univ.filter fun a : Digest => trimDigest a = t).card ≤ 2 ^ 4 := by
  classical
  calc (Finset.univ.filter fun a : Digest => trimDigest a = t).card
      ≤ (Finset.univ : Finset (Fin 16)).card := by
        apply Finset.card_le_card_of_injOn trailingBits (fun _ _ => Finset.mem_univ _)
        intro a ha b hb h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
        exact restore_injective (ha.trans hb.symm) h
    _ = 2 ^ 4 := by simp

/-- At most `2^4·|T|` digests have a label in `T`. -/
theorem card_trim_mem_le (T : Finset Digest) :
    (Finset.univ.filter fun a : Digest => trimDigest a ∈ T).card ≤ T.card * 2 ^ 4 := by
  classical
  calc (Finset.univ.filter fun a : Digest => trimDigest a ∈ T).card
      ≤ (T.biUnion fun t => Finset.univ.filter fun a : Digest => trimDigest a = t).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_biUnion.mpr ⟨trimDigest a, ha, by simp⟩
    _ ≤ T.card * 2 ^ 4 := Finset.card_biUnion_le_card_mul _ _ _ fun t _ => card_trim_fiber t

end Multiproof.TruncatedMerkle
