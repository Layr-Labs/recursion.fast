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

def trimDigest (d : Digest) : Digest :=
  (((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set 27
    (trimByte27 (d[27]'(by decide))) (by decide)

def trailingBits (d : Digest) : (Fin 3 → Fin 256) × Fin 16 :=
  (fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩,
   ⟨(d[27]'(by decide)).toNat % 16, Nat.mod_lt _ (by decide)⟩)

theorem trimDigest_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest d) i =
      if i.val = 27 then (trimByte27 (d[27]'(by decide))).toFin
      else if kept i then digestEquiv d i else 0 := by
  rcases i with ⟨j, hj⟩
  rcases (show j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j < 24 ∨ 28 ≤ j by omega) with
    h | h | h | h | h | h
  · subst j; simp [trimDigest, digestEquiv, kept]
  · subst j; simp [trimDigest, digestEquiv, kept]
  · subst j; simp [trimDigest, digestEquiv, kept]
  · subst j; simp [trimDigest, digestEquiv]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have n27 : j ≠ 27 := by omega
    simp [trimDigest, digestEquiv, kept, h, x24, x25, x26, x27, n27]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have n27 : j ≠ 27 := by omega
    simp [trimDigest, digestEquiv, kept, h, x24, x25, x26, x27, n27]

theorem trimDigest_get27 (d : Digest) :
    (trimDigest d)[27]'(by decide) = trimByte27 (d[27]'(by decide)) := by
  simp [trimDigest]

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  apply digestEquiv.injective
  funext i
  by_cases h27 : i.val = 27
  · simp only [trimDigest_byte, h27, ite_true, trimDigest_get27, trimByte27_idempotent]
  · by_cases low : kept i <;> simp [trimDigest_byte, h27, low]

theorem restore_injective {a b : Digest} (front : trimDigest a = trimDigest b)
    (back : trailingBits a = trailingBits b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases h27 : i.val = 27
  · have hfront := congrArg (fun d => digestEquiv d ⟨27, by decide⟩) front
    simp only [trimDigest_byte, ite_true] at hfront
    have ht : trimByte27 (a[27]'(by decide)) = trimByte27 (b[27]'(by decide)) :=
      UInt8.toFin_inj.mp hfront
    have hrem : (a[27]'(by decide)).toNat % 16 = (b[27]'(by decide)).toNat % 16 :=
      congrArg (fun x => x.2.val) back
    have heq : a[27]'(by decide) = b[27]'(by decide) := trimByte27_inj ht hrem
    have hi : i = ⟨27, by decide⟩ := Fin.ext h27
    subst hi
    exact congrArg UInt8.toFin heq
  · by_cases low : kept i
    · have hfront := congrArg (fun d => digestEquiv d i) front
      simpa only [trimDigest_byte, ite_eq_right h27, ite_eq_left low] using hfront
    · have range : 24 ≤ i.val ∧ i.val < 27 := by
        unfold kept at low
        omega
      let j : Fin 3 := ⟨i.val - 24, by omega⟩
      have index : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
        apply Fin.ext
        change 24 + (i.val - 24) = i.val
        omega
      have hbytes := congrFun (congrArg Prod.fst back) j
      simpa only [trailingBits, index] using hbytes

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> 28) <<< 28

end Multiproof.TruncatedMerkle
