import RecursionFast.Library.Security

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- The bytes that `trimDigest` does not zero: bytes 0..23 and 27..31. Byte 27 is kept only in
its high four bits (`clearLow4`). -/
def kept (i : Fin 32) : Prop := i.val < 24 ∨ 27 ≤ i.val

instance (i : Fin 32) : Decidable (kept i) := by
  unfold kept
  infer_instance

/-- `b` with its low four bits cleared (its high nibble, as a byte). -/
def clearLow4 (b : UInt8) : UInt8 := UInt8.ofNat (b.toNat / 16 * 16)

theorem clearLow4_toNat (b : UInt8) : (clearLow4 b).toNat = b.toNat / 16 * 16 := by
  have h := Nat.div_mul_le_self b.toNat 16
  have hb := b.toNat_lt
  simp [clearLow4, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat / 16 * 16 < 256)]

theorem clearLow4_idempotent (b : UInt8) : clearLow4 (clearLow4 b) = clearLow4 b := by
  apply UInt8.toNat_inj.mp
  rw [clearLow4_toNat, clearLow4_toNat, Nat.mul_div_cancel _ (by decide : 0 < 16)]

/-- The 228-bit label of a digest: clear the least significant 28 bits of the last packed word
(bytes 24..31 read little-endian, so bytes 24..26 and the low four bits of byte 27), leaving its
label adjacent to the full answer under the extractor's lexicographic ordering. -/
def trimDigest (d : Digest) : Digest :=
  ((((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set
    27 (clearLow4 d[27]) (by decide))

theorem trimDigest_at (d : Digest) (i : Fin 32) :
    (trimDigest d)[i] = if kept i then (if i.val = 27 then clearLow4 d[i] else d[i]) else 0 := by
  obtain ⟨j, hj⟩ := i
  simp only [trimDigest, kept, Fin.getElem_fin, Vector.getElem_set]
  split_ifs <;> subst_vars <;> first | rfl | omega

/-- The 28 bits that `trimDigest` clears: bytes 24..26 and the low four bits of byte 27. With the
label they determine the digest (`restore_injective`). -/
def trailingBits (d : Digest) : (Fin 3 → Fin 256) × Fin 16 :=
  (fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩,
    ⟨d[27].toNat % 16, Nat.mod_lt _ (by decide)⟩)

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  ext n hn : 1
  simp only [trimDigest, Vector.getElem_set]
  split_ifs <;> simp [clearLow4_idempotent]

theorem restore_injective {a b : Digest} (front : trimDigest a = trimDigest b)
    (back : trailingBits a = trailingBits b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases low : kept i
  · have same := congrArg (fun d : Digest => d[i]) front
    simp only [trimDigest_at, ite_eq_left low] at same
    by_cases j : i.val = 27
    · have index : i = ⟨27, by decide⟩ := Fin.ext j
      subst i
      change clearLow4 a[27] = clearLow4 b[27] at same
      have high := congrArg UInt8.toNat same
      rw [clearLow4_toNat, clearLow4_toNat] at high
      have residue := congrArg (fun x => x.2.val) back
      change a[27].toNat % 16 = b[27].toNat % 16 at residue
      exact congrArg UInt8.toFin (UInt8.toNat_inj.mp (by omega) : a[27] = b[27])
    · simp only [ite_eq_right j] at same
      exact congrArg UInt8.toFin same
  · simp only [kept, not_or, not_lt] at low
    let j : Fin 3 := ⟨i.val - 24, by have := i.isLt; omega⟩
    have index : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [trailingBits, index] using congrFun (congrArg Prod.fst back) j

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> 28) <<< 28

end Multiproof.TruncatedMerkle
