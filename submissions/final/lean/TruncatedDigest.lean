import RecursionFast.Library.Security

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- Clear the least significant 28 bits of the last packed word, leaving its label
adjacent to the full answer under the extractor's lexicographic ordering. -/
def kept (i : Fin 32) : Prop := i.val < 24 ∨ 27 ≤ i.val

instance (i : Fin 32) : Decidable (kept i) := by
  unfold kept
  infer_instance

def clearLow4 (b : UInt8) : UInt8 := UInt8.ofNat (b.toNat / 16 * 16)

theorem clearLow4_toNat (b : UInt8) : (clearLow4 b).toNat = b.toNat / 16 * 16 := by
  have h := Nat.div_mul_le_self b.toNat 16
  have hb := b.toNat_lt
  simp [clearLow4, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat / 16 * 16 < 256)]

theorem clearLow4_idempotent (b : UInt8) : clearLow4 (clearLow4 b) = clearLow4 b := by
  apply UInt8.toNat_inj.mp
  rw [clearLow4_toNat, clearLow4_toNat, Nat.mul_div_cancel _ (by decide : 0 < 16)]

def trimDigest (d : Digest) : Digest :=
  ((((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set
    27 (clearLow4 d[27]) (by decide))

theorem trimDigest_at (d : Digest) (i : Fin 32) :
    (trimDigest d)[i] = if kept i then (if i.val = 27 then clearLow4 d[i] else d[i]) else 0 := by
  obtain ⟨j, hj⟩ := i
  rcases (show j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j < 24 ∨ 27 < j by omega) with
    h | h | h | h | h | h
  · subst j; simp [trimDigest, kept]
  · subst j; simp [trimDigest, kept]
  · subst j; simp [trimDigest, kept]
  · subst j; simp [trimDigest, kept]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have y27 : j ≠ 27 := by omega
    simp [trimDigest, kept, h, x24, x25, x26, x27, y27]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have y27 : j ≠ 27 := by omega
    have keep : 27 ≤ j := by omega
    simp [trimDigest, kept, keep, x24, x25, x26, x27, y27]

def trailingBits (d : Digest) : (Fin 3 → Fin 256) × Fin 16 :=
  (fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩,
    ⟨d[27].toNat % 16, Nat.mod_lt _ (by decide)⟩)

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  apply Vector.ext
  intro n hn
  let i : Fin 32 := ⟨n, hn⟩
  change (trimDigest (trimDigest d))[i] = (trimDigest d)[i]
  rw [trimDigest_at (trimDigest d) i]
  by_cases h : kept i
  · rw [ite_eq_left h]
    by_cases j : i.val = 27
    · rw [ite_eq_left j, trimDigest_at d i, ite_eq_left h, ite_eq_left j, clearLow4_idempotent]
    · simp only [ite_eq_right j]
  · rw [trimDigest_at d i, ite_eq_right h, ite_eq_right h]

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
      have eq : a[27] = b[27] := UInt8.toNat_inj.mp (by omega)
      change a[27].toFin = b[27].toFin
      rw [eq]
    · change a[i].toFin = b[i].toFin
      simp only [ite_eq_right j] at same
      rw [same]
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
