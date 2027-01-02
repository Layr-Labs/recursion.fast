import LvmDecideBase
import LvmXLayout
import LvmLog
import LvmFieldCorrect
import LvmKeccakRmfeLit
set_option autoImplicit false
namespace Lvm.VEq
open LeanVM.Parameters
theorem get!_digestBytes (a : RecursionFast.Digest) (i : ℕ) :
    (digestBytes a).get! i = a.toList.getD i 0 := by
  obtain ⟨⟨l⟩, hl⟩ := a
  simp [digestBytes, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD]
  rfl
private theorem or_mul_pow (s a k P : ℕ) (hP : P = 2 ^ k) (hs : s < P) : s ||| a * P = s + a * P := by
  subst hP
  rw [← Nat.shiftLeft_eq, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hs, Nat.add_comm]
theorem toNat_laneAt (b : ByteArray) (o : ℕ) :
    (laneAt b o).toNat = ∑ i : Fin 8, (b.get! (o + i)).toNat * 256 ^ (i : ℕ) := by
  simp only [laneAt, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Fin.sum_univ_eight]
  have h0 := (b.get! (o + 0)).toNat_lt; have h1 := (b.get! (o + 1)).toNat_lt
  have h2 := (b.get! (o + 2)).toNat_lt; have h3 := (b.get! (o + 3)).toNat_lt
  have h4 := (b.get! (o + 4)).toNat_lt; have h5 := (b.get! (o + 5)).toNat_lt
  have h6 := (b.get! (o + 6)).toNat_lt; have h7 := (b.get! (o + 7)).toNat_lt
  generalize (b.get! (o + 0)).toNat = x0 at *
  generalize (b.get! (o + 1)).toNat = x1 at *
  generalize (b.get! (o + 2)).toNat = x2 at *
  generalize (b.get! (o + 3)).toNat = x3 at *
  generalize (b.get! (o + 4)).toNat = x4 at *
  generalize (b.get! (o + 5)).toNat = x5 at *
  generalize (b.get! (o + 6)).toNat = x6 at *
  generalize (b.get! (o + 7)).toNat = x7 at *
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.shiftLeft_eq] at *
  norm_num at *
  rw [Nat.mod_eq_of_lt (by (clear * - h0; omega)), Nat.mod_eq_of_lt (by (clear * - h1; omega)), Nat.mod_eq_of_lt (by (clear * - h2; omega)),
    Nat.mod_eq_of_lt (by (clear * - h3; omega)), Nat.mod_eq_of_lt (by (clear * - h4; omega)), Nat.mod_eq_of_lt (by (clear * - h5; omega)),
    Nat.mod_eq_of_lt (by (clear * - h6; omega)), Nat.mod_eq_of_lt (by (clear * - h7; omega))]
  rw [or_mul_pow _ _ 8 256 rfl (by (clear * - h0; omega)), or_mul_pow _ _ 16 65536 rfl (by (clear * - h1 h0; omega)),
    or_mul_pow _ _ 24 16777216 rfl (by (clear * - h2 h1 h0; omega)), or_mul_pow _ _ 32 4294967296 rfl (by (clear * - h3 h2 h1 h0; omega)),
    or_mul_pow _ _ 40 1099511627776 rfl (by (clear * - h4 h3 h2 h1 h0; omega)), or_mul_pow _ _ 48 281474976710656 rfl (by (clear * - h5 h4 h3 h2 h1 h0; omega)),
    or_mul_pow _ _ 56 72057594037927936 rfl (by (clear * - h6 h5 h4 h3 h2 h1 h0; omega))]
theorem toNat_kOfBytes (l : List UInt8) :
    (Lvm.FS.kOfBytes l).toBitVec.toNat = ∑ i : Fin 8, (l.getD i 0).toNat * 256 ^ (i : ℕ) := by
  simp only [Lvm.FS.kOfBytes, BF64.toBitVec_ofBitVec, BitVec.toNat_ofFin, Fin.val_cast,
    finFunctionFinEquiv_apply]
  rfl
theorem getD_drop_bytes (l : List UInt8) (m i : ℕ) : (l.drop m).getD i 0 = l.getD (m + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem toBF64_kAt_of (sig : ByteArray) (o : ℕ) (l : List UInt8)
    (h : ∀ i < 8, l.getD i 0 = sig.get! (o + i)) : FK.toBF64 (kAt sig o) = Lvm.FS.kOfBytes l := by
  apply BF64.ext
  apply BitVec.eq_of_toNat_eq
  rw [toNat_kOfBytes]
  change (laneAt sig o).toNat = _
  rw [toNat_laneAt]
  exact Finset.sum_congr rfl fun i _ => by rw [h i i.isLt]
theorem toExt3_feAt_of (sig : ByteArray) (o : ℕ) (l : List UInt8)
    (h : ∀ i < 24, l.getD i 0 = sig.get! (o + i)) : FE.toExt3 (feAt sig o) = Lvm.FS.eOfBytes l := by
  have hk : ∀ j < 3, FK.toBF64 (kAt sig (o + 8 * j)) = Lvm.FS.kOfBytes (l.drop (8 * j)) :=
    fun j hj => toBF64_kAt_of _ _ _ fun i hi => by
      rw [getD_drop_bytes, h _ (by (clear * - hj hi; omega)), Nat.add_assoc]
  apply CompPoly.Extension.Ext.ext
  intro i
  refine Eq.trans ?_ (congrFun (Equiv.apply_symm_apply (CompPoly.Extension.Ext.equivFn BF64.ext3Params)
    (fun j : Fin BF64.ext3Params.d => Lvm.FS.kOfBytes (l.drop (8 * j.val)))) i).symm
  obtain ⟨j, hj⟩ := i
  change j < 3 at hj
  interval_cases j
  · exact hk 0 (by (clear * - hj; omega))
  · exact hk 1 (by (clear * - hj; omega))
  · exact hk 2 (by (clear * - hj; omega))
theorem eToNat_toExt3 (x : FE) : LeanVM.Protocol.Verifier.eToNat (FE.toExt3 x) = Lvm.eToNat x := rfl
theorem answerBits_eq (a : RecursionFast.Digest) :
    answerBits a = LeanVM.Protocol.Verifier.eToNat (Lvm.FS.chalOf a) := by
  have h := toExt3_feAt_of (digestBytes a) 0 a.toList fun i _ => by rw [Nat.zero_add, get!_digestBytes]
  rw [Lvm.FS.chalOf, ← h, eToNat_toExt3]
  rfl
end Lvm.VEq
