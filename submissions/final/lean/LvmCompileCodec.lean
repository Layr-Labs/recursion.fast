import LvmCompile
import Mathlib.Algebra.BigOperators.Fin
namespace Lvm.FS
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
def kOfBytes (b:Bytes):K :=
  BF64.ofBitVec (BitVec.ofFin (Fin.cast (by norm_num [UInt8.size])
    (finFunctionFinEquiv (fun i:Fin 8 => (b.getD i 0).toFin))))
def eOfBytes (b:Bytes):E :=
  (CompPoly.Extension.Ext.equivFn BF64.ext3Params).symm fun j => kOfBytes (b.drop (8 * j.val))
def chalOf (a:Digest):E:=eOfBytes a.toList
theorem getD_of_kOfBytes_eq {b b':Bytes} (h:kOfBytes b=kOfBytes b') (i:Fin 8) :
    b.getD i 0=b'.getD i 0:=by
  unfold kOfBytes at h
  have h1:=congrArg BF64.toBitVec h
  simp only [BF64.toBitVec_ofBitVec] at h1
  simp only [BitVec.ofFin.injEq,Fin.cast_inj,EmbeddingLike.apply_eq_iff_eq] at h1
  exact UInt8.toFin_inj.mp (congrFun h1 i)
theorem getD_drop_toList (a:Digest) (m i:ℕ) (h:m + i < 32) :
    (a.toList.drop m).getD i 0=a[m + i]:=by
  simp [List.getD_eq_getElem?_getD,h]
theorem chalOf_injective:Function.Injective fun a:Digest =>
    (chalOf a,fun i:Fin 8 => (a[24 + (i:ℕ)]'(by omega)).toFin):=by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1,h2⟩:=hab
  have h3:=(CompPoly.Extension.Ext.equivFn BF64.ext3Params).symm.injective h1
  apply Vector.ext
  intro k hk
  by_cases hk24:k < 24
  · have hj:=congrFun h3 ⟨k / 8,by simp; omega⟩
    have:=getD_of_kOfBytes_eq hj ⟨k % 8,by omega⟩
    simp only at this
    rw [getD_drop_toList _ _ _ (by omega),getD_drop_toList _ _ _ (by omega)] at this
    simpa [Nat.div_add_mod] using this
  · have:=congrFun h2 ⟨k - 24,by omega⟩
    simp only at this
    have:=UInt8.toFin_inj.mp this
    simpa [show 24 + (k - 24)=k by omega] using this
theorem chalOf_sum (f:E→ℝ≥0) : ∑ a:Digest,f (chalOf a)=2 ^ 64 * ∑ c:E,f c:=by
  have hbij:Function.Bijective fun a:Digest =>
      (chalOf a,fun i:Fin 8 => (a[24 + (i:ℕ)]'(by omega)).toFin):=by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨chalOf_injective,?_⟩
    simp [Fintype.card_prod,BF64.card_ext3,UInt8.size]
  rw [Fintype.sum_bijective _ hbij (fun a => f (chalOf a)) (fun p => f p.1) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Finset.mul_sum]
  norm_num
end Lvm.FS
