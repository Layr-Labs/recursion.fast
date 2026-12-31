import RestoreView

namespace Packed674.Shared.PrivateGrid
open BinaryField Lvm.Wots Lvm.Bits
open LeanVM.Parameters RecursionFast Lvm Lvm.E2V Lvm.QSig Lvm6 Lvm6.PhB Lvm6.Inner4Ary.Ty2
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Compact.Matrix
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
noncomputable section

theorem pair_words (z : Nat → K) (a : Nat) :
    e2WordsFK (pairAt z a) = [FK.ofBF64 (z a), FK.ofBF64 (z (a+1))] := by
  have re : yUnit.toE2.re = 0 := rfl
  have im : yUnit.toE2.im = 1 := rfl
  simp [e2WordsFK,pairAt,embed,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,re,im]

def limbs (z : Nat → K) (n : Nat) :=
  (List.range n).map (fun i => FK.ofBF64 (z (accStart+i)))

theorem flat_words (z : Nat → K) (n : Nat) (hn : n ≤ 44) :
    ((List.range n).flatMap fun i => e2WordsFK ((acc z).1.getD i 0)) = limbs z (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih (by omega)]
    have get : (acc z).1.getD n 0 = pairAt z (accStart+2*n) := by
      simp [acc,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show n < (List.range 44).length by rw [List.length_range]; omega)]
    rw [List.flatMap_singleton,get,pair_words,Nat.mul_succ]
    unfold limbs
    rw [@List.range_succ (2*n+1),@List.range_succ (2*n)]
    simp [Nat.add_assoc]

theorem acc_words (z : Nat → K) : accWordsOf44 (acc z) = limbs z 90 := by
  rw [accWordsOf44,flat_words z 44 le_rfl]
  change limbs z 88 ++ e2WordsFK (pairAt z (accStart+88)) = _
  rw [pair_words]
  unfold limbs
  rw [@List.range_succ 89,@List.range_succ 88]
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

def digest (z : Nat → K) (a : Nat) : Digest :=
  digOfW fun i => (FK.ofBF64 (z (a+i))).val

theorem word_sum (w : UInt64) :
    (∑ j : Fin 8, (byteW w j.val).toNat * 256 ^ j.val) = w.toNat := by
  have e (j : Fin 8) := byteW_toNat w j.isLt
  simp only [e]
  rw [Fin.sum_univ_eight]
  norm_num
  have := w.toNat_lt
  omega

theorem digest_word (z : Nat → K) (a i : Nat) (hi : i < 4) :
    (digWordK (digest z a) i).toBF64 = z (a+i) := by
  apply BF64.toBitVec_injective
  apply BitVec.eq_of_toNat_eq
  change (Lvm.FS.kOfBytes ((digest z a).toList.drop (8*i))).toBitVec.toNat = (FK.ofBF64 (z (a+i))).val.toNat
  rw [Lvm.VEq.toNat_kOfBytes,← word_sum (FK.ofBF64 (z (a+i))).val]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : 8*i+j.val < 32 := by omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_drop,Vector.getElem?_toList,
    Vector.getElem?_eq_getElem h,Option.getD_some,digest,digOfW_get _ h,
    show (8*i+j.val)/8 = i by omega, show (8*i+j.val)%8 = j.val by omega]

theorem acc_length (p : List E2 × E2) : (accWordsOf44 p).length = 90 := by
  simp [accWordsOf44,List.length_flatMap,e2WordsFK]

def restoreHeader (x : Hdr) (z : Nat → K) : Hdr :=
  { x with h := digest z 247837, c' := digest z 247841, accIn := acc z }

attribute [local irreducible] digest acc accWordsOf44 digWordK
theorem header_eq (x : Hdr) (z : Nat → K) :
    recover z (publicWords x) = publicWords (restoreHeader x z) := by
  funext i
  by_cases lo : i < 3
  · rw [recover,ite_eq_right (by omega),ite_eq_right (by omega)]
    simp only [publicWords,restoreHeader]
    interval_cases i <;> norm_num
  by_cases h : i < 7
  · simp only [recover,publicWords,restoreHeader,ite_eq_left (show 3 ≤ i ∧ i < 11 by omega),
      ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega),
      ite_eq_right (show i ≠ 2 by omega),ite_eq_left h,digest_word z 247837 (i-3) (by omega)]
  by_cases c : i < 11
  · simp only [recover,publicWords,restoreHeader,ite_eq_left (show 3 ≤ i ∧ i < 11 by omega),
      ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega),
      ite_eq_right (show i ≠ 2 by omega),ite_eq_right h,ite_eq_left c,
      digest_word z 247841 (i-7) (by omega)]
    congr 1
    omega
  simp only [recover,publicWords,restoreHeader,ite_eq_right (show ¬ (3 ≤ i ∧ i < 11) by omega),
    ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega),
    ite_eq_right (show i ≠ 2 by omega),ite_eq_right h,ite_eq_right c]
  by_cases vk : i < 15
  · rw [ite_eq_right (by omega),ite_eq_left vk,ite_eq_left vk]
  rw [ite_eq_right vk,ite_eq_right vk]
  by_cases a : i < 105
  · rw [ite_eq_left (by omega),acc_words]
    have b : i-15 < (List.range 90).length := by rw [List.length_range]; omega
    simp [limbs,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]
  · have beyond (p : List E2 × E2) : (accWordsOf44 p).getD (i-15) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [acc_length]; omega)]
      rfl
    rw [ite_eq_right (by omega),beyond,beyond]

def original (x : Hdr) (s : Stack) :=
  restoreHeader x (Placement.view s (publicWords x))

theorem restored (x : Hdr) (s : Stack) :
    Placement.view s (publicWords x) ∘ redirect = Placement.view s (publicWords (original x s)) := by
  rw [redirected,header_eq]
  rfl

theorem private_length (x : Hdr) (s : Stack) : (original x s).accIn.1.length = 44 := by
  change (acc _).1.length = 44
  simp [acc]

end
end Packed674.Shared.PrivateGrid
