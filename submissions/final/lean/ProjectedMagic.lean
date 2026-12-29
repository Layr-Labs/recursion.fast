import ProjectedFront
namespace Lvm6.ProjectedFront
open RecursionFast ProjectedParser
open CompactB (byteNatD getLE64Nat extractBitsNat inflateWord)
def restoreMagic (π:Proof):Proof :=
  ⟨(π.data.setIfInBounds 8 0x0c).setIfInBounds 9 0x03⟩
theorem size_eq (π:Proof):(restoreMagic π).size=π.size:=by
  simp only [restoreMagic,ByteArray.size,Array.size_setIfInBounds]
theorem byte_eq (π:Proof) (i:ℕ) (ha:i≠8) (hb:i≠9) :
    byteNatD (restoreMagic π) i=byteNatD π i:=by
  unfold byteNatD
  by_cases h:i < π.size
  · have h':i < (restoreMagic π).size:=(size_eq π).symm ▸ h
    rw [dite_eq_left h',dite_eq_left h]
    change ((restoreMagic π).data[i]'h').toNat=(π.data[i]'h).toNat
    have hi:i < π.data.size:=h
    have hj:i < (π.data.setIfInBounds 8 0x0c).size:=by rw [Array.size_setIfInBounds]; exact hi
    exact congrArg UInt8.toNat ((Array.getElem_setIfInBounds_ne (a:=3) hj (Ne.symm hb)).trans
      (Array.getElem_setIfInBounds_ne hi (Ne.symm ha)))
  · rw [dite_eq_right (by rw [size_eq]; exact h),dite_eq_right h]
theorem word_eq (π:Proof) (a:ℕ) (ha:10≤a) :
    getLE64Nat (restoreMagic π) a=getLE64Nat π a:=by
  unfold getLE64Nat
  simp (disch:=omega) only [byte_eq]
theorem shifted_eq (π:Proof) (a w:ℕ) (ha:80≤a) :
    extractBitsNat (restoreMagic π) a w=extractBitsNat π a w:=by
  unfold extractBitsNat
  dsimp only
  rw [word_eq π _ (by omega:10≤8*(a / 64 + 1))]
  by_cases h:128≤a
  · rw [word_eq π _ (by omega:10≤8*(a/64))]
  rw [show a/64=1 by omega]
  have ha':16≤a%64:=by omega
  have hi:getLE64Nat (restoreMagic π) 8 / 2^16=getLE64Nat π 8 / 2^16:=by
    unfold getLE64Nat
    rw [byte_eq π (8+2) (by decide) (by decide),byte_eq π (8+3) (by decide) (by decide),
        byte_eq π (8+4) (by decide) (by decide),byte_eq π (8+5) (by decide) (by decide),
        byte_eq π (8+6) (by decide) (by decide),byte_eq π (8+7) (by decide) (by decide)]
    have h₁:=CompactB.byteNatD_lt π 8
    have h₂:=CompactB.byteNatD_lt π (8+1)
    have h₃:=CompactB.byteNatD_lt (restoreMagic π) 8
    have h₄:=CompactB.byteNatD_lt (restoreMagic π) (8+1)
    omega
  have hd:2^(a%64)=2^16 * 2^(a%64-16):=by
    rw [←Nat.pow_add,Nat.add_sub_of_le ha']
  rw [hd,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,show 8*1=8 by rfl,hi]
theorem expanded_eq (π:Proof):expanded (restoreMagic π)=expanded π:=by
  rw [expanded,expanded,logicalFront,logicalFront]
  apply congrArg
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  apply congrArg Lvm.FS.qb
  unfold inflateWord
  rcases frontSlot_bound hs with h|h|h
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [h]; simp [extractBitsNat,Nat.mod_one]
  · rw [shifted_eq π _ _ h.1]
def anchorPos (π:Proof):=extractBitsNat π 64 16
def location (π:Proof) (x:Input):Bool :=
  let a:=anchorPos π
  decide (8*a+256=x.opening.core.suffix.next∧a+48≤π.size) &&
    (List.range 4).all (fun i => decide
      (extractBitsNat π (8*(a+8*i)) 64=limb64 (x.opening.terminalDraws.getD 111 default) i))
theorem location_spec {π:Proof} {x:Input} (h:location π x=true) :
    8*anchorPos π+256=x.opening.core.suffix.next∧anchorPos π+48≤π.size ∧
    ∀ i < 4,extractBitsNat π (8*(anchorPos π+8*i)) 64=limb64 (x.opening.terminalDraws.getD 111 default) i:=by
  simp only [location,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem anchorPos_lt (π:Proof):anchorPos π < 2^16:=Nat.mod_lt _ (by decide)
end Lvm6.ProjectedFront
