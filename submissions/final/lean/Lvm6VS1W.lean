import Lvm6VWFast
set_option autoImplicit false
namespace Lvm6.VTw
open RecursionFast Lvm.T
def isSB (π:Proof):Bool:=(if h:0 < π.size then π[0] else 0) == sByte
theorem isSB_eq (π:Proof):isSB π=isS π:=by
  rcases π with ⟨d⟩
  simp only [isSB,isS,Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    simp only [ByteArray.size] at h
    simp only [Array.getElem?_eq_getElem h,Option.getD_some]
    rfl
  · rename_i h
    simp only [ByteArray.size,Nat.not_lt,Nat.le_zero,Array.size_eq_zero_iff] at h
    simp [h]
def VwithS (VS:SProg) (vk c:Digest) (π:Proof):OProg Bool :=
  if isSB π then VS vk c π else VwithT VS vk c π
theorem VwithS_eq (VS:SProg):VwithS VS=VwithT VS:=by
  funext vk c π
  unfold VwithS
  rw [isSB_eq]
  by_cases hS:isS π=true
  · simp only [hS,ite_true]
    rw [VwithT]
    simp only [hS,ite_true]
  · simp only [hS,Bool.false_eq_true,ite_false]
end Lvm6.VTw
