import PackedBundle0356
import PackedInner
import PackedBundle0335
import CombinedEnd

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay Lvm6 Lvm6.V Lvm6.Subfield32.Fast
open Lvm6.Subfield32.Snd LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private theorem mode_append (a b : ByteArray) (ha : 16 ≤ a.size) :
    Lvm.u64At (a ++ b) 8 = Lvm.u64At a 8 := by
  have get (i : Nat) (hi : i < 16) : (a ++ b).get! i = a.get! i := by
    have h : i < a.size := by omega
    rw [get!_bl, get!_bl, bl_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    simpa [bl] using h
  unfold Lvm.u64At
  simp only [get _ (by decide : 8+0 < 16), get _ (by decide : 8+1 < 16),
    get _ (by decide : 8+2 < 16), get _ (by decide : 8+3 < 16),
    get _ (by decide : 8+4 < 16), get _ (by decide : 8+5 < 16),
    get _ (by decide : 8+6 < 16), get _ (by decide : 8+7 < 16)]

theorem expanded_header {π front : Proof} {vk c : Digest}
    (hx : Front.expand π = some front)
    (ok : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c
      (front.extract 0 840) = true) :
    ok₂ vk c (hdrBytesB front) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · apply beq_iff_eq.mpr
    rw [hdrBytesB_eq]
    change Lvm.u64At ⟨(front.data.toList.take 840).toArray⟩ 8 = 1
    rw [u64At_take]
    obtain ⟨_,b,rfl⟩ := Front.expand_prefix hx
    rw [Front.frontHeader,ByteArray.append_assoc,mode_append _ _ (by decide)]
    decide
  · rw [leafStmtF_eq,nodeStmtF_eq] at ok
    simp only [hdrBytesB, bl, Array.toArray_toList]
    exact ok

end Packed674.Machine
