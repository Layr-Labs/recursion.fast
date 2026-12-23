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

theorem node_of_header {vk c : Digest} {x : List UInt8} {q : Stack}
    (flag : V.flagB = true) (hdr : ok₂ vk c x = true)
    (eligible : GoodPB (iBdep (hdrView P17B x)) q) :
    Rel (accV succinct vk) c (NodeB.witOfB (hdrView P17B x) q) := by
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,hk⟩,_⟩,_⟩,_⟩,h0⟩,h1⟩ := flag
  obtain ⟨_,hc,hvk,hx⟩ := hdrB_of_ok hdr
  exact NodeB.nodeB hg hk (regBoundsChkB_sound h0) (regBoundsChkB_sound h1)
    (accV_succinct_of_VInner4Acc vk) (hdrView P17B x) q hc hvk hx eligible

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

theorem Packet.Valid.node {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {q : Stack}
    (h : a.Valid L π) (flag : V.flagB = true) (accepted : Front.Accepted L vk c π)
    (eligible : GoodPB (iBdep (hdrView P17B (hdrBytesB a.front))) q) :
    Rel (accV succinct vk) c (NodeB.witOfB (hdrView P17B (hdrBytesB a.front)) q) := by
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans h.expanded)
  subst f
  exact node_of_header flag (expanded_header h.expanded ok) eligible

end Packed674.Machine
