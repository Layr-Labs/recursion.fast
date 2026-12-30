-- New for every H(0) (Δ6 step 4b): S7 at H(0), CA3's two open items on a trace linked to the H(0) plan
-- (`hdrOk_of_childHdr6`, `isS_of_childHdr6` of `Lvm6NodeChild` at `planOfH P17H`, route D).
import Lvm6NodeChild
import Lvm6NodeFinDH

/-!
# S7 at H(0) (Δ6 step 4b)

* **`hdrOk_of_childHdr6H : Stmt.hdrOk_of_childHdr6H`**, **`isS_of_childHdr6H : Stmt.isS_of_childHdr6H`**: the
  reassembled proof of a trace linked to the H(0) plan starts with the seed's `HDR` (`bl_reassembleH`: entry 0
  carries nothing, entry 1 its `HDR`, 824 bytes), so `V_S`'s header check at `P17H` reads `ChildHdr6`'s bytes.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q Lvm.Replay

/-- `P17H`'s header length is the leader's 824 bytes. -/
theorem hdrLen_P17H : hdrLen P17H = 824 := hdrLen_P17

/-- The first `hdrLen P17H` bytes of the H(0) reassembled proof are the child's `HDR` (`extract_hdr` at H(0)). -/
theorem extract_hdrH {c : Digest} {tr : Trace} (hL : LinkOk6 P6H c tr) :
    bl ((reassemble6 P6H tr).extract 0 (hdrLen P17H)) = Lvm6.Q.hdrOf6 tr := by
  obtain ⟨rest, h⟩ := bl_reassembleH tr
  rw [show hdrLen P17H = 0 + (Lvm6.Q.hdrOf6 tr).length by rw [hdrOf6_lengthH hL, hdrLen_P17H]]
  exact Lvm6.Q.bl_extract_body (by rw [List.drop_zero, h]) rfl

/-- **S7, CA3 open item 1 at H(0).** -/
theorem hdrOk_of_childHdr6H : Stmt.hdrOk_of_childHdr6H := by
  intro vk c tr hL hH
  have hbl := extract_hdrH hL
  simp only [ChildHdr6] at hH
  obtain ⟨hm, hb, hn, hz, hv, hc⟩ := hH
  generalize (reassemble6 P6H tr).extract 0 (hdrLen P17H) = x at hbl ⊢
  have hlog : (2 : ℕ) ^ P17H.logN = 2 ^ 17 := rfl
  have e1 : ((List.range 8).all fun i => x.get! i == V.magic6.getD i 0) = true := by
    refine List.all_eq_true.mpr fun i hi => ?_
    have hi8 := List.mem_range.mp hi
    rw [get!_bl, hbl, beq_iff_eq, magic_getD hm hi8]
    rfl
  have e2 : decide (Lvm.digestAt x 88 = vk) = true := by
    rw [digestAt_dig32, hbl]; exact decide_eq_true hv
  have e3 : (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) = true := by
    rw [u64At_le8, hbl]; rcases hb with h | h <;> simp [h]
  have e4 : (Lvm.u64At x 16 == 2 ^ P17H.logN) = true := by
    rw [u64At_le8, hbl, hn, hlog]; exact beq_self_eq_true _
  have e5 : (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) = true := by
    rw [u64At_le8, digestAt_dig32, hbl]
    by_cases h0 : le8 (Lvm6.Q.hdrOf6 tr) 8 = 0
    · simp [h0, hz h0]
    · simp [h0]
  have e6 : decide (c = V.stmtWith leafStmtF nodeStmtF x) = true := by
    rw [V.stmtWith, u64At_le8, u64At_le8, digestAt_dig32, digestAt_dig32, hbl, leafStmtF_eq, nodeStmtF_eq]
    exact decide_eq_true hc
  simp only [V.hdrOkWith, e1, e2, e3, e4, e5, e6, Bool.and_self]

/-- **S7, CA3 open item 2 at H(0).** -/
theorem isS_of_childHdr6H : Stmt.isS_of_childHdr6H := by
  intro vk c tr hL hH
  obtain ⟨rest, h⟩ := bl_reassembleH tr
  have h0 : (bl (reassemble6 P6H tr)).getD 0 0 = 0x53 := by
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdrOf6_lengthH hL]; omega),
      ← List.getD_eq_getElem?_getD, magic_getD hH.1 (by omega)]
    rfl
  unfold isS
  rw [data_getD, h0]
  rfl

end Lvm6.Node
