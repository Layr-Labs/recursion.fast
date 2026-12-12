import G3R24Read
import Lvm6NodeChild

set_option autoImplicit false
set_option maxRecDepth 7000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.T Lvm6.Q Lvm.Replay

theorem P6T24_get0 : P6T24.getD 0 default = ⟨.q0, 7⟩ := rfl

theorem P6T24_get1 : P6T24.getD 1 default = ⟨.fs 0 0, seedLen P17T24⟩ := rfl

theorem P6T24_two : 2 ≤ P6T24.length := by
  change 2 ≤ (planT24 P17T24).length
  rw [planT24, List.length_cons, List.length_cons]
  omega

theorem hdrLen24 : hdrLen P17T24 = 824 := rfl

theorem seedSize24 {c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr) : (qOf tr 1).size = 856 := by
  have h := (hL.2 1 (by rw [hL.1]; exact P6T24_two)).1
  rw [h]
  exact rfl

theorem hdrOf6_length24 {c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr) : (Lvm6.Q.hdrOf6 tr).length = 824 := by
  rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, seedSize24 hL]

theorem bodyTo_P6T24_two (tr : Trace) : bodyTo tr P6T24 2 = Lvm6.Q.hdrOf6 tr := by
  rw [bodyTo_succ, bodyTo_succ, P6T24_get0, P6T24_get1]
  simp [bodyTo, contrib6, Lvm6.Q.hdrOf6]

theorem bodyTo_P6T24_from (tr : Trace) : ∀ j, ∃ rest, bodyTo tr P6T24 (j + 2) = Lvm6.Q.hdrOf6 tr ++ rest
  | 0 => ⟨[], by rw [bodyTo_P6T24_two, List.append_nil]⟩
  | j + 1 => by
    obtain ⟨r, hr⟩ := bodyTo_P6T24_from tr j
    exact ⟨r ++ _, by rw [show j + 1 + 2 = (j + 2) + 1 by omega, bodyTo_succ, hr, List.append_assoc]⟩

/-- **The reassembled proof is `HDR ‖ BODY`**: its bytes start with the seed's `HDR`. -/
theorem bl_reassemble24 (tr : Trace) : ∃ rest, bl (reassemble6 P6T24 tr) = Lvm6.Q.hdrOf6 tr ++ rest := by
  rw [reassemble6, bl_mk]
  have h := bodyTo_P6T24_from tr (P6T24.length - 2)
  rwa [show P6T24.length - 2 + 2 = P6T24.length by have := P6T24_two; omega] at h

theorem extract_hdr24 {c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr) :
    bl ((reassemble6 P6T24 tr).extract 0 (hdrLen P17T24)) = Lvm6.Q.hdrOf6 tr := by
  obtain ⟨rest, h⟩ := bl_reassemble24 tr
  rw [show hdrLen P17T24 = 0 + (Lvm6.Q.hdrOf6 tr).length by rw [hdrOf6_length24 hL, hdrLen24]]
  exact Lvm6.Q.bl_extract_body (by rw [List.drop_zero, h]) rfl

/-- **CA3 open item 1.** -/
theorem hdrOk_of_childHdr24 {vk c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr)
    (hH : ChildHdr6 vk c tr) :
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17T24.logN) vk c ((reassemble6 P6T24 tr).extract 0 (hdrLen P17T24)) =
      true := by
  have hbl := extract_hdr24 hL
  simp only [ChildHdr6] at hH
  obtain ⟨hm, hb, hn, hz, hv, hc⟩ := hH
  generalize (reassemble6 P6T24 tr).extract 0 (hdrLen P17T24) = x at hbl ⊢
  have hlog : (2 : ℕ) ^ P17T24.logN = 2 ^ 17 := rfl
  have e1 : ((List.range 8).all fun i => x.get! i == V.magic6.getD i 0) = true := by
    refine List.all_eq_true.mpr fun i hi => ?_
    have hi8 := List.mem_range.mp hi
    rw [get!_bl, hbl, beq_iff_eq, magic_getD hm hi8]
    rfl
  have e2 : decide (Lvm.digestAt x 88 = vk) = true := by
    rw [digestAt_dig32, hbl]; exact decide_eq_true hv
  have e3 : (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) = true := by
    rw [u64At_le8, hbl]; rcases hb with h | h <;> simp [h]
  have e4 : (Lvm.u64At x 16 == 2 ^ P17T24.logN) = true := by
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

/-- **CA3 open item 2.** -/
theorem isS_of_childHdr24 {vk c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr)
    (hH : ChildHdr6 vk c tr) : isS (reassemble6 P6T24 tr) = true := by
  obtain ⟨rest, h⟩ := bl_reassemble24 tr
  have h0 : (bl (reassemble6 P6T24 tr)).getD 0 0 = 0x53 := by
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdrOf6_length24 hL]; omega),
      ← List.getD_eq_getElem?_getD, magic_getD hH.1 (by omega)]
    rfl
  unfold isS
  rw [data_getD, h0]
  rfl


#print axioms hdrOk_of_childHdr24
#print axioms isS_of_childHdr24

end Lvm6.Node.T24
