import PrivateTape

-- Replay the live prefix only. The scanner's remaining allocation can
-- contain arbitrary words because no scheduled span reaches that region.
namespace Packed674.Columns14.PrivatePrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
attribute [local irreducible] fields narrowFields chosen semXIR

theorem virtual_prefix (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size) :
    let v := semXIR (crTape c p L) code s
    ∃ b : ByteArray, Dense.virtualOf p v = PrivateEntry.replayPrefix c p ++ b := by
  let v := semXIR (crTape c p L) code s
  let r := PrivateEntry.replayPrefix c p
  have he : (Dense.prefixWords v).take 1949 = packBytes r.data.toList :=
    prefix_words c p L s hp hs hz
  have pad : VTw.pad8 r.data.toList.length - r.data.toList.length = 0 := by
    rw [Array.length_toList,ByteArray.size_data,replay_size]; decide
  refine ⟨bArr (wordsBytes ((Dense.prefixWords v).drop 1949) ++ p.data.toList.drop Dense.logicalFrontB),?_⟩
  change Dense.virtualOf p v = r ++ _
  apply ByteArray.ext
  apply Array.toList_inj.mp
  conv_lhs => rw [Dense.virtualOf,← List.take_append_drop 1949 (Dense.prefixWords v),he,VTw.wordsBytes_append,VTw.wordsBytes_packBytes,VTw.eB,pad]
  simp only [List.replicate_zero,List.append_nil,bArr,List.toList_toArray,
    ByteArray.data_append,Array.toList_append,List.append_assoc]

private theorem plan_frame (q : SharedPlan) (hq : q.count = 1949) (I : Array Word) (s : St)
    (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hn : z < denseBase ∨ denseBase + 1949 ≤ z) :
    rd (semXIR I q.code s).M z = rd s.M z := by
  rw [SharedPlan.code,semXIR_seq]
  let t := semXIR I (recoverList q.fields.zipIdx) s
  have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
  have fit : sharedAddr < t.M.size := by unfold t; rw [size_sem]; unfold sharedAddr; omega
  have bound : q.word + 6 < 2^64 := by
    have h := q.bound
    unfold shortFrontBytes at h
    omega
  refine ((patchShared_sem q.word bound I t ht fit).2 z hr (by unfold sharedAddr; omega)).trans ?_
  apply recoverList_other I q.fields.zipIdx s hs (q.fits _ (by rw [hq]; exact hz)) z hr
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  rw [q.len,hq] at hi
  omega

theorem code_frame (I : Array Word) (s : St)
    (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hn : z < denseBase ∨ denseBase + 1949 ≤ z) :
    rd (semXIR I code s).M z = rd s.M z := by
  let u := semXIR I decodedCode s
  have hu : Inv u.M := inv_sem I decoded_resources.1 hs
  obtain ⟨_,_,frame⟩ := statement_copy I u hu (by unfold u; rw [size_sem]; exact hz)
  rw [code,semXIR_seq]
  refine (frame z hr (by omega)).trans ?_
  let v := semXIR I selectCode s
  have hv : Inv v.M := inv_sem I select_static.1 hs
  have zv : denseBase + 1949 ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  have fv := hframeK I selectCode s (recoverWord_lo 30143 1) z hr

  unfold u
  rw [decodedCode,semXIR_seq,repair_heap I _ _ (inv_sem I resources.1 hs)
    (by rw [size_sem]; omega) (by decide) _ hr,ite_eq_right (by omega)]
  rw [restore_eq,semXIR_seq,semXIR_ite]
  split
  · let w := semXIR I secondCode v
    have hw : Inv w.M := inv_sem I second_static.1 hv
    have zw : denseBase + 1949 ≤ w.M.size := by unfold w; rw [size_sem]; exact zv
    have fw := (hframeK I secondCode v (recoverWord_lo 30142 1) z hr).trans fv
    rw [semXIR_seq,semXIR_ite]
    split
    · exact (plan_frame plan14 rfl I w hw zw z hr hn).trans fw
    · exact (plan_frame triplePlan rfl I w hw zw z hr hn).trans fw
  · exact (plan_frame narrowPlan rfl I v hv zv z hr hn).trans fv

end Packed674.Columns14.PrivatePrefix

namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold PrivatePrefix
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

theorem live_span (p : Nat) : (span p).1 + (span p).2 ≤ 15592 := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp live _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

theorem target_prefix (c : Digest) (p b : Proof) :
    target (PrivateEntry.replayPrefix c p ++ b) = target (PrivateEntry.replayPrefix c p) := by
  funext i d
  have bound : (span i).1 + (span i).2 ≤ (PrivateEntry.replayPrefix c p).size := by
    rw [replay_size]; exact live_span i
  unfold target
  split
  · rfl
  · rw [Machine.Chain.piece,Machine.Chain.piece,ByteArray.extract_append_left_exact _ _ _ _ bound]

attribute [local irreducible] plan14 copies replayTab semXIR

private theorem after_prefix (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (cs : Fin 3 → Array (FE2 × FE2))
    (history : ∀ k, Captured L (PrivateEntry.replayPrefix c π) (startAt k) (cs k))
    (u : St) (hu : X.Inv u.M) (zu : XB.mem6B ≤ u.M.size)
    (fu : ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 1949 ≤ z) → rd u.M z = rd s.M z)
    (b : Proof) (eq : Dense.virtualOf π u = PrivateEntry.replayPrefix c π ++ b) :
    let v := semXIR (crTape c π L) (Machine.Chain.guardedScan replayTab) u
    let t := semXIR (crTape c π L) (cpsIR copies) v
    X.Inv t.M ∧ (∀ k, Challenges k (cs k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z := by
  let v := semXIR (crTape c π L) (Machine.Chain.guardedScan replayTab) u
  have hv : X.Inv v.M := inv_sem (crTape c π L) (Machine.Chain.guarded_safe _ replayTab_length).wf hu
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  have pl : rd u.M pLSlot = toWord (posL π.size) :=
    (fu _ (by decide) (.inl (by decide))).trans slot
  obtain ⟨ans,fv⟩ := guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  rw [Answers,eq,target_prefix] at ans
  obtain ⟨put,fr,inv,_⟩ := cpsIR_sem (crTape c π L) _ _ copies
    (semXIR (crTape c π L) (Machine.Chain.guardedScan replayTab) u) hv zv
    copies_static.2.1 copies_static.2.2
  exact ⟨inv,fun k => copied_level ans (history k) put,fun z hr hc hd ho =>
    (fr z hr (outside_copy ho)).trans ((fv z hr hc).trans (fu z hr (by omega)))⟩

theorem stage_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (cs : Fin 3 → Array (FE2 × FE2))
    (history : ∀ k, Captured L (PrivateEntry.replayPrefix c π) (startAt k) (cs k)) :
    let t := semXIR (crTape c π L) stage s
    X.Inv t.M ∧ (∀ k, Challenges k (cs k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I PrivatePrefix.code s
  have hu : X.Inv u.M := inv_sem I code_static.1 hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have fu := code_frame I s hs (le_trans (by decide) hz)
  obtain ⟨b,eq⟩ := virtual_prefix c π L s len hs (le_trans (by decide) hz)
  dsimp only
  rw [stage,semXIR_seq,semXIR_seq]
  exact after_prefix c π L s hp hq ht slot len clean cs history u hu zu fu b eq

end Packed674.Columns14.SharedChain
