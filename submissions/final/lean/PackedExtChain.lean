import RiceMachine
import PackedBundle0349

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open RowFold (Challenges)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

-- Reconstruct the packed transcript once. Each of the three decoder
-- stages can subsequently read its own four challenge pairs.
attribute [local irreducible] Nonce.ops Chain.recover
def unpackStage : XIR := .seq Chain.recover Nonce.program
def chainStage : XIR := .seq unpackStage
  (.seq (Chain.guardedScan Chain.replayTab) (cpsIR Chain.copies))

private theorem chain_static_of_parts (a : XIR) (tab : List Word) (cs : List (Bool × Nat × Nat))
    (ok : WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 86580 ∧ ∀ t, cost a t ≤ 113080)
    (ht : tab.length = 1120) (hs : cs.length = 48) : SafeStage (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) ∧ hasOut (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) = false ∧
    sizeIR (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) ≤ 102080 ∧ ∀ t, cost (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) t ≤ 127080 + 240*t := by
  obtain ⟨wr,nr,or',sr,cr⟩ := ok
  obtain ⟨_,og,sg,cg⟩ := Chain.guarded_static _ ht
  have ha : SafeStage a :=
    ⟨wr,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nr s⟩
  have b : SafeStage (cpsIR cs) :=
    ⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩
  refine ⟨ha.seq ((Chain.guarded_safe _ ht).seq b),?_,?_,?_⟩
  · simp only [hasOut,or',og,hasOut_cpsIR,Bool.or_self]
  · have u := sizeIR_cpsIR cs
    rw [hs] at u
    simp only [sizeIR]; omega
  · intro t
    have u := cost_cpsIR t cs
    rw [hs] at u
    have := cr t
    have := cg t
    simp only [cost]; omega

theorem chainStage_static : SafeStage chainStage ∧ hasOut chainStage = false ∧
    sizeIR chainStage ≤ 102080 ∧ ∀ t, cost chainStage t ≤ 127080 + 240*t :=
  chain_static_of_parts unpackStage Chain.replayTab Chain.copies (by
    obtain ⟨wf,nl,no,sz,c⟩ := Chain.recover_static
    refine ⟨⟨wf,Nonce.wf⟩,⟨nl,by simp [Nonce.program,NoLoopT]⟩,?_,?_,?_⟩
    · simp [unpackStage,hasOut,no,Nonce.program]
    · rw [unpackStage,sizeIR,Nonce.size]
      exact Nat.add_le_add_right (Nat.add_le_add_right sz 14079) 1
    · intro t
      rw [unpackStage,cost,Nonce.work]
      have := c t
      exact Nat.add_le_add_right (Nat.add_le_add_right (c t) 14079) 1) Chain.replayTab_length Chain.copies_static.1


namespace Chain
/-- All replay spans end by the shared prefix. The physical suffix may be
    shorter than the suffix restored by interpolation. -/
theorem transport_answers {π ρ front buf : Proof} (hb : buf.size = 16536)
    {L : Log} {M : Array Word} (h : Answers L (buf ++ π.extract 16536 π.size) M)
    (same : buf = virtualPrefix ρ front) :
    Answers L (virtual ρ front) M := by
  have eq : target (buf ++ π.extract 16536 π.size) = target (virtual ρ front) := by
    funext p st
    have fit : (span p).1 + (span p).2 ≤ buf.size := by
      rw [hb]
      exact (span_valid p).2.2
    unfold target
    split
    · rfl
    · rw [piece,piece,virtual,←same,
        ByteArray.extract_append_left_exact _ _ _ _ fit,ByteArray.extract_append_left_exact _ _ _ _ fit]
  unfold Answers at h ⊢
  rwa [← eq]

attribute [local irreducible] slots
theorem recover_words (c : Digest) (p front : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2067 ≤ s.M.size)
    (h : Front.expand p = some front) :
    Dense.prefixWords (semXIR (extractorInput c p L).toArray recover s) =
      packBytes (virtualPrefix (sparseRestore p) front).data.toList := by
  have hp' : 15904 ≤ p.size := by unfold shortFrontBytes at hp; omega
  have sz := Front.expand_size h
  have len := virtualPrefix_size (sparse_min p hp') sz
  apply List.ext_getElem
  · rw [Dense.prefixWords_length,packBytes_length,Array.length_toList,ByteArray.size_data,len]
  intro j hj hk
  rw [Dense.prefixWords_length] at hj
  change j < 2067 at hj
  rw [← List.getD_eq_getElem _ 0 hk,alignedWord _ (by omega),← full_prefix p front hp' h sz,
    extract_unpacked _ _ (by rw [slots_length]; exact hj)]
  simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
  exact recover_word c p L s hp hs hz hj

theorem decoded (c : Digest) (p front : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2067 ≤ s.M.size)
    (h : Front.expand p = some front) :
    let v := semXIR (crTape c p L) unpackStage s
    let buf := Nonce.restored (virtualPrefix (sparseRestore p) front)
    Dense.virtualOf p v = buf ++ p.extract 16536 p.size ∧ buf.size = 16536 ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 2067 ≤ z) → rd v.M z = rd s.M z := by
  let I := crTape c p L
  let t := semXIR I recover s
  have size : denseBase + 2067 ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
  obtain ⟨values,frame⟩ := Nonce.run I t size
  have old : Dense.prefixWords t = _ := recover_words c p front L s hp hs hz h
  have keep := (recover_sem c p front L s hp hs hz h (Front.expand_size h)).2
  rw [old] at values
  rw [unpackStage,semXIR_seq]
  dsimp only
  refine ⟨?_,?_,fun z hr he => (frame z he).trans (keep z hr he)⟩
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    change (Dense.virtualOf p (semXIR I Nonce.program t)).data.toList = _
    simp only [Dense.virtualOf,bArr,Nonce.restored,packFast_eq,←values,List.toList_toArray,
      ByteArray.data_append,Array.toList_append,ByteArray.data_extract,Array.toList_extract,
      List.extract_eq_take_drop,Dense.logicalFrontB]
    rw [List.take_of_length_le (by simp)]
  · rw [Nonce.restored,packFast_eq,←values]
    simp only [ByteArray.size,List.size_toArray,wordsBytes_length,Dense.prefixWords_length]
    decide
end Chain

theorem chainStage_sem (c : Digest) (π front : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) {orig : Proof} (expanded : Front.expand π = some orig)
    {ρ : Proof} (same : Nonce.restored (Chain.virtualPrefix (Chain.sparseRestore π) orig) = Chain.virtualPrefix ρ front)
    (hist : Chain.HistoryAt L (Chain.virtual ρ front) ρ e) :
    let t := semXIR (crTape c π L) chainStage s
    X.Inv t.M ∧ Challenges 0 e.first.block.challenges t.M ∧
    Challenges 1 e.middle.block.challenges t.M ∧ Challenges 2 e.last.challenges t.M ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2067 ≤ z) →
      Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I unpackStage s
  let v := semXIR I (Chain.guardedScan Chain.replayTab) u
  have hu : X.Inv u.M := inv_sem I (show WF unpackStage from ⟨Chain.recover_static.1,Nonce.wf⟩) hs
  have hv : X.Inv v.M := inv_sem I (Chain.guarded_safe _ Chain.replayTab_length).wf hu
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨eq,nb,fu⟩ := Chain.decoded c π orig L s len hs (le_trans (by decide) hz) expanded
  have pl : rd u.M pLSlot = toWord (posL π.size) :=
    (fu _ (by decide) (.inl (by decide))).trans slot
  obtain ⟨ans,fv⟩ := Chain.guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  change Dense.virtualOf π u = _ at eq
  rw [eq] at ans
  obtain ⟨a,b,d,f⟩ := Chain.copied I hv zv (Chain.transport_answers nb ans same) hist
  have inv := inv_sem I chainStage_static.1.wf hs
  dsimp only
  rw [chainStage,semXIR_seq,semXIR_seq] at inv ⊢
  exact ⟨inv,a,b,d,fun z hr hc hd ho =>
    (f z hr ho).trans ((fv z hr hc).trans (fu z hr hd))⟩

end Packed674.Machine
