import PackedBundle0349

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open RowFold (Challenges)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

-- Reconstruct the packed transcript once. Each of the three decoder
-- stages can subsequently read its own four challenge pairs.
def chainStage : XIR := .seq Chain.recover
  (.seq (Chain.guardedScan Chain.replayTab) (cpsIR Chain.copies))

private theorem chain_static_of_parts (a : XIR) (tab : List Word) (cs : List (Bool × Nat × Nat))
    (ok : WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 72500 ∧ ∀ t, cost a t ≤ 99000)
    (ht : tab.length = 1336) (hs : cs.length = 48) : SafeStage (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) ∧ hasOut (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) = false ∧
    sizeIR (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) ≤ 88000 ∧ ∀ t, cost (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) t ≤ 113000 + 240*t := by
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
    sizeIR chainStage ≤ 88000 ∧ ∀ t, cost chainStage t ≤ 113000 + 240*t :=
  chain_static_of_parts Chain.recover Chain.replayTab Chain.copies
    Chain.recover_static Chain.replayTab_length Chain.copies_static.1


namespace Chain
/-- All replay spans end by the shared prefix. The physical suffix may be
    shorter than the suffix restored by interpolation. -/
theorem transport_answers {π ρ front : Proof} (hp : 17248 ≤ π.size) (hf : front.size = 7224)
    {L : Log} {M : Array Word} (h : Answers L (sparseVirtual π front) M)
    (same : virtualPrefix (sparseRestore π) front = virtualPrefix ρ front) :
    Answers L (virtual ρ front) M := by
  have len := virtualPrefix_size (sparse_min π hp) hf
  have eq : target (sparseVirtual π front) = target (virtual ρ front) := by
    funext p st
    have fit : (span p).1 + (span p).2 ≤
        (virtualPrefix (sparseRestore π) front).size := by
      rw [len]
      exact (span_valid p).2.2
    unfold target
    split
    · rfl
    · rw [piece,piece,sparseVirtual,virtual,←same,
        ByteArray.extract_append_left_exact _ _ _ _ fit,ByteArray.extract_append_left_exact _ _ _ _ fit]
  unfold Answers at h ⊢
  rwa [← eq]
end Chain

theorem chainStage_sem (c : Digest) (π front : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    {ρ : Proof} (same : Chain.virtualPrefix (Chain.sparseRestore π) front = Chain.virtualPrefix ρ front)
    (hist : Chain.HistoryAt L (Chain.virtual ρ front) ρ e) :
    let t := semXIR (crTape c π L) chainStage s
    X.Inv t.M ∧ Challenges 0 e.first.block.challenges t.M ∧
    Challenges 1 e.middle.block.challenges t.M ∧ Challenges 2 e.last.challenges t.M ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2283 ≤ z) →
      Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I Chain.recover s
  let v := semXIR I (Chain.guardedScan Chain.replayTab) u
  have hu : X.Inv u.M := inv_sem I Chain.recover_static.1 hs
  have hv : X.Inv v.M := inv_sem I (Chain.guarded_safe _ Chain.replayTab_length).wf hu
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨eq,fu⟩ := Chain.recover_sem c π front L s len hs (le_trans (by decide) hz) expanded
    (Front.expand_size expanded)
  have pl : rd u.M pLSlot = toWord (posL π.size) :=
    (fu _ (by decide) (.inl (by decide))).trans slot
  obtain ⟨ans,fv⟩ := Chain.guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  change Dense.virtualOf π u = Chain.sparseVirtual π front at eq
  rw [eq] at ans
  obtain ⟨a,b,d,f⟩ := Chain.copied I hv zv (Chain.transport_answers (by omega) (Front.expand_size expanded) ans same) hist
  have inv := inv_sem I chainStage_static.1.wf hs
  dsimp only
  rw [chainStage,semXIR_seq,semXIR_seq] at inv ⊢
  exact ⟨inv,a,b,d,fun z hr hc hd ho =>
    (f z hr ho).trans ((fv z hr hc).trans (fu z hr hd))⟩

end Packed674.Machine
