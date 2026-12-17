import SmallCapsFrontSem
import ProjectedReadNoOut
import SmallCapsHeaderTape
import SmallCapsCheckpointChain

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords)

/-- The raw proof a tape proof `p` stands for. A compact proof expands to `front0`, whose derived
words (zero in `front0`, all inside `[fillLo, fillHi)` or from `tailLo` on) the verifier fills while
it replays the transcript; `raw` is restored from the filled front. -/
inductive RawOf (p : Proof) : Proof → Prop
  | compact {raw front0 front : Proof} {opened : List ByteArray}
      (size : p.size = packedBytes) (expanded : expandFront p = some front0)
      (filled : Filled front0 front)
      (restored : Restored front raw opened) : RawOf p raw
  | fallback (size : p.size = answerFallbackBytes) : RawOf p (p.extract 0 rawBytes)

theorem RawOf.size {p raw : Proof} (h : RawOf p raw) : raw.size = 176496 := by
  cases h with
  | compact _ _ _ h => exact restored_size h
  | fallback size => rw [ByteArray.size_extract,size]; decide

theorem RawOf.packed_or_fallback {p raw : Proof} (h : RawOf p raw) :
    p.size = packedBytes ∨ p.size = answerFallbackBytes := by
  cases h with
  | compact h _ _ _ => exact Or.inl h
  | fallback h => exact Or.inr h

theorem RawOf.sizes {p raw : Proof} (h : RawOf p raw) : 76424 ≤ p.size ∧ p.size ≤ 284368 := by
  rcases h.packed_or_fallback with a|a <;> rw [a] <;> decide

theorem RawOf.header {p raw : Proof} (h : RawOf p raw) (c : Digest) (L : Log) {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0 := by
  cases h with
  | compact size expanded filled restored =>
    exact compactHeaderWord c p _ _ _ L size expanded filled restored hj
  | fallback size => exact fallbackHeaderWord c p L size hj

theorem slots_bounded (slots : List (Nat × Nat)) (h : slots.length = 8937) :
    ∀ e ∈ slots.zipIdx, e.2 < 8937 := by
  intro e he
  obtain bounds := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)).1
  rwa [h] at bounds

theorem fallback_slots_bounded : ∀ e ∈ fallbackSlots, e.2 < 8937 := by
  intro e he
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp he
  exact List.mem_range.mp h

theorem noOut_layeredFront (pos : Nat) (R : XIR) (ok : FrontRecover R) (C : XIR)
    (chain : FrontChain C) (cap : Nat → Nat) : hasOut (layeredFront pos R C cap) = false := by
  simp only [layeredFront,layeredReads,hasOut,ok.noOut,chain.noOut, read6IR, hasOut_projectedReadIR]
  rfl

attribute [local irreducible] semXIR

/-- The front on the tape of `p`, for the raw proof `p` stands for. `ck`: a compact proof's
checkpoint is the chain's answer at `ckChain` (the verifier checks it). -/
theorem frontOfRaw {p raw : Proof} (h : RawOf p raw) (c : Digest) (L : Log)
    (ck : p.size = packedBytes → fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf p)) (s : St)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (sel : rd s.M rIsSz ≠ 0 ↔ p.size = packedBytes) :
    let I := (extractorInput c p L).toArray
    let after := semXIR I (.ite rIsSz compactFront fallbackFront) s
    Inv after.M ∧ after.o = s.o ∧ FrontReady after.M raw L := by
  let I := (extractorInput c p L).toArray
  dsimp only
  have space : denseBase+denseWords ≤ s.M.size := by
    change 33488896+9553 ≤ s.M.size
    change 2147483648+L.length+L.length ≤ s.M.size at room
    omega
  have low := h.sizes.1
  have high := h.sizes.2
  cases h with
  | compact size expanded filled restored =>
    have answer := ck size
    rw [semXIR_ite,if_neg (sel.mpr size),compactFront,← size]
    let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
    have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
    have space' : denseBase+denseWords ≤ indexed.M.size := by simpa only [indexed,size_sem] using space
    obtain ⟨a,b⟩ := front_sem c p _ L s (restored_size restored) high hq ht hlabels inv room
      recoverPacked packed_front compactChain compact_chain.wf
      (fun j => fillHi ≤ 8*j ∧ 8*j+8 ≤ tailLo) (fun _ kept below => ⟨kept, below⟩)
      (fun j hj kept => recoveredPacked_raw c p _ _ _ L indexed size expanded filled restored inv'
        space' hj (Or.inr kept))
      (fun t ti ts tr dense => chain_from_checkpoint c p _ L t
        ((restored_size restored).trans (by decide +kernel)) size hq ht hSt ti ts tr
        (fun j kept below hj => dense j hj ⟨kept, below⟩) answer)
      compactCapBase
      (fun i hi => by rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide +kernel)
      (fun i hi j hj => compactCapWords c p _ _ _ L size expanded filled restored hi hj)
    exact ⟨a,sem_o _ _ _ (noOut_layeredFront _ _ packed_front _ compact_chain _),b⟩
  | fallback size =>
    have no : rd s.M rIsSz = 0 := by
      by_contra hk
      have bad := sel.mp hk
      rw [size] at bad
      contradiction
    have program : fallbackChain = ShortFrontAligned.denseChain (posL p.size) (nCh6 P17) chainTable sd6 := by
      rw [fallbackChain, size]
    rw [semXIR_ite,if_pos no,fallbackFront,← size]
    let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
    have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
    have space' : denseBase+denseWords ≤ indexed.M.size := by simpa only [indexed,size_sem] using space
    have rawFit : (p.extract 0 rawBytes).size = 176496 := RawOf.size (.fallback size)
    obtain ⟨a,b⟩ := front_sem c p _ L s rawFit high hq ht hlabels inv room
      recoverFallback fallback_front fallbackChain fallback_chain.wf
      (fun _ => True) (fun _ _ _ => trivial)
      (fun j hj _ => recoveredFallback_raw c p L indexed size inv' space' hj)
      (fun t ti ts tr dense => by
        rw [program]
        obtain ⟨answers,keeps⟩ := chain_recovered c p _ L t (rawFit.trans (by decide +kernel)) low
          hq ht hSt ti ts tr (fun j hj => dense j hj trivial)
        exact ⟨fun i _ hi => answers i (hi.trans chainCut_lt),keeps⟩)
      capW6 (fun i hi => by rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide)
      (fun i hi j hj => fallbackCapWords c p L size hi hj)
    exact ⟨a,sem_o _ _ _ (noOut_layeredFront _ _ fallback_front _ fallback_chain _),b⟩

end Multiproof.SmallCaps
