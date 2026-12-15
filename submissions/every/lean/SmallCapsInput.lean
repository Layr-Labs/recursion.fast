import SmallCapsFrontSem
import ProjectedReadNoOut
import SmallCapsHeaderTape

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords)

inductive RawOf (p : Proof) : Proof → Prop
  | compact {raw front : Proof} {opened : List ByteArray}
      (size : p.size = packedBytes) (expanded : expandFront p = some front)
      (restored : Restored front raw opened) : RawOf p raw
  | fallback (size : p.size = answerFallbackBytes) : RawOf p (p.extract 0 rawBytes)

theorem RawOf.size {p raw : Proof} (h : RawOf p raw) : raw.size = 196408 := by
  cases h with
  | compact _ _ h => exact restored_size h
  | fallback size => rw [ByteArray.size_extract,size]; decide

theorem RawOf.packed_or_fallback {p raw : Proof} (h : RawOf p raw) :
    p.size = packedBytes ∨ p.size = answerFallbackBytes := by
  cases h with
  | compact h _ _ => exact Or.inl h
  | fallback h => exact Or.inr h

theorem RawOf.sizes {p raw : Proof} (h : RawOf p raw) : 81920 ≤ p.size ∧ p.size ≤ 297048 := by
  rcases h.packed_or_fallback with a|a <;> rw [a] <;> decide

theorem RawOf.header {p raw : Proof} (h : RawOf p raw) (c : Digest) (L : Log) {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0 := by
  cases h with
  | compact size expanded restored => exact compactHeaderWord c p _ _ L size expanded restored hj
  | fallback size => exact fallbackHeaderWord c p L size hj

theorem slots_bounded (slots : List (Nat × Nat)) (h : slots.length = 9999) :
    ∀ e ∈ slots.zipIdx, e.2 < 9999 := by
  intro e he
  obtain bounds := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)).1
  rwa [h] at bounds

theorem fallback_slots_bounded : ∀ e ∈ fallbackSlots, e.2 < 9999 := by
  intro e he
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp he
  exact List.mem_range.mp h

theorem noOut_layeredFront (pos : Nat) (slots : List ((Nat × Nat) × Nat))
    (cap : Nat → Nat) : hasOut (layeredFront pos (recoverList slots) cap) = false := by
  simp only [layeredFront,layeredReads,hasOut,recover_noOut,ShortFrontAligned.hasOut_denseChain, read6IR, hasOut_projectedReadIR]
  rfl

attribute [local irreducible] semXIR

theorem frontOfRaw {p raw : Proof} (h : RawOf p raw) (c : Digest) (L : Log) (s : St)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (sel : rd s.M rIsSz ≠ 0 ↔ p.size = packedBytes) :
    let I := (extractorInput c p L).toArray
    let after := semXIR I (.ite rIsSz compactFront fallbackFront) s
    Inv after.M ∧ after.o = s.o ∧ FrontReady after.M raw L := by
  let I := (extractorInput c p L).toArray
  dsimp only
  have space : denseBase+denseWords ≤ s.M.size := by
    change 33488896+10240 ≤ s.M.size
    change 2147483648+L.length+L.length ≤ s.M.size at room
    omega
  have low := h.sizes.1
  have high := h.sizes.2
  cases h with
  | compact size expanded restored =>
    rw [semXIR_ite,if_neg (sel.mpr size),compactFront,← size]
    let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
    have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
    have space' : denseBase+denseWords ≤ indexed.M.size := by simpa only [indexed,size_sem] using space
    obtain ⟨a,b⟩ := front_sem c p _ L s (restored_size restored) low high hq ht hSt hlabels inv room
      frontSlots.zipIdx (slots_bounded _ frontSlots_length) (packedSlots_fits _ space)
      (fun j hj => recoveredPacked_raw c p _ _ L indexed size expanded restored inv' space' hj)
      compactCapBase
      (fun i hi => by rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide +kernel)
      (fun i hi j hj => compactCapWords c p _ _ L size expanded restored hi hj)
    exact ⟨a,sem_o _ _ _ (noOut_layeredFront _ _ _),b⟩
  | fallback size =>
    have no : rd s.M rIsSz = 0 := by
      by_contra hk
      have bad := sel.mp hk
      rw [size] at bad
      contradiction
    rw [semXIR_ite,if_pos no,fallbackFront,← size]
    let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
    have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
    have space' : denseBase+denseWords ≤ indexed.M.size := by simpa only [indexed,size_sem] using space
    have rawFit : (p.extract 0 rawBytes).size = 196408 := RawOf.size (.fallback size)
    obtain ⟨a,b⟩ := front_sem c p _ L s rawFit low high hq ht hSt hlabels inv room
      fallbackSlots fallback_slots_bounded (fallbackSlots_fits _ space)
      (fun j hj => recoveredFallback_raw c p L indexed size inv' space' hj)
      capW6 (fun i hi => by rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide)
      (fun i hi j hj => fallbackCapWords c p L size hi hj)
    exact ⟨a,sem_o _ _ _ (noOut_layeredFront _ _ _),b⟩

end Multiproof.SmallCaps
