-- New for M-c7i (C7 stage 2, item D): the front recovery of the stage-2 extractor. Copies of `SmallCapsRecover`
-- (slot kinds, static/coded slots, the restored words) and of `SmallCapsMachineFacts.packed_front` over the stage-2
-- tables `frontSlots2`/`staticSlots2`/`codedSlots2`/`streamBase2`/`fallbackSlots2` (7,739 front words, 739 coded fields,
-- stored words before the checkpoint byte 55,080).
import SmallCapsFuel2

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (frontSlots2 frontSlots2_length frontWords2 staticSlots2 codedSlots2 codedSlots2_length
  codedSlots2_index codedSlots2_specs codedSpecs2 streamBase2)
open ShortFrontAligned (recoverList denseBase denseWords SlotFits restoredValue)

/-- Every stage-2 logical word is a stored aligned word before the checkpoint, one of the 739 coded fields, or a
derived word. -/
theorem frontSlots2_kinds :
    frontSlots2.all (fun w => decide ((w.2 = 8 ∧ w.1 % 8 = 0 ∧ w.1+8 ≤ 55080) ∨ (w.2 = 0 ∧ w.1 < 739) ∨
      w.2 = 9)) = true := by
  rw [Multiproof.SmallCaps2.frontSlots2_eq]; decide +kernel

theorem frontWords2_eq : frontWords2 = 7776 := rfl

theorem slot_kind2 {j : Nat} {f : Nat × Nat} (slot : frontSlots2[j]? = some f) :
    j < 7776 ∧ ((f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1+8 ≤ 55080) ∨ (f.2 = 0 ∧ f.1 < 739) ∨ f.2 = 9) := by
  have hj := (List.getElem?_eq_some_iff.mp slot).1
  rw [frontSlots2_length.1, frontWords2_eq] at hj
  exact ⟨hj, of_decide_eq_true (List.all_eq_true.mp frontSlots2_kinds _ (List.mem_of_getElem? slot))⟩

theorem mem_staticSlots2 {e : (Nat × Nat) × Nat} (he : e ∈ staticSlots2) :
    frontSlots2[e.2]? = some e.1 ∧ e.1.2 = 8 := by
  obtain ⟨m, w⟩ := List.mem_filter.mp he
  exact ⟨List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem mem_codedSlots2 {e : NonceCode.Spec × Nat} (he : e ∈ codedSlots2) :
    ∃ f, frontSlots2[e.2]? = some f ∧ f.2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨m, w⟩ := List.mem_filter.mp hx
  exact ⟨x.1, List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem staticSlots2_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ staticSlots2, SlotFits size e := by
  intro e he
  obtain ⟨slot, _⟩ := mem_staticSlots2 he
  obtain ⟨hj, kind⟩ := slot_kind2 slot
  have hf : e.1.1+8 ≤ 55080 := by rcases kind with k | k | k <;> omega
  change 5+e.1.1/8+1 < 2^64 ∧ denseBase+e.2 < 2^64 ∧ denseBase+e.2 < size
  change 33488896+9553 ≤ size at h
  change 5+e.1.1/8+1 < 2^64 ∧ 33488896+e.2 < 2^64 ∧ 33488896+e.2 < size
  exact ⟨by omega, by omega, by omega⟩

theorem zipIdx_snd_nodup2 : (frontSlots2.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem staticSlots2_unique : (staticSlots2.map Prod.snd).Nodup :=
  zipIdx_snd_nodup2.sublist ((List.filter_sublist).map _)

theorem codedSlots2_unique : (codedSlots2.map Prod.snd).Nodup := by
  have e : codedSlots2.map Prod.snd = (frontSlots2.zipIdx.filter fun x => x.1.2 == 0).map Prod.snd := by
    simp [codedSlots2, List.map_map, Function.comp_def]
  rw [e]
  exact zipIdx_snd_nodup2.sublist ((List.filter_sublist).map _)

theorem codedSlots2_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ codedSlots2, denseBase + e.2 < size ∧ denseBase + e.2 < 2 ^ 64 := by
  intro e he
  obtain ⟨f, slot, _⟩ := mem_codedSlots2 he
  have hj := (slot_kind2 slot).1
  change 33488896+9553 ≤ size at h
  change 33488896+e.2 < size ∧ 33488896+e.2 < 2^64
  exact ⟨by omega, by omega⟩

/-- `prefix_fold_wf` stated on `recoverList` (on a variable list, so the elaborator never evaluates a slot table). -/
theorem wf_recoverList (l : List ((Nat × Nat) × Nat)) : WF (recoverList l) := ShortFrontAligned.prefix_fold_wf l

theorem afterList_inv (l : List ((Nat × Nat) × Nat)) (I : Array Word) (s : St) (inv : Inv s.M) :
    Inv (semXIR I (recoverList l) s).M :=
  inv_sem I (wf_recoverList l) inv

set_option maxRecDepth 200000 in
theorem afterStatic2_inv (I : Array Word) (s : St) (inv : Inv s.M) :
    Inv (semXIR I (recoverList staticSlots2) s).M :=
  afterList_inv staticSlots2 I s inv

-- M-c11: the run of `recoverPacked2` as one equation, and the room after the stored words as a rewrite (the `let`,
-- `unfold` and `simpa` steps the three theorems below had cost about 5 s of kernel time each).
theorem recoverPacked2_run (I : Array Word) (s : St) :
    semXIR I recoverPacked2 s = semXIR I (NonceCode.decodeFront streamBase2 codedSlots2)
      (semXIR I (recoverList staticSlots2) s) := by
  rw [recoverPacked2, semXIR_seq]

theorem afterStatic2_room (I : Array Word) (s : St) (room : denseBase+denseWords ≤ s.M.size) :
    denseBase+denseWords ≤ (semXIR I (recoverList staticSlots2) s).M.size := by
  rw [size_sem]; exact room

set_option maxRecDepth 200000 in
/-- **The stage-2 packed front's restoration program has the shared front facts.** -/
theorem packed_front2 : FrontRecover recoverPacked2 where
  -- M-c11: the unfoldings as equations (the anonymous constructors and the `change` cost about 1.4 s each).
  wf := by rw [recoverPacked2, WF]; exact ⟨wf_recoverList staticSlots2, NonceCode.decodeFront_wf _ _⟩
  noLoop := by rw [recoverPacked2, NoLoopT]; exact ⟨noLoop_recover staticSlots2, NonceCode.decodeFront_noLoop _ _⟩
  noOut := by
    rw [recoverPacked2, hasOut, recover_noOut, decodeFront_noOut]
    rfl
  cost := fun t => (cost_recoverPacked2 t).trans (by norm_num)
  keep := fun I s inv room j heap high => by
    rw [recoverPacked2_run, (NonceCode.decodeFront_sem I streamBase2 codedSlots2 _ (afterStatic2_inv I s inv)
      (codedSlots2_fits _ (afterStatic2_room I s room)) codedSlots2_unique).2 j heap (fun e he => by
        obtain ⟨f, slot, _⟩ := mem_codedSlots2 he
        have := (slot_kind2 slot).1
        change ¬ j = 33488896 + e.2
        change 33488896+9553 ≤ j at high
        omega)]
    exact ShortFrontAligned.recoverList_other I staticSlots2 s inv (staticSlots2_fits _ room) j heap
      (fun e he => by
        obtain ⟨slot, _⟩ := mem_staticSlots2 he
        have := (slot_kind2 slot).1
        change ¬ j = 33488896 + e.2
        change 33488896+9553 ≤ j at high
        omega)

/-- A stored word of the stage-2 front, restored. -/
theorem packedStatic2 (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : frontSlots2[j]? = some f) (w : f.2 = 8) :
    rd (semXIR I recoverPacked2 s).M (denseBase+j) = restoredValue I f.1 f.2 := by
  have heap : regs ≤ denseBase + j := by unfold regs denseBase; omega
  have away : ∀ e ∈ codedSlots2, denseBase + j ≠ denseBase + e.2 := by
    intro e he same
    obtain ⟨g, gslot, gw⟩ := mem_codedSlots2 he
    rw [show e.2 = j by omega, slot] at gslot
    cases gslot
    omega
  rw [recoverPacked2_run, (NonceCode.decodeFront_sem I streamBase2 codedSlots2 _ (afterStatic2_inv I s inv)
    (codedSlots2_fits _ (afterStatic2_room I s room)) codedSlots2_unique).2 _ heap away]
  exact ShortFrontAligned.recoverList_hit I staticSlots2 s inv (staticSlots2_fits _ room)
    staticSlots2_unique (f, j) (List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr slot, by simp [w]⟩)

/-- A coded field of the stage-2 front, decoded. -/
theorem packedCoded2 (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j i : Nat}
    (slot : frontSlots2[j]? = some (i, 0)) :
    rd (semXIR I recoverPacked2 s).M (denseBase+j) =
      (NonceCode.decodeAll (fun t => I.getD t 0) streamBase2 codedSpecs2 0).getD i 0 := by
  obtain ⟨hj, kind⟩ := slot_kind2 slot
  have hi : i < 739 := by rcases kind with k | k | k <;> simp at k <;> omega
  have idx := List.all_eq_true.mp codedSlots2_index ((i, 0), j)
    (List.mem_zipIdx_iff_getElem?.mpr slot)
  have len : i < codedSlots2.length := by rw [codedSlots2_length]; exact hi
  rw [List.getD_eq_getElem _ _ (by simpa using len), List.getElem_map] at idx
  have idx' : codedSlots2[i].2 = j := by simpa using idx
  have hit := (NonceCode.decodeFront_sem I streamBase2 codedSlots2 _ (afterStatic2_inv I s inv)
    (codedSlots2_fits _ (afterStatic2_room I s room)) codedSlots2_unique).1 i len
  rw [idx', codedSlots2_specs] at hit
  rw [recoverPacked2_run, hit]

theorem fallbackSlots2_unique : (fallbackSlots2.map Prod.snd).Nodup := by
  simpa [fallbackSlots2, List.map_map, Function.comp_def] using List.nodup_range (n := 7776)

/-- A word of a stage-2 fallback proof's front: the raw proof's word `layoutWord2 j`. -/
theorem fallbackSlot2 (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} (hj : j < 7776) :
    rd (semXIR I recoverFallback2 s).M (denseBase+j) = I.getD (5+layoutWord2 j) 0 := by
  have included : ((8*layoutWord2 j, 8), j) ∈ fallbackSlots2 :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  rw [show recoverFallback2 = recoverList fallbackSlots2 from rfl,
    ShortFrontAligned.recoverList_hit I fallbackSlots2 s inv
      (fallbackSlots2_fits _ room) fallbackSlots2_unique _ included]
  simpa [restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5+layoutWord2 j) 0)

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.packed_front2
#print axioms Multiproof.SmallCapsX2.packedStatic2
#print axioms Multiproof.SmallCapsX2.packedCoded2
#print axioms Multiproof.SmallCapsX2.fallbackSlot2
