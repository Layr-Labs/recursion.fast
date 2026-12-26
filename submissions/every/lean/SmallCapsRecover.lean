import SmallCapsExtractLayout
import SmallCapsFrontValue
import ShortFrontDenseIO

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords SlotFits restoredValue)

theorem slot_kind {j : Nat} {f : Nat × Nat} (slot : frontSlots[j]? = some f) :
    j < 9384 ∧ ((f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1+8 ≤ 65576) ∨ (f.2 = 0 ∧ f.1 < 967) ∨ f.2 = 9) := by
  have hj := (List.getElem?_eq_some_iff.mp slot).1
  rw [frontSlots_length] at hj
  exact ⟨hj, of_decide_eq_true (List.all_eq_true.mp frontSlots_kind _ (List.mem_of_getElem? slot))⟩

theorem mem_staticSlots {e : (Nat × Nat) × Nat} (he : e ∈ staticSlots) :
    frontSlots[e.2]? = some e.1 ∧ e.1.2 = 8 := by
  obtain ⟨m, w⟩ := List.mem_filter.mp he
  exact ⟨List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem mem_codedSlots {e : NonceCode.Spec × Nat} (he : e ∈ codedSlots) :
    ∃ f, frontSlots[e.2]? = some f ∧ f.2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨m, w⟩ := List.mem_filter.mp hx
  exact ⟨x.1, List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem staticSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ staticSlots, SlotFits size e := by
  intro e he
  obtain ⟨slot, _⟩ := mem_staticSlots he
  obtain ⟨hj, kind⟩ := slot_kind slot
  have hf : e.1.1+8 ≤ 65576 := by rcases kind with k | k | k <;> omega
  change 5+e.1.1/8+1 < 2^64 ∧ denseBase+e.2 < 2^64 ∧ denseBase+e.2 < size
  change 33488896+9553 ≤ size at h
  change 5+e.1.1/8+1 < 2^64 ∧ 33488896+e.2 < 2^64 ∧ 33488896+e.2 < size
  exact ⟨by omega, by omega, by omega⟩

theorem zipIdx_snd_nodup : (frontSlots.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem staticSlots_unique : (staticSlots.map Prod.snd).Nodup :=
  zipIdx_snd_nodup.sublist ((List.filter_sublist).map _)

theorem codedSlots_unique : (codedSlots.map Prod.snd).Nodup := by
  have e : codedSlots.map Prod.snd = (frontSlots.zipIdx.filter fun x => x.1.2 == 0).map Prod.snd := by
    simp [codedSlots, List.map_map, Function.comp_def]
  rw [e]
  exact zipIdx_snd_nodup.sublist ((List.filter_sublist).map _)

theorem codedSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ codedSlots, denseBase + e.2 < size ∧ denseBase + e.2 < 2 ^ 64 := by
  intro e he
  obtain ⟨f, slot, _⟩ := mem_codedSlots he
  have hj := (slot_kind slot).1
  change 33488896+9553 ≤ size at h
  change 33488896+e.2 < size ∧ 33488896+e.2 < 2^64
  exact ⟨by omega, by omega⟩

theorem afterStatic_inv (I : Array Word) (s : St) (inv : Inv s.M) :
    Inv (semXIR I (recoverList staticSlots) s).M :=
  inv_sem I (ShortFrontAligned.prefix_fold_wf staticSlots) inv

/-- A stored word of the front, restored. -/
theorem packedStatic (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : frontSlots[j]? = some f) (w : f.2 = 8) :
    rd (semXIR I recoverPacked s).M (denseBase+j) = restoredValue I f.1 f.2 := by
  let mid := semXIR I (recoverList staticSlots) s
  have inv' : Inv mid.M := afterStatic_inv I s inv
  have room' : denseBase+denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
  have run : semXIR I recoverPacked s = semXIR I (NonceCode.decodeFront streamBase codedSlots) mid := by
    unfold recoverPacked
    rw [semXIR_seq]
  have heap : regs ≤ denseBase + j := by unfold regs denseBase; omega
  have away : ∀ e ∈ codedSlots, denseBase + j ≠ denseBase + e.2 := by
    intro e he same
    obtain ⟨g, gslot, gw⟩ := mem_codedSlots he
    rw [show e.2 = j by omega, slot] at gslot
    cases gslot
    omega
  rw [run, (NonceCode.decodeFront_sem I streamBase codedSlots mid inv' (codedSlots_fits _ room')
    codedSlots_unique).2 _ heap away]
  exact ShortFrontAligned.recoverList_hit I staticSlots s inv (staticSlots_fits _ room)
    staticSlots_unique (f, j) (List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr slot, by simp [w]⟩)

/-- A coded field of the front, decoded. -/
theorem packedCoded (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j i : Nat}
    (slot : frontSlots[j]? = some (i, 0)) :
    rd (semXIR I recoverPacked s).M (denseBase+j) =
      (NonceCode.decodeAll (fun t => I.getD t 0) streamBase codedSpecs 0).getD i 0 := by
  let mid := semXIR I (recoverList staticSlots) s
  have inv' : Inv mid.M := afterStatic_inv I s inv
  have room' : denseBase+denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
  have run : semXIR I recoverPacked s = semXIR I (NonceCode.decodeFront streamBase codedSlots) mid := by
    unfold recoverPacked
    rw [semXIR_seq]
  obtain ⟨hj, kind⟩ := slot_kind slot
  have hi : i < 967 := by rcases kind with k | k | k <;> simp at k <;> omega
  have idx := List.all_eq_true.mp codedSlots_index ((i, 0), j)
    (List.mem_zipIdx_iff_getElem?.mpr slot)
  have len : i < codedSlots.length := by rw [codedSlots_length]; exact hi
  rw [List.getD_eq_getElem _ _ (by simpa using len), List.getElem_map] at idx
  have idx' : codedSlots[i].2 = j := by simpa using idx
  have hit := (NonceCode.decodeFront_sem I streamBase codedSlots mid inv' (codedSlots_fits _ room')
    codedSlots_unique).1 i len
  rw [idx', codedSlots_specs] at hit
  rw [run, hit]

theorem fallbackSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ fallbackSlots, SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ := List.mem_range.mp hj
  have hL := frontWords_range j hJ
  simp only [SlotFits]
  change 33488896+9553 ≤ size at h
  change 5+8*layoutWord j/8+1 < 2^64 ∧ 33488896+j < 2^64 ∧ 33488896+j < size
  exact ⟨by omega, by omega, by omega⟩

theorem fallbackSlots_unique : (fallbackSlots.map Prod.snd).Nodup := by
  simpa [fallbackSlots, List.map_map, Function.comp_def] using List.nodup_range (n := 9384)

theorem fallbackSlot (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} (hj : j < 9384) :
    rd (semXIR I recoverFallback s).M (denseBase+j) = I.getD (5+layoutWord j) 0 := by
  have included : ((8*layoutWord j, 8), j) ∈ fallbackSlots :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  rw [show recoverFallback = recoverList fallbackSlots from rfl,
    ShortFrontAligned.recoverList_hit I fallbackSlots s inv
      (fallbackSlots_fits _ room) fallbackSlots_unique _ included]
  simpa [restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5+layoutWord j) 0)

end Multiproof.SmallCaps
