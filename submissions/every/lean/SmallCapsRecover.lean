import SmallCapsExtractLayout
import SmallCapsFrontValue
import ShortFrontDenseIO

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords SlotFits restoredValue)

theorem packedSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ frontSlots.zipIdx, SlotFits size e := by
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have valid := of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ (List.mem_of_getElem? he))
  rw [frontSlots_length] at hi
  change 5+e.1.1/64+1 < 2^64 ∧ denseBase+e.2 < 2^64 ∧ denseBase+e.2 < size
  change 1 ≤ e.1.2 ∧ e.1.2 ≤ 64 ∧ e.1.1+e.1.2 ≤ 8*44360 ∧ _ at valid
  change 33488896+9553 ≤ size at h
  change 5+e.1.1/64+1 < 2^64 ∧ 33488896+e.2 < 2^64 ∧ 33488896+e.2 < size
  exact ⟨by omega, by omega, by omega⟩

theorem packedSlots_unique : (frontSlots.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem packedSlot (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : frontSlots[j]? = some f) :
    rd (semXIR I recoverPacked s).M (denseBase+j) = restoredValue I f.1 f.2 :=
  ShortFrontAligned.recoverList_hit I frontSlots.zipIdx s inv
    (packedSlots_fits _ room) packedSlots_unique (f,j) (List.mem_zipIdx_iff_getElem?.mpr slot)

theorem fallbackSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ fallbackSlots, SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ := List.mem_range.mp hj
  have hL := frontWords_range j hJ
  simp only [SlotFits]
  change 33488896+9553 ≤ size at h
  change 5+64*layoutWord j/64+1 < 2^64 ∧ 33488896+j < 2^64 ∧ 33488896+j < size
  exact ⟨by omega, by omega, by omega⟩

theorem fallbackSlots_unique : (fallbackSlots.map Prod.snd).Nodup := by
  simpa [fallbackSlots, List.map_map, Function.comp_def] using List.nodup_range (n := 6411)

theorem fallbackSlot (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} (hj : j < 6411) :
    rd (semXIR I recoverFallback s).M (denseBase+j) = I.getD (5+layoutWord j) 0 := by
  have included : ((64*layoutWord j, 64), j) ∈ fallbackSlots :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  rw [show recoverFallback = recoverList fallbackSlots from rfl,
    ShortFrontAligned.recoverList_hit I fallbackSlots s inv
      (fallbackSlots_fits _ room) fallbackSlots_unique _ included]
  simpa [restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5+layoutWord j) 0)

end Multiproof.SmallCaps
