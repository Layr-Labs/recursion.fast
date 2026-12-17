import SmallCapsDense
import ShortFrontRecoverFold
import SmallCapsRestore

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord rDensePos denseBase)

def layoutWord (j : Nat) : Nat :=
  if j < 7631 then j
  else if j < 7695 then j + 6734
  else if j < 8764 then j + 10534
  else j + 13030

def packedSlots (widths : List (Nat × Nat)) : Nat → Nat → List (Nat × Nat)
  | dataOff, bitOff =>
    match widths with
    | [] => []
    | (count, bw) :: rest =>
      if bw = 64 then
        (List.range count).map (fun i => (8 * (dataOff + i * 8), 64)) ++
          packedSlots rest (dataOff + count * 8) bitOff
      else
        (List.range count).map (fun i => (bitOff + i * bw, bw)) ++
          packedSlots rest dataOff (bitOff + count * bw)

def frontSlots : List (Nat × Nat) := packedSlots frontWidths.toList 0 (8 * dataFrontBytes)

def scatteredSlots : List ((Nat × Nat) × Nat) :=
  frontSlots.zipIdx.map fun (field, i) => (field, layoutWord i)

def restoreFront : XIR := ShortFrontAligned.recoverList scatteredSlots

theorem frontSlots_length : frontSlots.length = 8809 := by
  decide +kernel

theorem frontSlots_width :
    frontSlots.all (fun w => decide (1 ≤ w.2 ∧ w.2 ≤ 64 ∧ w.1 + w.2 ≤ 8 * shortFrontBytes ∧ (w.2 = 64 → w.1 % 64 = 0))) = true := by
  decide +kernel

theorem frontWords_range (i : Nat) (hi : i < 8809) : layoutWord i < 21839 := by
  unfold layoutWord
  split_ifs <;> omega

theorem layoutWord_strict : StrictMono layoutWord := by
  intro a b h
  unfold layoutWord
  split_ifs <;> omega

theorem restoreFront_fits (size : Nat) (h : denseBase+21887 ≤ size) :
    ∀ e ∈ scatteredSlots, ShortFrontAligned.SlotFits size e := by
  intro e he
  obtain ⟨⟨field, i⟩, hf, rfl⟩ := List.mem_map.mp he
  have entry := List.mem_zipIdx_iff_getElem?.mp hf
  have hi := (List.getElem?_eq_some_iff.mp entry).1
  have belongs := List.mem_of_getElem? entry
  have valid := of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ belongs)
  rw [frontSlots_length] at hi
  have target := frontWords_range i hi
  change 5 + field.1 / 64 + 1 < 2^64 ∧ denseBase + layoutWord i < 2^64 ∧ denseBase + layoutWord i < size
  change 1 ≤ field.2 ∧ field.2 ≤ 64 ∧ field.1 + field.2 ≤ 8 * 64048 ∧ _ at valid
  unfold denseBase at *
  exact ⟨by omega, by omega, by omega⟩

theorem restoreFront_unique : (scatteredSlots.map Prod.snd).Nodup := by
  unfold scatteredSlots
  rw [List.map_map]
  change (frontSlots.zipIdx.map (layoutWord ∘ Prod.snd)).Nodup
  rw [← List.map_map, List.zipIdx_map_snd]
  exact List.Nodup.map layoutWord_strict.injective (List.nodup_range' ..)

theorem restoreFront_hit (I : Array Word) (s : St) (inv : Inv s.M)
    (fit : denseBase+21887 ≤ s.M.size) {i : Nat} {field : Nat × Nat}
    (entry : frontSlots[i]? = some field) :
    Lvm.X.rd (semXIR I restoreFront s).M (denseBase+layoutWord i) =
      ShortFrontAligned.restoredValue I field.1 field.2 := by
  apply ShortFrontAligned.recoverList_hit I scatteredSlots s inv
    (restoreFront_fits _ fit) restoreFront_unique (field, layoutWord i)
  exact List.mem_map.mpr ⟨(field,i), List.mem_zipIdx_iff_getElem?.mpr entry, rfl⟩

end Multiproof.SmallCaps
