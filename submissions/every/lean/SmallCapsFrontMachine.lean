import SmallCapsDense
import ShortFrontRecoverFold
import SmallCapsRestore

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord rDensePos denseBase)

def layoutWord (j : Nat) : Nat :=
  if j < 5489 then j
  else if j < 5545 then j + 9450
  else if j < 6625 then j + 14130
  else j + 17842

def packedSlots (widths : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | off =>
    match widths with
    | [] => []
    | (count, width) :: rest =>
      (List.range count).map (fun i => (off + i*width, width)) ++ packedSlots rest (off+count*width)

def frontSlots : List (Nat × Nat) := packedSlots frontWidths.toList 0

def scatteredSlots : List ((Nat × Nat) × Nat) :=
  frontSlots.zipIdx.map fun (field, i) => (field, layoutWord i)

def restoreFront : XIR := ShortFrontAligned.recoverList scatteredSlots

theorem frontSlots_length : frontSlots.length = 6670 := by
  decide +kernel

theorem frontSlots_width :
    frontSlots.all (fun w => decide (1 ≤ w.2 ∧ w.2 ≤ 8 ∧ w.1+w.2 ≤ 48768)) = true := by
  decide +kernel

theorem frontWords_range (i : Nat) (hi : i < 6670) : layoutWord i < 24512 := by
  unfold layoutWord
  split_ifs <;> omega

theorem layoutWord_strict : StrictMono layoutWord := by
  intro a b h
  unfold layoutWord
  split_ifs <;> omega

theorem restoreFront_fits (size : Nat) (h : denseBase+24512 ≤ size) :
    ∀ e ∈ scatteredSlots, ShortFrontAligned.SlotFits size e := by
  intro e he
  obtain ⟨⟨field, i⟩, hf, rfl⟩ := List.mem_map.mp he
  have entry := List.mem_zipIdx_iff_getElem?.mp hf
  have hi := (List.getElem?_eq_some_iff.mp entry).1
  have belongs := List.mem_of_getElem? entry
  have valid := of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ belongs)
  rw [frontSlots_length] at hi
  have target := frontWords_range i hi
  change 5 + field.1 / 8 + 1 < 2^64 ∧ denseBase + layoutWord i < 2^64 ∧ denseBase + layoutWord i < size
  change 1 ≤ field.2 ∧ field.2 ≤ 8 ∧ field.1+field.2 ≤ 48768 at valid
  unfold denseBase at *
  exact ⟨by omega, by omega, by omega⟩

theorem restoreFront_unique : (scatteredSlots.map Prod.snd).Nodup := by
  unfold scatteredSlots
  rw [List.map_map]
  change (frontSlots.zipIdx.map (layoutWord ∘ Prod.snd)).Nodup
  rw [← List.map_map, List.zipIdx_map_snd]
  exact List.Nodup.map layoutWord_strict.injective (List.nodup_range' ..)

theorem restoreFront_hit (I : Array Word) (s : St) (inv : Inv s.M)
    (fit : denseBase+24512 ≤ s.M.size) {i : Nat} {field : Nat × Nat}
    (entry : frontSlots[i]? = some field) :
    Lvm.X.rd (semXIR I restoreFront s).M (denseBase+layoutWord i) =
      ShortFrontAligned.restoredValue I field.1 field.2 := by
  apply ShortFrontAligned.recoverList_hit I scatteredSlots s inv
    (restoreFront_fits _ fit) restoreFront_unique (field, layoutWord i)
  exact List.mem_map.mpr ⟨(field,i), List.mem_zipIdx_iff_getElem?.mpr entry, rfl⟩

end Multiproof.SmallCaps
