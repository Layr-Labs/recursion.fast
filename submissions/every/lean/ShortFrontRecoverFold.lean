import ShortFrontRecoverSlot

namespace ShortFrontAligned
open RecursionFast Lvm.X

def SlotFits (size : Nat) (entry : (Nat × Nat) × Nat) : Prop :=
  5 + entry.1.1 / 64 + 1 < 2^64 ∧ denseBase + entry.2 < 2^64 ∧
    denseBase + entry.2 < size

theorem recoverList_other (I : Array Word) (xs : List ((Nat × Nat) × Nat)) (s : St)
    (inv : Inv s.M) (fit : ∀ entry ∈ xs, SlotFits s.M.size entry)
    (i : Nat) (heap : regs ≤ i) (other : ∀ e ∈ xs, i ≠ denseBase + e.2) :
    Lvm.X.rd (semXIR I (recoverList xs) s).M i = Lvm.X.rd s.M i := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    let next := semXIR I (recoverSlot e.2 e.1) s
    have inv' : Inv next.M := inv_sem I (recoverSlot_wf ..) inv
    have fit' : ∀ entry ∈ xs, SlotFits next.M.size entry := by
      intro entry mem
      simpa only [next, size_sem] using fit entry (List.mem_cons_of_mem _ mem)
    have eqTail := ih next inv' fit' (fun entry mem => other entry (List.mem_cons_of_mem _ mem))
    obtain ⟨readFit, wordFit, memFit⟩ := fit e (by simp)
    have eqHead := recoverSlot_heap I s e.2 e.1 inv readFit wordFit memFit i heap
    rw [if_neg (other e (by simp))] at eqHead
    exact eqTail.trans eqHead

theorem recoverList_hit (I : Array Word) (xs : List ((Nat × Nat) × Nat)) (s : St)
    (inv : Inv s.M) (fit : ∀ entry ∈ xs, SlotFits s.M.size entry)
    (unique : (xs.map Prod.snd).Nodup) (e : (Nat × Nat) × Nat) (mem : e ∈ xs) :
    Lvm.X.rd (semXIR I (recoverList xs) s).M (denseBase + e.2) =
      restoredValue I e.1.1 e.1.2 := by
  induction xs generalizing s with
  | nil => simp at mem
  | cons head xs ih =>
    let next := semXIR I (recoverSlot head.2 head.1) s
    have inv' : Inv next.M := inv_sem I (recoverSlot_wf ..) inv
    have fit' : ∀ entry ∈ xs, SlotFits next.M.size entry := by
      intro entry belongs
      simpa only [next, size_sem] using fit entry (List.mem_cons_of_mem _ belongs)
    have distinct : head.2 ∉ xs.map Prod.snd ∧ (xs.map Prod.snd).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using unique
    rcases List.mem_cons.mp mem with same | later
    · subst e
      have loc : regs ≤ denseBase + head.2 := by unfold regs denseBase; omega
      have sep (entry : (Nat × Nat) × Nat) (belongs : entry ∈ xs) :
          denseBase + head.2 ≠ denseBase + entry.2 := by
        intro same
        exact distinct.1 (List.mem_map.mpr ⟨entry, belongs, by omega⟩)
      have eqTail := recoverList_other I xs next inv' fit' _ loc sep
      obtain ⟨readFit, wordFit, memFit⟩ := fit head (by simp)
      have eqHead := recoverSlot_heap I s head.2 head.1 inv readFit wordFit memFit _ loc
      rw [if_pos rfl] at eqHead
      exact eqTail.trans eqHead
    · exact ih next inv' fit' distinct.2 later

end ShortFrontAligned
