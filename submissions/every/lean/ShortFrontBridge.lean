import ShortFrontBounds
import ShortFrontSetup

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

attribute [local irreducible] layout expandFront

theorem layout_fits (size : Nat) (room : denseBase+denseWords ≤ size) :
    ∀ e ∈ layout.zipIdx, SlotFits size e := by
  intro e he
  have h : layout[e.2]? = some e.1 := List.mem_zipIdx_iff_getElem?.mp he
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have hp := (layout_ok e.1 (List.mem_of_getElem? h)).1
  rw [layout_length] at hi
  simp only [SlotFits, denseBase, denseWords, logicalFront, physicalFront] at *
  omega

theorem layout_unique : (layout.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem setup_other (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) (j : Nat) (heap : regs ≤ j)
    (other : j < denseBase ∨ denseBase+denseWords ≤ j) :
    rd (semXIR I setup s).M j = rd s.M j := by
  rw [setup, semXIR_seq, resetHeap _ _ _ heap]
  apply recoverList_other I layout.zipIdx s inv (layout_fits _ room) j heap
  intro e he
  have h : layout[e.2]? = some e.1 := List.mem_zipIdx_iff_getElem?.mp he
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [layout_length] at hi
  change e.2 < denseWords at hi
  omega

theorem setup_word (c : Digest) (p : Proof) (L : Log) (s : St) (hp : p.size = proofBytes)
    (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size) (j : Nat) (hj : j < denseWords) :
    rd (semXIR (extractorInput c p L).toArray setup s).M (denseBase+j) =
      (packBytes (virtualTape p).data.toList).getD j 0 := by
  have hj' : j < layout.length := by rw [layout_length]; exact hj
  let f := layout[j]
  have hit : layout[j]? = some f := List.getElem?_eq_getElem hj'
  obtain ⟨hf, hw⟩ := layout_ok f (List.mem_of_getElem? hit)
  rw [setup, semXIR_seq, resetHeap _ _ _ (denseRegion_high j), virtualTape_slot p hp hit]
  have got := recoverList_hit (extractorInput c p L).toArray layout.zipIdx s inv
    (layout_fits _ room) layout_unique (f, j) (List.mem_zipIdx_iff_getElem?.mpr hit)
  exact got.trans (restored_slot_bits c p L hp f.1 f.2 hf (by omega))

theorem setup_model (c : Digest) (p : Proof) (L : Log) (s : St) (hp : p.size = proofBytes)
    (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size) :
    DenseState (extractorInput c p L).toArray (extractorInput c (virtualTape p) L).toArray
      (semXIR (extractorInput c p L).toArray setup s) := by
  refine ⟨inv_sem _ wf_setup inv, ?_, ?_⟩
  · intro a
    split
    · rename_i inside
      let j := a.toNat - 5
      have eq : a.toNat = 5+j := by unfold j; omega
      have hj : j < denseWords := by unfold j; omega
      have hw : j < ((virtualTape p).size+7)/8 := by
        rw [virtualTape_size p hp]
        simp only [denseWords, logicalFront, proofBytes] at *
        omega
      rw [eq, Nat.add_sub_cancel_left, getD_toArray, tape_getD_proof c (virtualTape p) L hw,
        ← List.getD_eq_getElem _ 0, setup_word c p L s hp inv room j hj]
    · exact tape_outside_prefix c p _ L ((virtualTape_size p hp).trans hp.symm)
        (virtualTape_tail p hp) _ (by assumption)
  · rw [setup, semXIR_seq]
    exact resetScratch _ _ (inv_sem _ recoverPrefix_wf inv)

#print axioms setup_model
#print axioms denseChain_exact
#print axioms bounds_layeredChain

end ShortFrontAligned
