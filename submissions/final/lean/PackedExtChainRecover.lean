import PackedBundle0338

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

attribute [local irreducible] slots

def recover : XIR := .seq (recoverList slots.zipIdx) patch

private theorem recover_static_of_length (xs : List Slot) (len : xs.length = Dense.denseWordsB) : WF (.seq (recoverList xs.zipIdx) patch) ∧ NoLoopT (.seq (recoverList xs.zipIdx) patch) ∧ hasOut (.seq (recoverList xs.zipIdx) patch) = false ∧
    sizeIR (.seq (recoverList xs.zipIdx) patch) ≤ 72500 ∧ ∀ t, cost (.seq (recoverList xs.zipIdx) patch) t ≤ 99000 := by
  obtain ⟨w,n,o,s,c⟩ := patch_static
  refine ⟨⟨prefix_fold_wf _,w⟩,⟨noLoop_recoverList _,n⟩,?_,?_,?_⟩
  · simp [hasOut,hasOut_recoverList,o]
  · have h := size_recoverList_le xs.zipIdx
    rw [List.length_zipIdx,len] at h
    simp only [sizeIR]; unfold Dense.denseWordsB at h; omega
  · intro t
    have h := cost_recoverList xs.zipIdx t
    rw [List.length_zipIdx,len] at h
    have := c t
    simp only [cost]; unfold Dense.denseWordsB at h; omega

theorem recover_static : WF recover ∧ NoLoopT recover ∧ hasOut recover = false ∧
    sizeIR recover ≤ 72500 ∧ ∀ t, cost recover t ≤ 99000 :=
  recover_static_of_length slots slots_length

theorem fits (size : Nat) (h : denseBase + 2251 ≤ size) :
    ∀ e ∈ slots.zipIdx, SlotFits size e := by
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have valid := of_decide_eq_true (List.all_eq_true.mp slots_good _ (List.mem_of_getElem? he))
  rw [slots_length] at hi
  unfold SlotFits
  unfold denseBase Dense.denseWordsB shortFrontBytes at *
  rcases valid with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> exact ⟨by omega, by omega, by omega⟩

theorem unique_slots : (slots.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem cross_slot {j : Nat} {s : Slot} (he : slots[j]? = some s) : s = (54,2) ↔ j = 164 := by
  have hj := (List.getElem?_eq_some_iff.mp he).1
  constructor
  · intro h
    subst s
    by_contra hn
    have m : (54,2) ∈ slots.take 164 ++ slots.drop 165 := by
      rw [List.mem_append]
      by_cases hj' : j < 164
      · left; apply List.mem_of_getElem? (i := j)
        rwa [List.getElem?_take_of_lt hj']
      · right; apply List.mem_of_getElem? (i := j-165)
        rwa [List.getElem?_drop,Nat.add_sub_of_le (by omega)]
    have hit := List.contains_iff_mem.mpr m
    rw [slots_split.2] at hit
    contradiction
  · rintro rfl
    exact Option.some.inj (he.symm.trans slots_split.1)

theorem unpack_size (p : Proof) (s : Slot) : (unpack p s).size = 8 := by
  unfold unpack
  split
  · rfl
  · apply inflateWord_size
theorem extract_unpacked (p : ByteArray) (slots : List (Nat × Nat)) {j : Nat} (hj : j < slots.length) :
    (concatBytes (slots.map (unpack p))).extract (8 * j) (8 * j + 8) = unpack p slots[j] := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons head tail ih =>
    have headSize : (unpack p head).size = 8 := unpack_size p head
    change (unpack p head ++ concatBytes (tail.map (unpack p))).extract (8 * j) (8 * j + 8) = _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [← headSize, ByteArray.extract_append]
      simp
    | succ j =>
      rw [show 8 * (j + 1) = (unpack p head).size + 8 * j by omega,
        show (unpack p head).size + 8 * j + 8 =
          (unpack p head).size + (8 * j + 8) by omega, ByteArray.extract_append_size_add]
      exact ih (by simpa using hj)

theorem recover_word (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2251 ≤ s.M.size)
    {j : Nat} (hj : j < 2251) :
    let v := semXIR (extractorInput c p L).toArray recover s
    rd v.M (denseBase+j) = toWord (ofLE (unpack p (slots[j]'(by rw [slots_length]; exact hj))).data.toList) := by
  let I := (extractorInput c p L).toArray
  let t := semXIR I (recoverList slots.zipIdx) s
  have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
  have hroom : crossAddr < t.M.size := by unfold t; rw [size_sem]; unfold crossAddr; omega
  obtain ⟨eq,frame⟩ := patch_sem I t ht hroom
  have hj' : j < slots.length := by rw [slots_length]; exact hj
  let f := slots[j]
  have entry : slots[j]? = some f := List.getElem?_eq_getElem hj'
  have good := of_decide_eq_true (List.all_eq_true.mp slots_good _ (List.mem_of_getElem? entry))
  have hit : rd t.M (denseBase+j) = restoredValue I f.1 f.2 :=
    recoverList_hit I slots.zipIdx s hs (fits _ hz) unique_slots (f,j) (List.mem_zipIdx_iff_getElem?.mpr entry)
  dsimp only
  rw [recover,semXIR_seq]
  change rd (semXIR I patch t).M (denseBase+j) = toWord (ofLE (unpack p f).data.toList)
  by_cases h : j = 164
  · have hf := (cross_slot entry).mpr h
    subst j
    rw [eq,hit,hf]
    have low := restored_slot_bits c p L hp 54 2 (by decide)
    have high := restored_slot_bits c p L hp (8*6088) 5 (by decide)
    unfold I
    simp only [unpack,low,high,inflateWord,ite_eq_right (by decide : 2 ≠ (65:Nat)),
      ite_eq_right (by decide : 5 ≠ (65:Nat)),ofLE_putLE64]
    simp [toWord]
    rw [ofLE_putLE64]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add,BitVec.toNat_mul]
  · rw [frame _ (denseRegion_high _) (by unfold crossAddr; omega),hit,unpack,
      ite_eq_right (mt (cross_slot entry).mp h)]
    exact restored_slot_bits c p L hp f.1 f.2 good

end Packed674.Machine.Chain
