import PackedBundle0338

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

attribute [local irreducible] slots

def recover : XIR := .seq (recoverList slots.zipIdx) patch

/-- Shared recovery proof for a packed front. The only cross-word patch
    joins the two low bits of slot 164 with five bits of the nonce stream. -/
structure Plan where
  fields : List Slot
  count : Nat
  word : Nat
  len : fields.length = count
  room : count ≤ 2236
  bound : 64*word + 5 ≤ 8*shortFrontBytes
  good : fields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) = true
  split : fields[164]? = some (54,2) ∧ (fields.take 164 ++ fields.drop 165).contains (54,2) = false

namespace Plan
variable (p : Plan)

def code := XIR.seq (recoverList p.fields.zipIdx) (patchAt p.word)

def read (π : Proof) (s : Slot) : ByteArray :=
  if s = (54,2) then putLE64 (extractBitsNat π 54 2 + 4 * extractBitsNat π (64*p.word) 5)
    else inflateWord π s

theorem resources : WF p.code ∧ NoLoopT p.code ∧ hasOut p.code = false ∧
    sizeIR p.code ≤ 30*p.count+82 ∧ ∀ t, cost p.code t ≤ 41*p.count+82 := by
  obtain ⟨w,n,o,s,c⟩ := patchAt_static p.word
  unfold code
  refine ⟨⟨prefix_fold_wf _,w⟩,⟨noLoop_recoverList _,n⟩,?_,?_,?_⟩
  · simp [hasOut,hasOut_recoverList,o]
  · have h := size_recoverList_le p.fields.zipIdx
    rw [List.length_zipIdx,p.len] at h
    simp only [sizeIR]; omega
  · intro t
    have h := cost_recoverList p.fields.zipIdx t
    rw [List.length_zipIdx,p.len] at h
    have := c t
    simp only [cost]; omega

theorem fits (size : Nat) (h : denseBase + p.count ≤ size) :
    ∀ e ∈ p.fields.zipIdx, SlotFits size e := by
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have valid := of_decide_eq_true (List.all_eq_true.mp p.good _ (List.mem_of_getElem? he))
  rw [p.len] at hi
  unfold SlotFits
  have := p.room
  unfold denseBase shortFrontBytes at *
  rcases valid with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> exact ⟨by omega, by omega, by omega⟩

theorem unique_slots : (p.fields.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem cross_slot {j : Nat} {s : Slot} (he : p.fields[j]? = some s) : s = (54,2) ↔ j = 164 := by
  have hj := (List.getElem?_eq_some_iff.mp he).1
  constructor
  · intro h
    subst s
    by_contra hn
    have m : (54,2) ∈ p.fields.take 164 ++ p.fields.drop 165 := by
      rw [List.mem_append]
      by_cases hj' : j < 164
      · left; apply List.mem_of_getElem? (i := j)
        rwa [List.getElem?_take_of_lt hj']
      · right; apply List.mem_of_getElem? (i := j-165)
        rwa [List.getElem?_drop,Nat.add_sub_of_le (by omega)]
    have hit := List.contains_iff_mem.mpr m
    rw [p.split.2] at hit
    contradiction
  · rintro rfl
    exact Option.some.inj (he.symm.trans p.split.1)

theorem read_word (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + p.count ≤ s.M.size)
    {j : Nat} (hj : j < p.count) :
    let v := semXIR (extractorInput c π L).toArray p.code s
    rd v.M (denseBase+j) = toWord (ofLE (p.read π (p.fields[j]'(by rw [p.len]; exact hj))).data.toList) := by
  let I := (extractorInput c π L).toArray
  let t := semXIR I (recoverList p.fields.zipIdx) s
  have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
  have enough : 164 < p.count := by rw [← p.len]; exact (List.getElem?_eq_some_iff.mp p.split.1).1
  have hroom : crossAddr < t.M.size := by unfold t; rw [size_sem]; unfold crossAddr; omega
  obtain ⟨eq,frame⟩ := patchAt_sem p.word (by have := p.bound; unfold shortFrontBytes at this; omega) I t ht hroom
  have hj' : j < p.fields.length := by rw [p.len]; exact hj
  let f := p.fields[j]
  have entry : p.fields[j]? = some f := List.getElem?_eq_getElem hj'
  have good := of_decide_eq_true (List.all_eq_true.mp p.good _ (List.mem_of_getElem? entry))
  have hit : rd t.M (denseBase+j) = restoredValue I f.1 f.2 :=
    recoverList_hit I p.fields.zipIdx s hs (p.fits _ hz) p.unique_slots (f,j) (List.mem_zipIdx_iff_getElem?.mpr entry)
  dsimp only
  rw [code,semXIR_seq]
  change rd (semXIR I (patchAt p.word) t).M (denseBase+j) = toWord (ofLE (p.read π f).data.toList)
  by_cases h : j = 164
  · have hf := (p.cross_slot entry).mpr h
    subst j
    rw [eq,hit,hf]
    have low := restored_slot_bits c π L hp 54 2 (by decide)
    have high := restored_slot_bits c π L hp (64*p.word) 5 (Or.inr ⟨by decide,p.bound⟩)
    unfold I
    simp only [read,low,high,inflateWord,ite_eq_right (by decide : 2 ≠ (65:Nat)),
      ite_eq_right (by decide : 5 ≠ (65:Nat)),ofLE_putLE64]
    simp [toWord]
    rw [ofLE_putLE64]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add,BitVec.toNat_mul]
  · rw [frame _ (denseRegion_high _) (by unfold crossAddr; omega),hit,read,
      ite_eq_right (mt (p.cross_slot entry).mp h)]
    exact restored_slot_bits c π L hp f.1 f.2 good

end Plan

def plan : Plan := ⟨slots,2236,709,slots_length,le_rfl,by decide,slots_good,slots_split⟩

theorem recover_static : WF recover ∧ NoLoopT recover ∧ hasOut recover = false ∧
    sizeIR recover ≤ 72500 ∧ ∀ t, cost recover t ≤ 99000 := by
  obtain ⟨a,b,c,d,e⟩ := plan.resources
  exact ⟨a,b,c,d.trans (by decide),fun t => (e t).trans (by decide)⟩

theorem fits (size : Nat) (h : denseBase + 2236 ≤ size) :
    ∀ e ∈ slots.zipIdx, SlotFits size e := plan.fits size h

theorem unpack_size (p : Proof) (s : Slot) : (unpack p s).size = 8 := by
  unfold unpack
  split
  · rfl
  · apply inflateWord_size
theorem extract_slots (read : Slot → ByteArray) (size : ∀ s, (read s).size = 8) (slots : List (Nat × Nat)) {j : Nat} (hj : j < slots.length) :
    (concatBytes (slots.map (read))).extract (8 * j) (8 * j + 8) = read slots[j] := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons head tail ih =>
    have headSize : (read head).size = 8 := size head
    change (read head ++ concatBytes (tail.map (read))).extract (8 * j) (8 * j + 8) = _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [← headSize, ByteArray.extract_append]
      simp
    | succ j =>
      rw [show 8 * (j + 1) = (read head).size + 8 * j by omega,
        show (read head).size + 8 * j + 8 =
          (read head).size + (8 * j + 8) by omega, ByteArray.extract_append_size_add]
      exact ih (by simpa using hj)

theorem extract_unpacked (p : ByteArray) (slots : List (Nat × Nat)) {j : Nat} (hj : j < slots.length) :
    (concatBytes (slots.map (unpack p))).extract (8 * j) (8 * j + 8) = unpack p slots[j] :=
  extract_slots (unpack p) (unpack_size p) slots hj

theorem recover_word (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2236 ≤ s.M.size)
    {j : Nat} (hj : j < 2236) :
    let v := semXIR (extractorInput c p L).toArray recover s
    rd v.M (denseBase+j) = toWord (ofLE (unpack p (slots[j]'(by rw [slots_length]; exact hj))).data.toList) := by
  exact plan.read_word c p L s hp hs hz hj

end Packed674.Machine.Chain
