import SmallCapsVerify
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false

namespace Multiproof.SmallCaps
open RecursionFast

def Restored (front raw : Proof) (opened : List ByteArray) : Prop :=
  front.size = frontBytes ∧ opened.map ByteArray.size = [73200, 37440, 28768] ∧
    raw = weave front opened.toArray

theorem restored_contents {front raw : Proof} {opened : List ByteArray}
    (hr : Restored front raw opened) : ∃ a b c : ByteArray,
      opened = [a,b,c] ∧ a.size = 73200 ∧ b.size = 37440 ∧ c.size = 28768 ∧
      raw = front.extract 0 60064 ++ a ++ front.extract 60064 60576 ++ b ++
        front.extract 60576 69216 ++ c ++ front.extract 69216 frontBytes := by
  obtain ⟨_, sizes, bytes⟩ := hr
  rcases opened with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals simp at sizes
  exact ⟨a,b,c,rfl,sizes.1,sizes.2.1,sizes.2.2,by simpa [weave] using bytes⟩

theorem front_slice_size (front : Proof) (size : front.size = frontBytes)
    {i j : Nat} (h : j ≤ frontBytes) : (front.extract i j).size = j - i := by
  rw [ByteArray.size_extract, size, Nat.min_eq_left h]

theorem restored_size {front raw : Proof} {opened : List ByteArray} (hr : Restored front raw opened) :
    raw.size = rawBytes := by
  obtain ⟨a,b,c,_,ha,hb,hc,he⟩ := restored_contents hr
  rw [he]
  simp only [ByteArray.size_append, front_slice_size front hr.1 (by decide : 60064 ≤ frontBytes),
    front_slice_size front hr.1 (by decide : 60576 ≤ frontBytes),
    front_slice_size front hr.1 (by decide : 69216 ≤ frontBytes), front_slice_size front hr.1 le_rfl,
    ha, hb, hc]
  decide

theorem extract_middle (head piece tail : ByteArray) (off len : Nat) (h : off + len ≤ piece.size) :
    ((head ++ piece) ++ tail).extract (head.size + off) (head.size + off + len) =
      piece.extract off (off + len) := by
  rw [ByteArray.append_assoc, Nat.add_assoc, ByteArray.extract_append_size_add, ByteArray.extract_append]
  have hlo : off ≤ piece.size := by omega
  rw [Nat.sub_eq_zero_of_le hlo, Nat.sub_eq_zero_of_le h]
  simp

def chunks (front : ByteArray) (opened : List ByteArray) : List ByteArray :=
  [front.extract 0 60064, opened.getD 0 ByteArray.empty, front.extract 60064 60576,
   opened.getD 1 ByteArray.empty, front.extract 60576 69216, opened.getD 2 ByteArray.empty,
   front.extract 69216 frontBytes]

def concat (parts : List ByteArray) : ByteArray := parts.foldr ByteArray.append ByteArray.empty

theorem concat_extract (parts : List ByteArray) {index off len : Nat} (hi : index < parts.length)
    (fits : off + len ≤ parts[index].size) :
    let base := ((parts.take index).map ByteArray.size).sum
    (concat parts).extract (base + off) (base + off + len) = parts[index].extract off (off+len) := by
  induction parts generalizing index with
  | nil => simp at hi
  | cons p ps ih =>
    cases index with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getElem_cons_zero] at fits ⊢
      change (p ++ concat ps).extract off (off + len) = p.extract off (off+len)
      rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le (by omega : off ≤ p.size), Nat.sub_eq_zero_of_le fits]
      simp
    | succ index =>
      have h := ih (index := index) (by simpa using hi) (by simpa using fits)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      change (p ++ concat ps).extract _ _ = _
      rw [Nat.add_assoc p.size, Nat.add_assoc p.size, ByteArray.extract_append_size_add]
      exact h

theorem restored_chunks {front raw : Proof} {opened : List ByteArray} (hr : Restored front raw opened) :
    raw = concat (chunks front opened) ∧
    (chunks front opened).map ByteArray.size = [60064,73200,512,37440,8640,28768,360] := by
  obtain ⟨a,b,c,eq,ha,hb,hc,h⟩ := restored_contents hr
  subst opened
  refine ⟨?_, ?_⟩
  · rw [h]
    simp [concat, chunks, ByteArray.append_assoc]
  · simp only [chunks, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
      front_slice_size front hr.1 (by decide : 60064 ≤ frontBytes),
      front_slice_size front hr.1 (by decide : 60576 ≤ frontBytes),
      front_slice_size front hr.1 (by decide : 69216 ≤ frontBytes),
      front_slice_size front hr.1 le_rfl, ha, hb, hc]
    decide

theorem restored_extract {front raw : Proof} {opened : List ByteArray} (hr : Restored front raw opened)
    {i off len : Nat} (hi : i < 7)
    (hfit : off + len ≤ ([60064,73200,512,37440,8640,28768,360] : List Nat).getD i 0) :
    let base := (([60064,73200,512,37440,8640,28768,360] : List Nat).take i).sum
    raw.extract (base + off) (base + off + len) =
      ((chunks front opened).getD i ByteArray.empty).extract off (off + len) := by
  obtain ⟨hrw, hlen⟩ := restored_chunks hr
  have fitsIndex : i < (chunks front opened).length := by
    simpa [chunks] using hi
  have lenEq : ([60064,73200,512,37440,8640,28768,360] : List Nat).getD i 0 =
      ((chunks front opened)[i]'fitsIndex).size := by
    rw [← hlen, List.getD_eq_getElem _ _ (by simpa using fitsIndex), List.getElem_map]
  have fits : off + len ≤ ((chunks front opened)[i]'fitsIndex).size := lenEq ▸ hfit
  have ex := concat_extract (chunks front opened) fitsIndex fits
  have bEq := congrArg (fun ls : List Nat => (ls.take i).sum) hlen
  rw [← List.map_take] at bEq
  rw [hrw, List.getD_eq_getElem _ _ fitsIndex, ← bEq]
  exact ex

/-- Each raw interval sourced from the proof prefix has a packed offset. -/
def fieldSites : List (Nat × Nat × Nat × Nat) :=
  [(0,0,60064,0), (2,133264,133776,60064),
   (4,171216,179856,60576), (6,208624,rawBytes,69216)]

theorem field_restored_at {front raw : Proof} {opened : List ByteArray} (hr : Restored front raw opened)
    {i start stop dest off len : Nat} (mem : (i,start,stop,dest) ∈ fieldSites)
    (lo : start ≤ off) (hi : off + len ≤ stop) :
    raw.extract off (off+len) = front.extract (dest + off - start) (dest + off - start + len) := by
  simp only [fieldSites, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at mem
  rcases mem with h | h | h | h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    have ex := restored_extract hr (i := 0) (off := off - 0) (len := len) (by decide)
      (by norm_num [List.getD_cons_succ, List.getD_cons_zero, rawBytes] at hi ⊢; omega)
    simp only [chunks, List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons,
      List.take_zero, List.sum_cons, List.sum_nil, Nat.reduceAdd] at ex
    rw [ByteArray.extract_extract] at ex
    try simp only [rawBytes, frontBytes] at hi ex ⊢
    have eqoff : 0 + (off - 0) = off := Nat.add_sub_of_le lo
    have eqstart : 0 + (off - 0) = 0 + off - 0 := by clear * - lo; omega
    have eqend : 0 + (off - 0 + len) = 0 + off - 0 + len := by clear * - lo; omega
    rw [Nat.min_eq_left (by clear * - lo hi; omega)] at ex
    simpa only [eqoff, eqstart, eqend, Nat.zero_add, Nat.sub_zero] using ex
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    have ex := restored_extract hr (i := 2) (off := off - 133264) (len := len) (by decide)
      (by norm_num [List.getD_cons_succ, List.getD_cons_zero, rawBytes] at hi ⊢; omega)
    simp only [chunks, List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons,
      List.take_zero, List.sum_cons, List.sum_nil, Nat.reduceAdd] at ex
    rw [ByteArray.extract_extract] at ex
    try simp only [rawBytes, frontBytes] at hi ex ⊢
    have eqoff : 133264 + (off - 133264) = off := Nat.add_sub_of_le lo
    have eqstart : 60064 + (off - 133264) = 60064 + off - 133264 := by clear * - lo; omega
    have eqend : 60064 + (off - 133264 + len) = 60064 + off - 133264 + len := by clear * - lo; omega
    rw [Nat.min_eq_left (by clear * - lo hi; omega)] at ex
    simpa only [eqoff, eqstart, eqend, Nat.zero_add, Nat.sub_zero] using ex
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    have ex := restored_extract hr (i := 4) (off := off - 171216) (len := len) (by decide)
      (by norm_num [List.getD_cons_succ, List.getD_cons_zero, rawBytes] at hi ⊢; omega)
    simp only [chunks, List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons,
      List.take_zero, List.sum_cons, List.sum_nil, Nat.reduceAdd] at ex
    rw [ByteArray.extract_extract] at ex
    try simp only [rawBytes, frontBytes] at hi ex ⊢
    have eqoff : 171216 + (off - 171216) = off := Nat.add_sub_of_le lo
    have eqstart : 60576 + (off - 171216) = 60576 + off - 171216 := by clear * - lo; omega
    have eqend : 60576 + (off - 171216 + len) = 60576 + off - 171216 + len := by clear * - lo; omega
    rw [Nat.min_eq_left (by clear * - lo hi; omega)] at ex
    simpa only [eqoff, eqstart, eqend, Nat.zero_add, Nat.sub_zero] using ex
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    have ex := restored_extract hr (i := 6) (off := off - 208624) (len := len) (by decide)
      (by norm_num [List.getD_cons_succ, List.getD_cons_zero, rawBytes] at hi ⊢; omega)
    simp only [chunks, List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons,
      List.take_zero, List.sum_cons, List.sum_nil, Nat.reduceAdd] at ex
    rw [ByteArray.extract_extract] at ex
    try simp only [rawBytes, frontBytes] at hi ex ⊢
    have eqoff : 208624 + (off - 208624) = off := Nat.add_sub_of_le lo
    have eqstart : 69216 + (off - 208624) = 69216 + off - 208624 := by clear * - lo; omega
    have eqend : 69216 + (off - 208624 + len) = 69216 + off - 208624 + len := by clear * - lo; omega
    rw [Nat.min_eq_left (by clear * - lo hi; omega)] at ex
    simpa only [eqoff, eqstart, eqend, Nat.zero_add, Nat.sub_zero] using ex
theorem field_restored {front raw : Proof} {opened : List ByteArray} (hr : Restored front raw opened)
    {off len : Nat} {bytes : ByteArray} (h : readField front off len = some bytes) :
    bytes = raw.extract off (off+len) ∧ off+len ≤ raw.size := by
  unfold readField at h
  dsimp only at h
  let regions := [(0, 60064, 0), (133264, 133776, 60064), (171216, 179856, 60576), (208624, rawBytes, 69216)]
  let check := fun (r : Nat × Nat × Nat) => r.1 ≤ off && off+len ≤ r.2.1
  cases hf : regions.find? check with
  | none =>
    change (regions.find? check).bind _ = _ at h
    rw [hf] at h
    contradiction
  | some region =>
    change (regions.find? check).bind _ = _ at h
    rw [hf] at h
    obtain ⟨start,stop,dest⟩ := region
    have inList := List.mem_of_find?_eq_some hf
    have bounds := List.find?_some hf
    change (decide (start ≤ off) && decide (off+len ≤ stop)) = true at bounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    have site : ∃ i, (i,start,stop,dest) ∈ fieldSites := by
      simp only [regions, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at inList
      rcases inList with eq | eq | eq | eq
      · exact ⟨0, by simp [fieldSites,eq.1,eq.2.1,eq.2.2]⟩
      · exact ⟨2, by simp [fieldSites,eq.1,eq.2.1,eq.2.2]⟩
      · exact ⟨4, by simp [fieldSites,eq.1,eq.2.1,eq.2.2]⟩
      · exact ⟨6, by simp [fieldSites,eq.1,eq.2.1,eq.2.2]⟩
    obtain ⟨i, hs⟩ := site
    have stopFit : stop ≤ rawBytes := by
      simp only [fieldSites, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hs
      rcases hs with q | q | q | q <;> rw [q.2.2.1] <;> decide
    refine ⟨?_, by rw [restored_size hr]; omega⟩
    change (if dest + off - start + len ≤ front.size then
      some (front.extract (dest+off-start) (dest+off-start+len)) else none) = _ at h
    split at h
    · cases h
      exact (field_restored_at hr hs bounds.1 bounds.2).symm
    · contradiction

theorem payload_restored {front raw : Proof} {opened : List ByteArray} (hr : Restored front raw opened)
    (i : Nat) {f : Frame} (hf : frames[i]? = some f)
    {out : ByteArray} (ho : opened[i]? = some out) :
    raw.extract f.start (f.start+out.size) = out ∧ f.start+out.size ≤ raw.size := by
  have idx : i < 3 := by
    by_contra! bad
    rw [Array.getElem?_eq_none_iff.mpr (by change 3 ≤ i; exact bad)] at hf
    contradiction
  obtain ⟨a,b,c,eq,ha,hb,hc,he⟩ := restored_contents hr
  subst opened
  interval_cases i
  all_goals
    change some (_ : Frame) = some f at hf
    cases hf
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ho
    subst out
    rw [restored_size hr]
    refine ⟨?_, by simp [frames, rawBytes, ha, hb, hc]⟩
  · have hx := restored_extract hr (i := 1) (off := 0) (len := 73200) (by decide) (by decide)
    have full : a.extract 0 73200 = a := by rw [← ha, ByteArray.extract_zero_size]
    simpa [chunks, frames, ha, full, rawBytes] using hx
  · have hx := restored_extract hr (i := 3) (off := 0) (len := 37440) (by decide) (by decide)
    have full : b.extract 0 37440 = b := by rw [← hb, ByteArray.extract_zero_size]
    simpa [chunks, frames, hb, full, rawBytes] using hx
  · have hx := restored_extract hr (i := 5) (off := 0) (len := 28768) (by decide) (by decide)
    have full : c.extract 0 28768 = c := by rw [← hc, ByteArray.extract_zero_size]
    simpa [chunks, frames, hc, full, rawBytes] using hx

end Multiproof.SmallCaps
