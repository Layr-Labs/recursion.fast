-- Packed front layout (`ShortFront`) for compact Shape B (`P17B`, 3-level B1).
-- Compresses small-grind nonces in the 22,000-byte logical front down to 19,952 physical bytes
-- (2,494 words), keeping the 824-byte header, all 3 WHIR caps, and all 3 WHIR query nonces
-- uncompressed and 8-byte aligned on the physical proof tape.
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false

namespace Lvm6.CompactB

/-- Logical uncompressed front length (`22,000 B = 2,750` 8-byte words). -/
abbrev logicalFrontB : Nat := 22000

/-- Physical compressed front length (`19,952 B = 2,494` 8-byte words). -/
abbrev shortFrontBytes : Nat := 19952

/-- Number of 8-byte logical words in the Shape-B front (`22,000 / 8 = 2,750`). -/
abbrev denseWordsB : Nat := 2750

/-- Runs `(count, byteWidth)` for all 2,750 logical words of the Shape-B front.
The first 193 words (header + `pB` + `cap 0`), all 3 caps, and all 3 WHIR query nonces
have width 8 and start at 8-byte-aligned physical offsets. -/
def frontWidths : Array (Nat × Nat) := #[
  (193, 8), (1, 4), (2, 8), (14, 1), (50, 8), (1, 2), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1),
  (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1),
  (6, 8), (1, 1), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1),
  (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1),
  (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1),
  (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (128, 8), (19, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (8, 8), (21, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (6, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (16, 8), (2, 1), (88, 8), (1, 2),
  (88, 8), (1, 2), (1, 4), (4, 8), (1, 1), (12, 8), (2, 1), (8, 8), (1, 1), (24, 8), (2, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8), (2, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
  (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8), (1, 1), (1, 4), (8, 8), (1, 2), (8, 8), (1, 2),
  (8, 8), (1, 2), (8, 8), (1, 2), (8, 8), (1, 3), (14, 8), (1, 4), (11, 8), (1, 2), (8, 8), (1, 2),
  (8, 8), (1, 2), (8, 8), (1, 2), (8, 8), (1, 4), (14, 8), (1, 4), (11, 8), (1, 2), (8, 8), (1, 2),
  (8, 8), (1, 2), (8, 8), (1, 2), (8, 8), (1, 2), (527, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
  (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 3)
]

/-- Inflate one run of `count` words stored with `width` little-endian bytes each. -/
def expandRun (packed : ByteArray) (width : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | count + 1, offset, out =>
    let stop := offset + width
    let zeros : ByteArray := ⟨Array.replicate (8 - width) 0⟩
    expandRun packed width count stop (out ++ packed.extract offset stop ++ zeros)

/-- Inflate all runs in `frontWidths` sequentially from byte offset `0`. -/
def expandFields (packed : ByteArray) : List (Nat × Nat) → Nat → ByteArray → ByteArray × Nat
  | [], offset, front => (front, offset)
  | (count, width) :: fields, offset, front =>
    let stop := offset + count * width
    let front := if width = 8 then front ++ packed.extract offset stop
      else expandRun packed width count offset front
    expandFields packed fields stop front

/-- Static 8-byte zero padding buffer for single-buffer `copySlice` expansion. -/
def zeroPad8 : ByteArray := ⟨Array.replicate 8 0⟩

theorem copySlice_append_end (src dest : ByteArray) (srcOff len : Nat) (exact : Bool) :
    src.copySlice srcOff dest dest.size len exact = dest ++ src.extract srcOff (srcOff + len) := by
  rw [ByteArray.copySlice_eq_append]
  have h1 : dest.extract 0 dest.size = dest := ByteArray.extract_zero_size
  have h2 : dest.extract (dest.size + min len (src.data.size - srcOff)) dest.data.size = ByteArray.empty := by
    rw [ByteArray.extract_eq_empty_iff, ByteArray.size_data]
    omega
  rw [h1, h2, ByteArray.append_empty]

theorem zeroPad8_extract (k : Nat) (hk : k ≤ 8) :
    zeroPad8.extract 0 k = ⟨Array.replicate k 0⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simp [zeroPad8, ByteArray.data_extract, Array.size_replicate, hk]
  · intro i h1 h2
    simp [zeroPad8, ByteArray.data_extract, Array.getElem_replicate]

/-- Fast single-buffer `copySlice` inflation of one run of `count` words of width `width`. -/
def expandRunFast (packed : ByteArray) (width : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | count + 1, offset, out =>
    let out := packed.copySlice offset out out.size width false
    let out := zeroPad8.copySlice 0 out out.size (8 - width) false
    expandRunFast packed width count (offset + width) out

theorem expandRunFast_eq (packed : ByteArray) (width count offset : Nat) (out : ByteArray) :
    expandRunFast packed width count offset out = expandRun packed width count offset out := by
  induction count generalizing offset out with
  | zero => rfl
  | succ count ih =>
    unfold expandRunFast expandRun
    dsimp only
    rw [copySlice_append_end, copySlice_append_end, Nat.zero_add,
      zeroPad8_extract (8 - width) (Nat.sub_le 8 width)]
    exact ih (offset + width) _

/-- Fast array-indexed inflation of all `(count, width)` runs into a pre-allocated buffer. -/
def expandFieldsArr (packed : ByteArray) (fields : Array (Nat × Nat))
    (idx offset : Nat) (front : ByteArray) : ByteArray × Nat :=
  if h : idx < fields.size then
    let entry := fields[idx]
    let count := entry.1
    let width := entry.2
    let stop := offset + count * width
    let front := if width = 8 then
      packed.copySlice offset front front.size (count * 8) false
    else
      expandRunFast packed width count offset front
    expandFieldsArr packed fields (idx + 1) stop front
  else
    (front, offset)
termination_by fields.size - idx

theorem expandFieldsArr_eq (packed : ByteArray) (fields : Array (Nat × Nat)) :
    ∀ (idx offset : Nat) (front : ByteArray),
      expandFieldsArr packed fields idx offset front =
        expandFields packed (fields.toList.drop idx) offset front := by
  intro idx
  induction hrem : fields.size - idx generalizing idx with
  | zero =>
    intro offset front
    have hge : fields.size ≤ idx := by omega
    rw [expandFieldsArr, dite_eq_right (by omega), List.drop_of_length_le (by simpa using hge)]
    rfl
  | succ rem ih =>
    intro offset front
    have hlt : idx < fields.size := by omega
    have hltL : idx < fields.toList.length := by simpa using hlt
    rw [expandFieldsArr, dite_eq_left hlt, List.drop_eq_getElem_cons hltL]
    have hget : fields.toList[idx]'hltL = fields[idx]'hlt := rfl
    rw [hget]
    cases hpair : fields[idx]'hlt with
    | mk count width =>
      dsimp only
      rw [ih (idx + 1) (by omega), expandFields]
      by_cases hw : width = 8
      · subst hw
        rw [ite_eq_left rfl, ite_eq_left rfl, copySlice_append_end]
      · rw [ite_eq_right hw, ite_eq_right hw, expandRunFast_eq]

/-- Expand the compressed physical front prefix of `packed` into the 20,576-byte logical front. -/
def expandFront (packed : ByteArray) : Option ByteArray :=
  if packed.size < shortFrontBytes then none
  else
    let (front, offset) := expandFieldsArr packed frontWidths 0 0 (ByteArray.emptyWithCapacity logicalFrontB)
    if front.size = logicalFrontB ∧ offset = shortFrontBytes then some front else none

theorem expandFront_eq_spec (packed : ByteArray) :
    expandFront packed =
      if packed.size < shortFrontBytes then none
      else
        let (front, offset) := expandFields packed frontWidths.toList 0 ByteArray.empty
        if front.size = logicalFrontB ∧ offset = shortFrontBytes then some front else none := by
  unfold expandFront
  have h : expandFieldsArr packed frontWidths 0 0 (ByteArray.emptyWithCapacity logicalFrontB) =
      expandFields packed frontWidths.toList 0 ByteArray.empty := by
    rw [expandFieldsArr_eq, List.drop_zero]
    rfl
  rw [h]

/-- Inflate one `(physicalOffset, width)` slot to an 8-byte little-endian word. -/
def inflateWord (packed : ByteArray) (field : Nat × Nat) : ByteArray :=
  packed.extract field.1 (field.1 + field.2) ++ ⟨Array.replicate (8 - field.2) 0⟩

/-- Expand run-length `(count, width)` pairs into per-word `(physicalOffset, width)` slots. -/
def packedSlots : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (count, width) :: rest, off =>
    (List.range count).map (fun i => (off + i * width, width)) ++
      packedSlots rest (off + count * width)

/-- The 2,817 `(physicalOffset, width)` slots of the Shape-B front. -/
def frontSlots : List (Nat × Nat) := packedSlots frontWidths.toList 0

/-- Concatenate a list of byte arrays. -/
def concatBytes (parts : List ByteArray) : ByteArray :=
  parts.foldr ByteArray.append ByteArray.empty

def wordRun (off width count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => (off + i * width, width)

/-- Physical tape words `5 + physByte / 8` for the 3 Shape-B Merkle caps. -/
def capWBC : Nat → Nat
  | 0 => 194
  | 1 => 1835
  | _ => 1894

/-- Logical front word index of each Shape-B Merkle cap (`mapRawOff / 8`). -/
def capFrontWord : Nat → Nat
  | 0 => 189
  | 1 => 2071
  | _ => 2134

/-- Cap log-size `lvB` duplicated locally so `ShortFrontBDef` stays lightweight. -/
def capLvLocal : Nat → Nat
  | _ => 0

set_option maxRecDepth 24000 in
theorem frontSlots_length : frontSlots.length = denseWordsB := by
  decide +kernel

set_option maxRecDepth 24000 in
theorem frontSlots_valid :
    frontSlots.all (fun w => decide (1 ≤ w.2 ∧ w.2 ≤ 8 ∧ w.1 + w.2 ≤ shortFrontBytes)) = true := by
  decide +kernel

/-- Check that every cap word is uncompressed (width 8) at its exact 8-byte-aligned physical tape word. -/
def capsKeptB (i : Nat) : Bool :=
  (List.range (4 * 2 ^ capLvLocal i)).all fun k =>
    let s := frontSlots.getD (capFrontWord i + k) (0, 0)
    s.2 == 8 && s.1 == 8 * (capWBC i - 5 + k)

set_option maxRecDepth 24000 in
theorem caps_keptB : (List.range 3).all capsKeptB = true := by
  decide +kernel

set_option maxRecDepth 24000 in
/-- Check that the first 103 words (824-byte header) are uncompressed at physical bytes `0..824`. -/
theorem hdr_keptB : (List.range 103).all (fun k =>
    let s := frontSlots.getD k (0, 0)
    s.2 == 8 && s.1 == 8 * k) = true := by
  decide +kernel

theorem wordRun_cons (off width count : Nat) :
    wordRun off width (count + 1) = (off, width) :: wordRun (off + width) width count := by
  simp only [wordRun, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Nat.succ_mul, Nat.add_assoc]
  rw [Nat.add_comm (x * width) width]

theorem concatBytes_append (a b : List ByteArray) :
    concatBytes (a ++ b) = concatBytes a ++ concatBytes b := by
  induction a with
  | nil => simp [concatBytes]
  | cons x xs ih =>
    change x ++ concatBytes (xs ++ b) = (x ++ concatBytes xs) ++ concatBytes b
    rw [ih, ByteArray.append_assoc]

theorem expandRun_eq (packed : ByteArray) (width off count : Nat) (pref : ByteArray) :
    expandRun packed width count off pref =
      pref ++ concatBytes ((wordRun off width count).map (inflateWord packed)) := by
  induction count generalizing off pref with
  | zero => simp [expandRun, wordRun, concatBytes]
  | succ count ih =>
    rw [expandRun, ih, wordRun_cons, List.map_cons]
    simp [concatBytes, inflateWord, ByteArray.append_assoc]

theorem width8_eq (packed : ByteArray) (off count : Nat) :
    concatBytes ((wordRun off 8 count).map (inflateWord packed)) =
      packed.extract off (off + count * 8) := by
  induction count generalizing off with
  | zero => simp [wordRun, concatBytes]
  | succ count ih =>
    rw [wordRun_cons, List.map_cons]
    change inflateWord packed (off, 8) ++ concatBytes ((wordRun (off + 8) 8 count).map (inflateWord packed)) = _
    rw [ih]
    simp only [inflateWord, Nat.sub_self, Array.replicate_zero]
    rw [show (⟨#[]⟩ : ByteArray) = ByteArray.empty from rfl, ByteArray.append_empty,
      ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1
    omega

theorem expandFields_eq (packed : ByteArray) (fields : List (Nat × Nat)) (off : Nat) (pref : ByteArray) :
    (expandFields packed fields off pref).1 =
      pref ++ concatBytes ((packedSlots fields off).map (inflateWord packed)) := by
  induction fields generalizing off pref with
  | nil => simp [expandFields, packedSlots, concatBytes]
  | cons field fields ih =>
    obtain ⟨count, width⟩ := field
    rw [expandFields, ih, packedSlots, List.map_append, concatBytes_append]
    split
    · rename_i fixed
      subst width
      rw [show (List.range count).map (fun i => (off + i * 8, 8)) = wordRun off 8 count from rfl,
        width8_eq, ByteArray.append_assoc]
    · rw [expandRun_eq, ByteArray.append_assoc]
      rfl

theorem expandedFront_words {packed front : ByteArray} (h : expandFront packed = some front) :
    front = concatBytes (frontSlots.map (inflateWord packed)) := by
  rw [expandFront_eq_spec] at h
  split at h
  · cases h
  · generalize hres : expandFields packed frontWidths.toList 0 ByteArray.empty = res at h
    rcases res with ⟨f, off⟩
    dsimp only at h
    split at h
    · cases h
      have h1 : front = (expandFields packed frontWidths.toList 0 ByteArray.empty).1 := by
        rw [hres]
      rw [h1, expandFields_eq, ByteArray.empty_append]
      rfl
    · cases h

theorem expandFront_size {packed front : ByteArray} (h : expandFront packed = some front) :
    front.size = logicalFrontB ∧ shortFrontBytes ≤ packed.size := by
  rw [expandFront_eq_spec] at h
  split at h
  · cases h
  · rename_i hge
    generalize hres : expandFields packed frontWidths.toList 0 ByteArray.empty = res at h
    rcases res with ⟨f, off⟩
    dsimp only at h
    split at h
    · rename_i hok
      cases h
      exact ⟨hok.1, Nat.not_lt.mp hge⟩
    · cases h

theorem inflateWord_length (p : ByteArray) (f : Nat × Nat) (hw : f.2 ≤ 8) (fit : f.1 + f.2 ≤ p.size) :
    (inflateWord p f).size = 8 := by
  unfold inflateWord
  rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left fit]
  simp [ByteArray.size]
  omega

theorem extractInflated (p : ByteArray) (slots : List (Nat × Nat)) {j : Nat} (hj : j < slots.length)
    (hsize : ∀ f ∈ slots, (inflateWord p f).size = 8) :
    (concatBytes (slots.map (inflateWord p))).extract (8 * j) (8 * j + 8) = inflateWord p slots[j] := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons head tail ih =>
    have headSize := hsize head (List.mem_cons_self ..)
    change (inflateWord p head ++ concatBytes (tail.map (inflateWord p))).extract (8 * j) (8 * j + 8) = _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [← headSize, ByteArray.extract_append]
      simp
    | succ j =>
      rw [show 8 * (j + 1) = (inflateWord p head).size + 8 * j by omega,
        show (inflateWord p head).size + 8 * j + 8 =
          (inflateWord p head).size + (8 * j + 8) by omega, ByteArray.extract_append_size_add]
      exact ih (by simpa using hj) (fun f hf => hsize f (List.mem_cons_of_mem _ hf))

attribute [local irreducible] frontSlots expandFront

theorem expanded_read {p front : ByteArray} (h : expandFront p = some front) {j : Nat} (hj : j < denseWordsB) :
    ∃ f, frontSlots[j]? = some f ∧ front.extract (8 * j) (8 * j + 8) = inflateWord p f := by
  have ⟨_, hge⟩ := expandFront_size h
  have ix : j < frontSlots.length := by rwa [frontSlots_length]
  let slot := frontSlots[j]
  have record : frontSlots[j]? = some slot := List.getElem?_eq_getElem ix
  have each : ∀ f ∈ frontSlots, (inflateWord p f).size = 8 := by
    intro f hf
    have hF := of_decide_eq_true (List.all_eq_true.mp frontSlots_valid _ hf)
    exact inflateWord_length p f hF.2.1 (by omega)
  have e := extractInflated p frontSlots ix each
  rw [← expandedFront_words h] at e
  exact ⟨slot, record, e⟩

theorem capSlotB {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ capLvLocal i) :
    frontSlots[capFrontWord i + k]? = some (8 * (capWBC i - 5 + k), 8) := by
  have check := List.all_eq_true.mp caps_keptB i (List.mem_range.mpr hi)
  unfold capsKeptB at check
  have hit := List.all_eq_true.mp check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have hspan : capFrontWord i + 4 * 2 ^ capLvLocal i ≤ denseWordsB := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have bound : capFrontWord i + k < frontSlots.length := by
    rw [frontSlots_length]; omega
  have hgetD : frontSlots.getD (capFrontWord i + k) (0, 0) = frontSlots[capFrontWord i + k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some]
  rw [List.getElem?_eq_getElem bound]
  apply congrArg some
  apply Prod.ext
  · rw [← hgetD]; exact hit.2
  · rw [← hgetD]; exact hit.1

theorem hdrSlotB {k : Nat} (hk : k < 103) :
    frontSlots[k]? = some (8 * k, 8) := by
  have hit := List.all_eq_true.mp hdr_keptB k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have bound : k < frontSlots.length := by rw [frontSlots_length]; unfold denseWordsB; omega
  have hgetD : frontSlots.getD k (0, 0) = frontSlots[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some]
  rw [List.getElem?_eq_getElem bound]
  apply congrArg some
  apply Prod.ext
  · rw [← hgetD]; exact hit.2
  · rw [← hgetD]; exact hit.1

/-- The first 824 bytes (header) of the expanded front are identical to the physical proof's first 824 bytes. -/
theorem expandedFront_hdr824 {p front : ByteArray} (h : expandFront p = some front) :
    front.extract 0 824 = p.extract 0 824 := by
  have ⟨hfSz, hpGe⟩ := expandFront_size h
  have hfSz' : front.data.size = 22000 := hfSz
  have hpGe' : 19952 ≤ p.data.size := hpGe
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.data_extract, Array.size_extract, hfSz']
    omega
  · intro idx h1 h2
    have hidx : idx < 824 := by
      simp only [ByteArray.data_extract, Array.size_extract, hfSz'] at h1
      omega
    let w := idx / 8
    let b := idx % 8
    have hw : w < 103 := by omega
    have hb : b < 8 := Nat.mod_lt idx (by decide)
    obtain ⟨f, hslot, hword⟩ := expanded_read h (j := w) (by unfold denseWordsB; omega)
    have hfEq : f = (8 * w, 8) := Option.some.inj (hslot.symm.trans (hdrSlotB hw))
    subst hfEq
    simp only [inflateWord, Nat.sub_self, Array.replicate_zero] at hword
    rw [show (⟨#[]⟩ : ByteArray) = ByteArray.empty from rfl, ByteArray.append_empty] at hword
    have hget := congrArg (fun ba : ByteArray => ba.data[b]?) hword
    have hbF : b < (front.data.extract (8 * w) (8 * w + 8)).size := by
      rw [Array.size_extract, hfSz', Nat.min_eq_left (by omega : 8 * w + 8 ≤ 22000)]
      omega
    have hbP : b < (p.data.extract (8 * w) (8 * w + 8)).size := by
      rw [Array.size_extract, Nat.min_eq_left (by omega : 8 * w + 8 ≤ p.data.size)]
      omega
    have hidxEq : 8 * w + b = idx := by omega
    rw [ByteArray.data_extract, Array.getElem?_eq_getElem hbF, Array.getElem_extract,
        ByteArray.data_extract, Array.getElem?_eq_getElem hbP, Array.getElem_extract] at hget
    have hbyte : front.data[idx]'(by omega) = p.data[idx]'(by omega) := by
      have h' := Option.some.inj hget
      simpa only [hidxEq] using h'
    simp only [ByteArray.data_extract, Array.getElem_extract, Nat.zero_add]
    exact hbyte

end Lvm6.CompactB
