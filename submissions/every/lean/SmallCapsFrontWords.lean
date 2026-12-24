import SmallCapsFrontMachine

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast

def inflateWord (packed : Proof) (field : Nat × Nat) : ByteArray :=
  if field.2 = 64 ∧ field.1 % 64 = 0 then
    packed.extract (field.1 / 8) (field.1 / 8 + 8)
  else
    u64ToLE (readBitU64 packed field.1 field.2)

def wordRun (off width : Nat) (count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => (off + i * width, width)

theorem wordRun_cons (off width count : Nat) :
    wordRun off width (count + 1) = (off, width) :: wordRun (off + width) width count := by
  simp only [wordRun, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Nat.succ_mul, Nat.add_assoc]
  rw [Nat.add_comm (x * width) width]

theorem concat_append (a b : List ByteArray) : concat (a ++ b) = concat a ++ concat b := by
  induction a with
  | nil => simp [concat]
  | cons x xs ih =>
    change x ++ concat (xs ++ b) = (x ++ concat xs) ++ concat b
    rw [ih, ByteArray.append_assoc]

theorem expandRun_eq (packed : Proof) (bw off count : Nat) (hb : bw ≠ 64) (pref : ByteArray) :
    expandRun packed bw count off pref =
      pref ++ concat ((wordRun off bw count).map (inflateWord packed)) := by
  induction count generalizing off pref with
  | zero => simp [expandRun, wordRun, concat]
  | succ count ih =>
    rw [expandRun, ih, wordRun_cons, List.map_cons]
    simp [concat, inflateWord, hb, ByteArray.append_assoc]

theorem width64_eq (packed : Proof) (dataOff count : Nat) (halign : dataOff % 8 = 0) :
    concat (((List.range count).map (fun i => (8 * (dataOff + i * 8), 64))).map (inflateWord packed)) =
      packed.extract dataOff (dataOff + count * 8) := by
  induction count generalizing dataOff with
  | zero => simp [concat]
  | succ count ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons]
    have hmod : 8 * dataOff % 64 = 0 := by omega
    have hdiv : 8 * dataOff / 8 = dataOff := by omega
    have h0 : inflateWord packed (8 * (dataOff + 0 * 8), 64) = packed.extract dataOff (dataOff + 8) := by
      simp [inflateWord, hmod, hdiv]
    have hrest :
        ((List.range count).map ((fun i => (8 * (dataOff + i * 8), 64)) ∘ Nat.succ)) =
          (List.range count).map (fun i => (8 * ((dataOff + 8) + i * 8), 64)) := by
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      congr 1
      omega
    change inflateWord packed (8 * (dataOff + 0 * 8), 64) ++
      concat (((List.range count).map ((fun i => (8 * (dataOff + i * 8), 64)) ∘ Nat.succ)).map (inflateWord packed)) = _
    rw [h0, hrest, ih (dataOff + 8) (by omega), ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1
    omega

theorem expandFields_eq (packed : Proof) (fields : List (Nat × Nat)) (dataOff bitOff : Nat)
    (halign : dataOff % 8 = 0) (pref : ByteArray) :
    (expandFields packed fields dataOff bitOff pref).1 =
      pref ++ concat ((packedSlots fields dataOff bitOff).map (inflateWord packed)) := by
  induction fields generalizing dataOff bitOff pref with
  | nil => simp [expandFields, packedSlots, concat]
  | cons field fields ih =>
    obtain ⟨count, bw⟩ := field
    rw [expandFields, packedSlots]
    by_cases hw : bw = 64
    · rw [if_pos hw, if_pos hw, ih (dataOff + count * 8) bitOff (by omega), List.map_append, concat_append]
      rw [width64_eq packed dataOff count halign, ByteArray.append_assoc]
    · rw [if_neg hw, if_neg hw, ih dataOff (bitOff + count * bw) halign, List.map_append, concat_append]
      rw [show (List.range count).map (fun i => (bitOff + i * bw, bw)) = wordRun bitOff bw count from rfl,
        expandRun_eq packed bw bitOff count hw, ByteArray.append_assoc]

theorem expandedFront_words {packed front : Proof} (h : expandFront packed = some front) :
    front = concat (frontSlots.map (inflateWord packed)) := by
  unfold expandFront at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · have same := Option.some.inj h
      rw [← same]
      change (expandFields packed frontWidths.toList 0 (8 * dataFrontBytes) ByteArray.empty).1 =
        concat (frontSlots.map (inflateWord packed))
      rw [expandFields_eq packed frontWidths.toList 0 (8 * dataFrontBytes) (by decide), ByteArray.empty_append]
      rfl
    · contradiction

end Multiproof.SmallCaps
