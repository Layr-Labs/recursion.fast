-- Byte and word facts of `unpackB`: the cleared front, the carried bytes, and the packed words.
import CompactBPVerify
import CompactBCert

set_option autoImplicit false

namespace Lvm6.CompactB

attribute [local irreducible] hiBytesBP slotsBP

open RecursionFast

theorem set0_getD (f : ByteArray) (k i : Nat) :
    (f.set! k 0).data.toList.getD i 0 = if i = k then 0 else f.data.toList.getD i 0 := by
  simp only [ByteArray.set!, List.getD_eq_getElem?_getD, Array.set!_eq_setIfInBounds]
  by_cases hik : i = k
  · subst hik
    simp only [ite_true, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_set]
    split <;> (try split) <;> simp_all
  · simp [Array.toList_setIfInBounds, List.getElem?_set, Ne.symm hik, hik]

theorem foldl_set0_getD : ∀ (l : List Nat) (f : ByteArray) (i : Nat),
    (l.foldl (fun a k => a.set! k 0) f).data.toList.getD i 0 =
      if i ∈ l then 0 else f.data.toList.getD i 0
  | [], f, i => by simp
  | k :: l, f, i => by
    rw [List.foldl_cons, foldl_set0_getD l, set0_getD]
    by_cases h1 : i ∈ l
    · simp [h1]
    · by_cases h2 : i = k
      · simp [h2]
      · simp [h1, h2]

theorem foldl_set0_size : ∀ (l : List Nat) (f : ByteArray),
    (l.foldl (fun a k => a.set! k 0) f).size = f.size
  | [], f => rfl
  | k :: l, f => by
    rw [List.foldl_cons, foldl_set0_size l]
    simp only [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem clearBP_size (f : ByteArray) : (clearBP f).size = f.size := by
  rw [clearBP, foldl_set0_size]

theorem clearBP_getD (f : ByteArray) (i : Nat) :
    (clearBP f).data.toList.getD i 0 = if i ∈ hiBytesBP then 0 else f.data.toList.getD i 0 := by
  rw [clearBP, foldl_set0_getD]

/-- The width of front word `a`: its slot's, or `8` (no slot). -/
def wOfBP (a : Nat) : Nat :=
  match slotsBP.find? (fun s => s.1 = 8 * a) with
  | some s => s.2
  | none => 8

set_option maxRecDepth 20000 in
theorem slotsBP_ok : slotsBP.all (fun s => s.1 % 8 == 0 && 1 ≤ s.2 && s.2 ≤ 8 && s.1 + 8 ≤ frontBytes) = true := by
  unfold slotsBP frontBytes; decide

set_option maxRecDepth 20000 in
theorem slotsBP_chain : List.IsChain (· < ·) (slotsBP.map Prod.fst) := by
  unfold slotsBP; decide

theorem slotsBP_inj {s t : Nat × Nat} (hs : s ∈ slotsBP) (ht : t ∈ slotsBP) (h : s.1 = t.1) : s = t := by
  have hp : (slotsBP.map Prod.fst).Pairwise (· < ·) := List.isChain_iff_pairwise.mp slotsBP_chain
  have hn : (slotsBP.map Prod.fst).Nodup := hp.nodup
  exact List.inj_on_of_nodup_map hn hs ht h

theorem slot_facts {s : Nat × Nat} (hs : s ∈ slotsBP) : s.1 % 8 = 0 ∧ 1 ≤ s.2 ∧ s.2 ≤ 8 ∧ s.1 + 8 ≤ frontBytes := by
  have := List.all_eq_true.mp slotsBP_ok s hs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem wOfBP_le (a : Nat) : wOfBP a ≤ 8 := by
  unfold wOfBP
  split
  · rename_i s hs
    exact (slot_facts (List.mem_of_find?_eq_some hs)).2.2.1
  · exact le_refl _

theorem mem_hiBytesBP {a j : Nat} (hj : j < 8) : 8 * a + j ∈ hiBytesBP ↔ wOfBP a ≤ j := by
  unfold hiBytesBP
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨s, hs, t, ht, he⟩
    obtain ⟨h8, h1, h2, -⟩ := slot_facts hs
    have hsa : s.1 = 8 * a := by omega
    unfold wOfBP
    split
    · rename_i s' hs'
      have hm := List.mem_of_find?_eq_some hs'
      have hk := List.find?_some hs'
      simp only [decide_eq_true_eq] at hk
      rw [slotsBP_inj hm hs (by rw [hk, hsa])]
      omega
    · rename_i hn
      have := List.find?_eq_none.mp hn s hs
      simp only [decide_eq_true_eq] at this
      exact absurd hsa this
  · intro hw
    unfold wOfBP at hw
    split at hw
    · rename_i s hs
      have hm := List.mem_of_find?_eq_some hs
      have hk := List.find?_some hs
      simp only [decide_eq_true_eq] at hk
      exact ⟨s, hm, j - s.2, by omega, by omega⟩
    · omega

theorem ofLE_zeros : ∀ (l : List UInt8), (∀ j, l.getD j 0 = 0) → ofLE l = 0
  | [], _ => rfl
  | b :: l, h => by
    have h0 := h 0
    simp only [List.getD_cons_zero] at h0
    have ih := ofLE_zeros l (fun j => by have := h (j + 1); simpa using this)
    simp only [ofLE, List.foldr_cons] at ih ⊢
    rw [ih, h0]; rfl

theorem mod_step (b X w : Nat) (hb : b < 256) :
    (b + 256 * X) % 256 ^ (w + 1) = b + 256 * (X % 256 ^ w) := by
  have hX := Nat.div_add_mod X (256 ^ w)
  have hpos : 0 < 256 ^ w := Nat.pow_pos (by norm_num : 0 < 256)
  have hr := Nat.mod_lt X hpos
  rw [pow_succ]
  conv_lhs => rw [← hX]
  rw [show b + 256 * (256 ^ w * (X / 256 ^ w) + X % 256 ^ w) =
      (b + 256 * (X % 256 ^ w)) + (256 ^ w * 256) * (X / 256 ^ w) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have : 256 * (X % 256 ^ w) + 256 ≤ 256 * 256 ^ w := by
    have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hr); linarith
  linarith

theorem ofLE_mask : ∀ (l l' : List UInt8) (w : Nat), l'.length = l.length →
    (∀ j, l'.getD j 0 = if w ≤ j then 0 else l.getD j 0) → ofLE l' = ofLE l % 256 ^ w
  | [], l', w, hl, _ => by
    have : l' = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this; rfl
  | b :: l, l', 0, hl, h => by
    rw [ofLE_zeros l' (fun j => by rw [h j, if_pos (Nat.zero_le _)]), pow_zero, Nat.mod_one]
  | b :: l, [], w + 1, hl, _ => by simp at hl
  | b :: l, b' :: l', w + 1, hl, h => by
    have h0 := h 0
    simp only [List.getD_cons_zero, if_neg (show ¬ (w + 1 ≤ 0) by omega)] at h0
    have ih := ofLE_mask l l' w (by simpa using hl) (fun j => by
      have := h (j + 1)
      simp only [List.getD_cons_succ] at this
      rw [this]; congr 1; exact propext (by omega))
    simp only [ofLE, List.foldr_cons] at ih ⊢
    rw [ih, h0, mod_step _ _ _ (UInt8.toNat_lt _)]

/-- The mask of front word `a`: its low `wOfBP a` bytes. -/
def maskBP (a : Nat) : Word := toWord (2 ^ (8 * wOfBP a) - 1)

theorem toWord_mod_mask (n w : Nat) (hw : w ≤ 8) :
    toWord (n % 256 ^ w) = toWord n &&& toWord (2 ^ (8 * w) - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h256 : (256 : Nat) ^ w = 2 ^ (8 * w) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [toWord, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 2 ^ (8 * w) - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, h256,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 * w ≤ 64))]

set_option maxRecDepth 100000 in
theorem hiBytesBP_length : hiBytesBP.length = carryB := by
  unfold hiBytesBP slotsBP carryB; decide

theorem carriedBP_size (f : ByteArray) : (carriedBP f).size = carryB := by
  simp only [carriedBP, ByteArray.size, List.size_toArray, List.length_map, hiBytesBP_length]

theorem unpackB_size {π : Proof} (hπ : π.size = pzBP) : (unpackB π).size = pzBC := by
  simp only [unpackB, ByteArray.size_append, clearBP_size, ByteArray.size_extract, carriedBP_size, hπ]
  unfold pzBP pzBC frontBytes payloadBytes carryB; norm_num

theorem unpackB_getD {π : Proof} (hπ : π.size = pzBP) {i : Nat} (hi : i < frontBytes) :
    (unpackB π).data.toList.getD i 0 = if i ∈ hiBytesBP then 0 else π.data.toList.getD i 0 := by
  have h1 : (clearBP (π.extract 0 frontBytes)).size = frontBytes := by
    rw [clearBP_size, ByteArray.size_extract, hπ]; unfold pzBP frontBytes; norm_num
  simp only [unpackB, ByteArray.data_append, Array.toList_append]
  rw [List.append_assoc, List.getD_append _ _ _ _ (by
    rw [Array.length_toList]; change i < (clearBP _).size; rw [h1]; exact hi), clearBP_getD]
  split
  · rfl
  · simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      List.getD_eq_getElem?_getD, List.drop_zero, List.getElem?_take]
    simp [Nat.sub_zero, hi]

theorem take8_getD (l : List UInt8) (k j : Nat) :
    ((l.drop k).take 8).getD j 0 = if j < 8 then l.getD (k + j) 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  split <;> simp

theorem unpackB_word {π : Proof} (hπ : π.size = pzBP) {a : Nat} (ha : 8 * a + 8 ≤ frontBytes) :
    (packBytes (unpackB π).data.toList).getD a 0 = (packBytes π.data.toList).getD a 0 &&& maskBP a := by
  have hU := unpackB_size hπ
  have hl1 : 8 * a < (unpackB π).data.toList.length := by
    rw [Array.length_toList]; change 8 * a < (unpackB π).size; rw [hU]; unfold pzBC frontBytes payloadBytes at *; omega
  have hl2 : 8 * a < π.data.toList.length := by
    rw [Array.length_toList]; change 8 * a < π.size; rw [hπ]; unfold pzBP frontBytes at *; omega
  rw [Lvm.X.packBytes_getDX, Lvm.X.packBytes_getDX, if_pos hl1, if_pos hl2, maskBP,
    ← toWord_mod_mask _ _ (wOfBP_le a)]
  congr 1
  apply ofLE_mask
  · simp only [List.length_take, List.length_drop, Array.length_toList]
    change min 8 ((unpackB π).size - 8 * a) = min 8 (π.size - 8 * a)
    rw [hU, hπ]; unfold pzBC pzBP frontBytes payloadBytes at *; omega
  · intro j
    rw [take8_getD, take8_getD]
    by_cases hj : j < 8
    · rw [if_pos hj, if_pos hj, unpackB_getD hπ (i := 8 * a + j) (by omega)]
      simp only [mem_hiBytesBP hj]
    · rw [if_neg hj, if_neg hj, if_pos (by have := wOfBP_le a; omega)]

theorem tape_unpackB {π : Proof} (hπ : π.size = pzBP) (c : Digest) (L : Log) {a : Nat}
    (ha : 8 * a + 8 ≤ frontBytes) :
    (extractorInput c (unpackB π) L).toArray.getD (5 + a) 0 =
      (extractorInput c π L).toArray.getD (5 + a) 0 &&& maskBP a := by
  have hU := unpackB_size hπ
  have e : ∀ (l : List Word) (i : Nat), l.toArray.getD i 0 = l.getD i 0 := fun l i => by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [e, e,
    Lvm.X.tape_getD_proof c (unpackB π) L (by rw [hU]; unfold pzBC frontBytes payloadBytes at *; omega),
    Lvm.X.tape_getD_proof c π L (by rw [hπ]; unfold pzBP frontBytes at *; omega),
    ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
  exact unpackB_word hπ ha

end Lvm6.CompactB
