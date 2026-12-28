import PackedBundle0301

namespace Packed674.Layer
open RecursionFast Lvm.Bip Lvm6.Params17BS
open Lvm.FS (Bytes toQ)

-- Five-byte suffix parser from #674 BipartiteMerkle.
private theorem mchgHdr5Parts_toQ_append (pref : Bytes) (tag : UInt8) (nid : ℕ) (hn : nid < 2 ^ 32) :
    mchgHdr5Parts (toQ (pref ++ hdr5Bytes tag nid)) = some (tag, nid) := by
  unfold mchgHdr5Parts
  have hsz : (toQ (pref ++ hdr5Bytes tag nid)).size = pref.length + 5 := by simp
  have hdsz : (toQ (pref ++ hdr5Bytes tag nid)).data.size = pref.length + 5 := hsz
  rw [dite_eq_left (by omega)]
  have hget : ∀ k (hk : k < 5),
      (toQ (pref ++ hdr5Bytes tag nid)).data[pref.length + k]'(by omega) =
        (hdr5Bytes tag nid)[k]'(by simp [hdr5Bytes]; omega) := by
    intro k hk
    change (pref ++ hdr5Bytes tag nid)[pref.length + k]'(by simp; omega) = _
    rw [List.getElem_append_right (by omega)]
    simp
  have ho : (toQ (pref ++ hdr5Bytes tag nid)).data.size - 5 = pref.length := by omega
  dsimp only
  simp only [ho]
  have g0 := hget 0 (by omega)
  have g1 := hget 1 (by omega)
  have g2 := hget 2 (by omega)
  have g3 := hget 3 (by omega)
  have g4 := hget 4 (by omega)
  simp only [Nat.add_zero] at g0
  rw [g0, g1, g2, g3, g4]
  simp only [hdr5Bytes, u32LE, List.getElem_cons_zero, List.getElem_cons_succ, ofU32LE_u32LE hn]

def nodeTag (l : Layer) (i : Nat) : UInt8 :=
  ((if i ≥ l.count then 160 else 128) + mchgDropBits (l.width i)).toUInt8

theorem node_range (l : Layer) (i : Nat) (hi : i < 2*l.count) :
    l.idx * 2^29 + i < 2^32 := by
  cases l <;> simp [idx,count] at * <;> omega

theorem index_parts (l : Layer) (i : Nat) (hi : i < 2*l.count) (prefixBytes : ByteArray) :
    mchgHdr5Parts (prefixBytes ++ l.header i) = some (l.nodeTag i,l.idx * 2^29 + i) := by
  have eq : prefixBytes ++ l.header i =
      toQ (prefixBytes.data.toList ++ hdr5Bytes (l.nodeTag i) (l.idx * 2^29 + i)) := by
    apply ByteArray.ext
    simp [header,nodeTag,toQ]
  rw [eq]
  exact mchgHdr5Parts_toQ_append _ _ _ (node_range l i hi)

theorem width_1bit_cases (l : Layer) (i : Nat) :
    l.width i < 23 ∨ l.width i = 31 ∨ l.width i = 32 := by
  unfold width widthByRem; dsimp only; split_ifs <;> omega

theorem index_keys (l : Layer) (i : Nat) (hi : i < 2*l.count) (q : ByteArray) :
    mchgHdr5OfQuery (q ++ l.header i) = hdr5Word (l.nodeTag i) (l.idx * 2^29 + i) ∧
    mchgWidthOfQuery (q ++ l.header i) = l.width i := by
  simp only [mchgHdr5OfQuery, mchgWidthOfQuery, index_parts l i hi, true_and]
  have hw := width_1bit_cases l i
  have hcheck : (List.range 33).all (fun w =>
      !(decide (w < 23 ∨ w = 31 ∨ w = 32)) ||
        (let t1 := ((160 + mchgDropBits w).toUInt8).toNat
         let t0 := ((128 + mchgDropBits w).toUInt8).toNat
         decide (¬ (0xF0 ≤ t1 ∧ t1 ≤ 0xF5) ∧ ¬ (0xE0 ≤ t1 ∧ t1 ≤ 0xE5) ∧
           (0x80 ≤ t1 ∧ t1 < 0xC0) ∧ mchgBwOfDrop (t1 % 32) = w ∧
           ¬ (0xF0 ≤ t0 ∧ t0 ≤ 0xF5) ∧ ¬ (0xE0 ≤ t0 ∧ t0 ≤ 0xE5) ∧
           (0x80 ≤ t0 ∧ t0 < 0xC0) ∧ mchgBwOfDrop (t0 % 32) = w))) = true := by decide +kernel
  have hle : l.width i < 33 := by omega
  have h1 := List.all_eq_true.mp hcheck (l.width i) (List.mem_range.mpr hle)
  simp only [decide_eq_true hw, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  unfold nodeTag
  by_cases hc : i ≥ l.count
  · simp only [hc, ↓reduceIte, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, and_self]
  · simp only [hc, ↓reduceIte, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2, and_self]

theorem leaf_depth (l : Layer) (p : Nat) (hp : p < l.count) :
    (l.leaf p).log2 = if p < l.deep then l.height else l.height-1 := by
  have hpos := (leaf_range l p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [count] at hpos <;> omega)).mpr
  unfold leaf
  split <;> cases l <;> simp [deep,count,height] at * <;> omega

end Packed674.Layer
