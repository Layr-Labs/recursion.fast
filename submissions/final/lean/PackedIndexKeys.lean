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
  ((if i ≥ l.count then 224 else 240) + (32 - l.width i)).toUInt8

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

theorem index_keys (l : Layer) (i : Nat) (hi : i < 2*l.count) (q : ByteArray) :
    mchgHdr5OfQuery (q ++ l.header i) = hdr5Word (l.nodeTag i) (l.idx * 2^29 + i) ∧
    mchgWidthOfQuery (q ++ l.header i) = l.width i := by
  rw [mchgHdr5OfQuery,mchgWidthOfQuery,index_parts l i hi]
  refine ⟨rfl,?_⟩
  have hw : l.width i = 29 ∨ l.width i = 30 ∨ l.width i = 31 ∨ l.width i = 32 := by
    unfold width; dsimp only; split_ifs <;> simp
  dsimp only
  unfold nodeTag
  split <;> rcases hw with h | h | h | h <;> rw [h] <;> decide

theorem leaf_depth (l : Layer) (p : Nat) (hp : p < l.count) :
    (l.leaf p).log2 = if p < l.deep then l.height else l.height-1 := by
  have hpos := (leaf_range l p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [count] at hpos <;> omega)).mpr
  unfold leaf
  split <;> cases l <;> simp [deep,count,height] at * <;> omega

end Packed674.Layer
