import Lvm6QLink

namespace Multiproof.Geometry

/-- Index of a path slot in a trace that finishes one path at a time. -/
def rowIndex (width row slot : Nat) : Nat := row * width + slot

/-- Index of the same path slot in a trace that finishes one layer at a time. -/
def layerIndex (count row slot : Nat) : Nat := slot * count + row

def toLayers (count width index : Nat) : Nat :=
  layerIndex count (index / width) (index % width)

def toRows (count width index : Nat) : Nat :=
  rowIndex width (index % count) (index / count)

theorem toLayers_at (count : Nat) {width row slot : Nat} (h : slot < width) :
    toLayers count width (rowIndex width row slot) = layerIndex count row slot := by
  have hw : 0 < width := by omega
  simp [toLayers, rowIndex, layerIndex, Nat.mul_comm row width, Nat.mul_add_div hw,
    Nat.add_mod, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem toRows_at (width : Nat) {count row slot : Nat} (h : row < count) :
    toRows count width (layerIndex count row slot) = rowIndex width row slot := by
  have hc : 0 < count := by omega
  simp [toRows, rowIndex, layerIndex, Nat.mul_comm slot count, Nat.mul_add_div hc,
    Nat.add_mod, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem toRows_toLayers {count width index : Nat} (h : index < count * width) :
    toRows count width (toLayers count width index) = index := by
  have hw : 0 < width := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  unfold toLayers
  rw [toRows_at width ((Nat.div_lt_iff_lt_mul hw).2 h), rowIndex, Nat.div_add_mod']

theorem toLayers_toRows {count width index : Nat} (h : index < width * count) :
    toLayers count width (toRows count width index) = index := by
  have hc : 0 < count := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  unfold toRows
  rw [toLayers_at count ((Nat.div_lt_iff_lt_mul hc).2 h), layerIndex, Nat.div_add_mod']

/-- The start of a trace record in 64-bit stream words. Each record has five
words of framing. A row query uses `rowWords` words and a node query uses eight. -/
def layerWord (count rowWords row slot : Nat) : Nat :=
  if slot = 0 then row * (5 + rowWords)
  else count * (5 + rowWords) + ((slot - 1) * count + row) * 13

theorem layerWord_leaf (count rowWords row : Nat) :
    layerWord count rowWords row 0 = row * (5 + rowWords) := rfl

theorem layerWord_node (count rowWords row depth : Nat) :
    layerWord count rowWords row (depth + 1) =
      count * (5 + rowWords) + depth * count * 13 + row * 13 := by
  simp [layerWord]; ring

theorem blocks_words_eq (count rowWords depth : Nat) :
    count * (5 + rowWords) + count * depth * 13 = count * (5 + rowWords + depth * 13) := by
  ring

end Multiproof.Geometry
