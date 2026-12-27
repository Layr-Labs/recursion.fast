import PackedExtChainBits
import PackedExtChainDense

section ScopePackedExtChainSlots



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 24000

abbrev Slot := Nat × Nat
def raw (start n : Nat) : List Slot :=
  (List.range n).map fun i => (64 * (start+i),64)

-- Slot 135 straddles the two nonce fragments. Recover its one low bit
-- with the other words and add the six high bits afterwards.
def nonce (bit n : Nat) : Slot :=
  if bit+n ≤ 48 then (8+bit,n)
  else if 48 ≤ bit then (8*4792+(bit-48),n) else (55,1)

def unpack (π : Proof) (s : Slot) : ByteArray :=
  if s = (55,1) then putLE64 (extractBitsNat π 55 1 + 2 * extractBitsNat π (8*4792) 6)
    else inflateWord π s

def bodySlots : List Slot → Nat → Nat → List Slot
  | [],_,_ => []
  | (tag,n)::tail,w,bit =>
    if tag = 0 then raw w n ++ bodySlots tail (w+n) bit
    else nonce bit n :: bodySlots tail w (bit+n)

def validBody : List Slot → Nat → Nat → Bool
  | [],w,bit => decide (w = 599 ∧ bit = 624)
  | (tag,n)::tail,w,bit =>
    if tag = 0 then decide (w+n ≤ 599) && validBody tail (w+n) bit
    else decide (n < 64 ∧ bit+n ≤ 624 ∧
      (bit+n ≤ 48 ∨ 48 ≤ bit ∨ bit = 47 ∧ n = 7) ∧ (bit = 47 → n = 7)) &&
      validBody tail w (bit+n)

def bodySpec := Front.unaryBody.toList
def headerSlots : List Slot := [(216173015878495315,65),(1,65),(131072,65)] ++ raw 1 102
/-- (start word,64,count) copies words. All other widths repeat a slot. -/
abbrev PieceSpec := Nat × Nat × Nat
def pieceSlots (s : PieceSpec) : List Slot :=
  if s.2.1 = 64 then raw s.1 s.2.2 else List.replicate s.2.2 (s.1,s.2.1)

def sparseSeed : List PieceSpec := [(608, 64, 4), (50176, 21, 1), (613, 64, 12)]
def cleanDisk : List PieceSpec := [(625, 64, 6), (50197, 8, 1), (632, 64, 20), (50205, 23, 1), (653, 64, 24), (50228, 23, 1), (678, 64, 26), (50251, 23, 1), (705, 64, 28), (50274, 22, 1), (734, 64, 12), (50296, 17, 1), (747, 64, 12), (50313, 30, 1), (760, 64, 24), (0, 65, 8), (792, 64, 24), (0, 65, 8), (824, 64, 24), (0, 65, 8), (856, 64, 24), (0, 65, 8), (888, 64, 24), (0, 65, 8), (920, 64, 24), (0, 65, 8), (952, 64, 24), (0, 65, 8), (984, 64, 24), (0, 65, 8), (1016, 64, 24), (0, 65, 8), (1048, 64, 24), (0, 65, 8), (1080, 64, 24), (0, 65, 8), (1112, 64, 24), (0, 65, 8), (1144, 64, 24), (0, 65, 8), (1176, 64, 24), (0, 65, 8), (1208, 64, 24), (0, 65, 8), (1240, 64, 24), (0, 65, 8), (50343, 11, 1), (1273, 64, 20), (50354, 18, 1), (1294, 64, 24), (50372, 18, 1), (1319, 64, 26), (50390, 18, 1), (1346, 64, 28), (50408, 17, 1), (1375, 64, 12), (50425, 11, 1), (1388, 64, 12), (50436, 30, 1), (1401, 64, 384), (50466, 11, 1), (1786, 64, 20), (50477, 12, 1), (1807, 64, 24), (50489, 12, 1), (1832, 64, 26), (50501, 13, 1), (1859, 64, 28), (50514, 12, 1), (1888, 64, 100)]
def sparseDisk : List PieceSpec := [(625, 64, 6), (50197, 8, 1), (632, 64, 20), (50205, 23, 1), (653, 64, 24), (50228, 23, 1), (678, 64, 26), (50251, 23, 1), (705, 64, 28), (50274, 22, 1), (734, 64, 12), (50296, 17, 1), (747, 64, 12), (50313, 30, 1), (760, 64, 24), (599, 64, 8), (792, 64, 24), (607, 64, 1), (784, 64, 5), (50552, 8, 1), (0, 65, 1), (824, 64, 24), (0, 65, 8), (856, 64, 24), (0, 65, 8), (888, 64, 24), (0, 65, 8), (920, 64, 24), (0, 65, 8), (952, 64, 24), (0, 65, 8), (984, 64, 24), (0, 65, 8), (1016, 64, 24), (0, 65, 8), (1048, 64, 24), (0, 65, 8), (1080, 64, 24), (0, 65, 8), (1112, 64, 24), (0, 65, 8), (1144, 64, 24), (0, 65, 8), (1176, 64, 24), (0, 65, 8), (1208, 64, 24), (0, 65, 8), (1240, 64, 24), (0, 65, 8), (50343, 11, 1), (1273, 64, 20), (50354, 18, 1), (1294, 64, 24), (50372, 18, 1), (1319, 64, 26), (50390, 18, 1), (1346, 64, 28), (50408, 17, 1), (1375, 64, 12), (50425, 11, 1), (1388, 64, 12), (50436, 30, 1), (1401, 64, 384), (50466, 11, 1), (1786, 64, 20), (50477, 12, 1), (1807, 64, 24), (50489, 12, 1), (1832, 64, 26), (50501, 13, 1), (1859, 64, 28), (50514, 12, 1), (1888, 64, 100)]

def slots := headerSlots ++ sparseSeed.flatMap pieceSlots ++ bodySlots bodySpec 103 0 ++
  sparseDisk.flatMap pieceSlots


theorem body_valid : validBody bodySpec 103 0 := by decide +kernel
theorem slots_length : slots.length = Dense.denseWordsB := by decide +kernel
theorem slots_good : slots.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel
theorem slots_split : slots[135]? = some (55,1) ∧
    (slots.take 135 ++ slots.drop 136).contains (55,1) = false := by decide +kernel

theorem nonce_eq (π : Proof) (hp : 4864 ≤ π.size)
    (bit width : Nat) (hw : width < 64) (fit : bit + width ≤ 624)
    (aligned : bit + width ≤ 48 ∨ 48 ≤ bit ∨ bit = 47 ∧ width = 7)
    (split : bit = 47 → width = 7) :
    unpack π (nonce bit width) = putLE64 (extractBitsU64 (stream π) bit width).toNat := by
  rw [extractBitsU64_toNat _ _ _ hw,extract_stream π hp _ _ (by omega) fit aligned]
  unfold nonce
  split
  next h =>
    have ne : (8+bit,width) ≠ (55,1) := by simp; omega
    simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
  next h =>
    split
    next h' =>
      have ne : (8*4792+(bit-48),width) ≠ (55,1) := by simp; omega
      simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
    next => simp [unpack]

theorem dataRun_eq (p : ByteArray) (wStart count : Nat) (h : 8 * (wStart + count) ≤ p.size) :
    concatBytes (((List.range count).map fun i => (64 * (wStart + i), 64)).map (inflateWord p)) =
      p.extract (8 * wStart) (8 * wStart + 8 * count) := by
  induction count generalizing wStart with
  | zero =>
    simp [concatBytes]
  | succ count ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons]
    have hmap : ((List.range count).map (· + 1)).map (fun i => (64 * (wStart + i), 64)) =
        (List.range count).map (fun i => (64 * (wStart + 1 + i), 64)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1; omega
    rw [hmap]
    change inflateWord p (64 * (wStart + 0), 64) ++
      concatBytes (((List.range count).map (fun i => (64 * (wStart + 1 + i), 64))).map (inflateWord p)) = _
    rw [Nat.add_zero, ih (wStart + 1) (by omega), inflateWord_aligned64 p wStart (by omega)]
    rw [show 8 * (wStart + 1) = 8 * wStart + 8 by omega, ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1; omega

theorem raw_eq (π : Proof) (w count : Nat) (h : 8*(w+count) ≤ π.size) :
    concatBytes ((raw w count).map (unpack π)) = π.extract (8*w) (8*w+8*count) := by
  rw [← dataRun_eq π w count h]
  apply congrArg concatBytes
  unfold raw
  apply List.map_congr_left
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact ite_eq_right (by simp)

def pieceBytes (π : Proof) (s : PieceSpec) : ByteArray :=
  if s.2.1 = 64 then π.extract (8*s.1) (8*s.1+8*s.2.2)
  else concatBytes ((pieceSlots s).map (unpack π))

def sparseBytes (π : Proof) (xs : List PieceSpec) :=
  concatBytes (xs.map (pieceBytes π))

def sparseFits (s : PieceSpec) := decide (s.2.1 = 64 → 8*(s.1+s.2.2) ≤ 15904)

theorem sparse_eq (π : Proof) (hp : 15904 ≤ π.size) (xs : List PieceSpec)
    (ok : xs.all sparseFits) :
    concatBytes ((xs.flatMap pieceSlots).map (unpack π)) = sparseBytes π xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.flatMap_cons,List.map_append,concatBytes_append,ih ok.2]
    change _ = pieceBytes π s ++ sparseBytes π xs
    congr 1
    unfold pieceBytes
    split
    next h =>
      rw [pieceSlots,if_pos h,raw_eq π _ _ ((of_decide_eq_true ok.1 h).trans hp)]
    next => rfl

theorem sparseSeed_eq (π : Proof) (hp : 15904 ≤ π.size) :
    concatBytes ((sparseSeed.flatMap pieceSlots).map (unpack π)) = sparseBytes π sparseSeed :=
  sparse_eq π hp sparseSeed (by decide +kernel)

theorem sparseDisk_eq (π : Proof) (hp : 15904 ≤ π.size) :
    concatBytes ((sparseDisk.flatMap pieceSlots).map (unpack π)) = sparseBytes π sparseDisk :=
  sparse_eq π hp sparseDisk (by decide +kernel)

theorem sparse_size (π : Proof) (xs : List Slot) :
    (concatBytes (xs.map (unpack π))).size = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (unpack π x ++ concatBytes (xs.map (unpack π))).size = _
    have hx : (unpack π x).size = 8 := by
      unfold unpack; split
      · rfl
      · apply inflateWord_size
    rw [ByteArray.size_append,hx,ih,List.length_cons]; omega

def sparseSpill (π : Proof) :=
  let moved := [4896,5048,5216,5416,5632,5864,5968,6072,10176,10344,10544,10760,
    10992,11096,11200,14280,14448,14648,14864,15096,17216]
  concatBytes (moved.map fun p => π.extract p (p+8)) ++ π.extract 6320 6336 ++
    concatBytes ((List.range 15).map fun i => π.extract (6528+256*i) (6592+256*i))

def sparseTail (π : Proof) :=
  π.extract 15904 17216 ++ unpack π (8*6272+350,34) ++ π.extract 17224 π.size ++ sparseSpill π

def sparseRestore (π : Proof) :=
  π.extract 0 4864 ++ sparseBytes π sparseSeed ++ sparseBytes π sparseDisk ++ sparseTail π

theorem sparse_sizes (π : Proof) (hp : 15904 ≤ π.size) :
    (π.extract 0 4864).size = 4864 ∧ (sparseBytes π sparseSeed).size = 136 ∧
    (sparseBytes π sparseDisk).size = 10904 := by
  rw [ByteArray.size_extract,← sparseSeed_eq π hp,← sparseDisk_eq π hp,sparse_size,sparse_size]
  exact ⟨by omega,by decide +kernel⟩

theorem sparse_seed (π : Proof) (hp : 15904 ≤ π.size) :
    (sparseRestore π).extract 4864 5000 = sparseBytes π sparseSeed := by
  obtain ⟨ha,hb,_⟩ := sparse_sizes π hp
  have hc : (π.extract 0 4864 ++ sparseBytes π sparseSeed).size = 5000 := by
    rw [ByteArray.size_append,ha,hb]
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,hc]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ hc.ge,
    ByteArray.extract_append_right_exact _ _ _ _ ha.le,ha]
  change (sparseBytes π sparseSeed).extract 0 136 = _
  rw [←hb,ByteArray.extract_zero_size]

theorem sparse_disk (π : Proof) (hp : 15904 ≤ π.size) :
    (sparseRestore π).extract 5000 15904 = sparseBytes π sparseDisk := by
  obtain ⟨ha,hb,hc⟩ := sparse_sizes π hp
  have hd : (π.extract 0 4864 ++ sparseBytes π sparseSeed).size = 5000 := by
    rw [ByteArray.size_append,ha,hb]
  have he : (π.extract 0 4864 ++ sparseBytes π sparseSeed ++ sparseBytes π sparseDisk).size = 15904 := by
    rw [ByteArray.size_append,hd,hc]
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ he.ge,
    ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (sparseBytes π sparseDisk).extract 0 10904 = _
  rw [←hc,ByteArray.extract_zero_size]

end Packed674.Machine.Chain

end ScopePackedExtChainSlots
