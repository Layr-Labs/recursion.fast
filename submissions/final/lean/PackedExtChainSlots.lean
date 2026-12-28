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

-- Slot 164 straddles the two nonce fragments. Recover its two low bits
-- with the other words and add the five high bits afterwards.
def nonce (bit n : Nat) : Slot :=
  if bit+n ≤ 48 then (8+bit,n)
  else if 48 ≤ bit then (8*5672+(bit-48),n) else (54,2)

def unpack (π : Proof) (s : Slot) : ByteArray :=
  if s = (54,2) then putLE64 (extractBitsNat π 54 2 + 4 * extractBitsNat π (8*5672) 5)
    else inflateWord π s

def bodySlots : List Slot → Nat → Nat → List Slot
  | [],_,_ => []
  | (tag,n)::tail,w,bit =>
    if tag = 0 then raw w n ++ bodySlots tail (w+n) bit
    else nonce bit n :: bodySlots tail w (bit+n)

def validBody : List Slot → Nat → Nat → Bool
  | [],w,bit => decide (w = 709 ∧ bit = 1024)
  | (tag,n)::tail,w,bit =>
    if tag = 0 then decide (w+n ≤ 709) && validBody tail (w+n) bit
    else decide (n < 64 ∧ bit+n ≤ 1072 ∧
      (bit+n ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ n = 7) ∧ (bit = 46 → n = 7)) &&
      validBody tail w (bit+n)

def bodySpec := Front.unaryBody.toList
def headerSlots : List Slot := [(216173015878495315,65),(1,65),(131072,65)] ++ raw 1 102
/-- (start word,64,count) copies words. All other widths repeat a slot. -/
abbrev PieceSpec := Nat × Nat × Nat
def pieceSlots (s : PieceSpec) : List Slot :=
  if s.2.1 = 64 then raw s.1 s.2.2 else List.replicate s.2.2 (s.1,s.2.1)

def sparseSeed : List PieceSpec := [(725, 64, 4), (57536, 21, 1), (730, 64, 12)]
def sparseDisk : List PieceSpec := [(742, 64, 6), (57557, 10, 1), (749, 64, 20), (57567, 21, 1), (770, 64, 24), (57588, 21, 1), (795, 64, 26), (57609, 22, 1), (822, 64, 28), (57631, 22, 1), (851, 64, 12), (57653, 15, 1), (864, 64, 12), (57668, 35, 1), (877, 64, 22), (0, 65, 10), (909, 64, 22), (0, 65, 10), (941, 64, 22), (0, 65, 10), (973, 64, 22), (0, 65, 10), (1005, 64, 22), (0, 65, 10), (1037, 64, 22), (0, 65, 10), (1069, 64, 22), (0, 65, 10), (1101, 64, 22), (0, 65, 10), (1133, 64, 22), (0, 65, 10), (1165, 64, 22), (0, 65, 10), (1197, 64, 22), (0, 65, 10), (1229, 64, 22), (0, 65, 10), (1261, 64, 22), (0, 65, 10), (1293, 64, 22), (0, 65, 10), (1325, 64, 22), (0, 65, 10), (1357, 64, 22), (0, 65, 10), (1389, 64, 22), (0, 65, 10), (57703, 12, 1), (1422, 64, 20), (57715, 15, 1), (1443, 64, 24), (57730, 15, 1), (1468, 64, 26), (57745, 16, 1), (1495, 64, 28), (57761, 16, 1), (1524, 64, 12), (57777, 11, 1), (1537, 64, 12), (57788, 37, 1), (1550, 64, 352), (57825, 12, 1), (1903, 64, 20), (57837, 12, 1), (1924, 64, 24), (57849, 12, 1), (1949, 64, 26), (57861, 12, 1), (1976, 64, 28), (57873, 13, 1), (2005, 64, 100)]

def slots := headerSlots ++ sparseSeed.flatMap pieceSlots ++ bodySlots bodySpec 103 0 ++
  sparseDisk.flatMap pieceSlots

theorem body_valid : validBody bodySpec 103 0 := by decide +kernel
theorem slots_length : slots.length = Dense.denseWordsB := by decide +kernel
theorem slots_good : slots.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel
theorem slots_split : slots[164]? = some (54,2) ∧
    (slots.take 164 ++ slots.drop 165).contains (54,2) = false := by decide +kernel

theorem nonce_eq (π : Proof) (hp : 5800 ≤ π.size)
    (bit width : Nat) (hw : width < 64) (fit : bit + width ≤ 1072)
    (aligned : bit + width ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ width = 7)
    (split : bit = 46 → width = 7) :
    unpack π (nonce bit width) = putLE64 (extractBitsU64 (stream π) bit width).toNat := by
  rw [extractBitsU64_toNat _ _ _ hw,extract_stream π hp _ _ (by omega) fit aligned]
  unfold nonce
  split
  next h =>
    have ne : (8+bit,width) ≠ (54,2) := by simp; omega
    simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
  next h =>
    split
    next h' =>
      have ne : (8*5672+(bit-48),width) ≠ (54,2) := by simp; omega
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

def sparseFits (s : PieceSpec) := decide (s.2.1 = 64 → 8*(s.1+s.2.2) ≤ 16840)

theorem sparse_eq (π : Proof) (hp : 16840 ≤ π.size) (xs : List PieceSpec)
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

theorem sparseSeed_eq (π : Proof) (hp : 16840 ≤ π.size) :
    concatBytes ((sparseSeed.flatMap pieceSlots).map (unpack π)) = sparseBytes π sparseSeed :=
  sparse_eq π hp sparseSeed (by decide +kernel)

theorem sparseDisk_eq (π : Proof) (hp : 16840 ≤ π.size) :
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
  let moved := [5832,5984,6152,6352,6568,6800,6904,7008,11368,11536,11736,11952,
    12184,12288,12392,15216,15384,15584,15800,16032,18152]
  concatBytes (moved.map fun p => π.extract p (p+8)) ++ π.extract 7240 7272 ++
    concatBytes ((List.range 16).map fun i => π.extract (7448+256*i) (7528+256*i))

def sparseTail (π : Proof) :=
  π.extract 16840 18152 ++ unpack π (8*7192+350,34) ++ π.extract 18160 π.size ++ sparseSpill π

def sparseRestore (π : Proof) :=
  π.extract 0 5800 ++ sparseBytes π sparseSeed ++ sparseBytes π sparseDisk ++ sparseTail π

theorem sparse_sizes (π : Proof) (hp : 16840 ≤ π.size) :
    (π.extract 0 5800).size = 5800 ∧ (sparseBytes π sparseSeed).size = 136 ∧
    (sparseBytes π sparseDisk).size = 10904 := by
  rw [ByteArray.size_extract,← sparseSeed_eq π hp,← sparseDisk_eq π hp,sparse_size,sparse_size]
  exact ⟨by omega,by decide +kernel⟩

theorem sparse_seed (π : Proof) (hp : 16840 ≤ π.size) :
    (sparseRestore π).extract 5800 5936 = sparseBytes π sparseSeed := by
  obtain ⟨ha,hb,_⟩ := sparse_sizes π hp
  have hc : (π.extract 0 5800 ++ sparseBytes π sparseSeed).size = 5936 := by
    rw [ByteArray.size_append,ha,hb]
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,hc]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ hc.ge,
    ByteArray.extract_append_right_exact _ _ _ _ ha.le,ha]
  change (sparseBytes π sparseSeed).extract 0 136 = _
  rw [←hb,ByteArray.extract_zero_size]

theorem sparse_disk (π : Proof) (hp : 16840 ≤ π.size) :
    (sparseRestore π).extract 5936 16840 = sparseBytes π sparseDisk := by
  obtain ⟨ha,hb,hc⟩ := sparse_sizes π hp
  have hd : (π.extract 0 5800 ++ sparseBytes π sparseSeed).size = 5936 := by
    rw [ByteArray.size_append,ha,hb]
  have he : (π.extract 0 5800 ++ sparseBytes π sparseSeed ++ sparseBytes π sparseDisk).size = 16840 := by
    rw [ByteArray.size_append,hd,hc]
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ he.ge,
    ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (sparseBytes π sparseDisk).extract 0 10904 = _
  rw [←hc,ByteArray.extract_zero_size]

end Packed674.Machine.Chain

end ScopePackedExtChainSlots
