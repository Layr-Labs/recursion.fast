import PrivateAccepted

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast Lvm.Replay
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem read_bytes (a : ByteArray) (k : Nat) (room : k+32 ≤ a.size) :
    a.extract k (k+32) = digestBytes (digestAt a k) := by
  apply ByteArray.ext
  apply Array.ext
  · change (a.extract k (k+32)).size = (digestBytes _).size
    rw [digest_size,ByteArray.size_extract]; omega
  · intro i hi hj
    change i < (digestAt a k).toArray.size at hj
    rw [Vector.size_toArray] at hj
    simp only [ByteArray.data_extract,Array.getElem_extract,digestBytes,Vector.getElem_toArray,
      digestAt,Vector.getElem_ofFn,get!_bl,List.getD_eq_getElem?_getD,bl,Array.getElem?_toList,
      Array.getElem?_eq_getElem (show k+i < a.data.size from (show k+i < a.size by omega)),
      Option.getD_some]

def restoredHeader (vk : Digest) (pref : ByteArray) :=
  pref ++ digestBytes zeroDigest ++ digestBytes vk

theorem restore_header {vk c : Digest} {front : Proof} (sz : front.size = logicalSize)
    (h : matchesHeader vk c front = true) :
    front.extract 0 120 = restoredHeader vk ((front.extract 0 120).extract 0 56) := by
  let a := front.extract 0 120
  have n : a.size = 120 := by simp [a,ByteArray.size_extract,sz,logicalSize]
  simp only [matchesHeader,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨_,hz⟩,hk⟩ := h
  change a = a.extract 0 56 ++ digestBytes zeroDigest ++ digestBytes vk
  rw [← hz,← hk,← read_bytes a 56 (by omega),← read_bytes a 88 (by omega),
    ByteArray.extract_append_extract]
  change a = a.extract 0 88 ++ a.extract 88 120
  rw [ByteArray.extract_append_extract]
  change a = a.extract 0 120
  rw [← n,ByteArray.extract_zero_size]

theorem header_key {vk c : Digest} {front : Proof} (sz : front.size = logicalSize)
    (h : matchesHeader vk c front = true) : (headerView front).vk = vk := by
  let a := front.extract 0 120
  have n : (bl a).length = 120 := by change a.size = 120; simp [a,ByteArray.size_extract,sz,logicalSize]
  simp only [matchesHeader,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.2,headerView,hdrBytesB_eq]
  change rdD ((bl (a ++ ByteArray.mk (Array.replicate 720 0))).take 840) 88 = digestAt a 88
  rw [rdD_eq]
  apply Vector.ext
  intro i hi
  simp only [digestAt,Vector.getElem_ofFn,get!_bl,bl_mk,bl_append,List.getD_eq_getElem?_getD,
    List.getElem?_take,ite_eq_left (show 88+i<840 by omega),
    List.getElem?_append_left (show 88+i<(bl a).length by omega)]

end Packed674.Columns14.Internal
