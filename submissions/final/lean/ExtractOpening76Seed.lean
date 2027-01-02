import ExtractOpening76Read
import PublicRecover76
import PublicTips76Step
import PublicView76
import PublicLoad76
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
def seedWords (c : Digest) (p : Proof) : ByteArray :=
  seed true c (tail59 p) ++ ByteArray.mk #[0]
theorem seedWords_size (c : Digest) (p : Proof) (len : 19638 ≤ p.size) :
    (seedWords c p).size = 128 := by
  change (PublicSeedWords.header ++ digestBytes c ++ tail59 p ++ ByteArray.mk #[0]).size = _
  rw [ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,tail_size len,
    show (digestBytes c).size = 32 from c.size_toArray,show PublicSeedWords.header.size = 36 by decide]
  rfl
theorem suffix_size (c : Digest) (p : Proof) (len : 19638 ≤ p.size) (r : PrefixData) :
    (PublicChain.header c p r).size = 192 := by
  change (seedWords c p ++ _root_.Trial.bytes 32 r.left[6]! ++ _root_.Trial.bytes 32 r.right[3]!).size = _
  rw [ByteArray.size_append,ByteArray.size_append,seedWords_size c p len,bytes_size,bytes_size]
private theorem seed_tail (H W j : Nat) (hh : H < 256^68) (hw : W < 256^59)
    (hj : 0 < j) (lim : j < 8) :
    (H + 256^68 * W) / 2^(64*(8+j)) % 2^64 = W / 2^(bit j) % 2^(width j) := by
  interval_cases j <;> norm_num [bit,width] <;> omega
theorem wire_limb (c : Digest) (p : Proof) (len : 19638 ≤ p.size)
    (j : Nat) (hj : 0 < j) (lim : j < 8) :
    (packBytes (seedWords c p).data.toList).getD (8+j) 0 =
      toWord (_root_.Trial.number (tail59 p) / 2^(bit j) % 2^(width j)) := by
  have n := tail_size len
  have a : width j ≤ 64 := by unfold width; split_ifs <;> omega
  have b : _root_.Trial.number (tail59 p) / 2^(bit j) % 2^(width j) < 2^64 :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) a)
  apply BitVec.eq_of_toNat_eq
  rw [pack_at _ _ (by rw [seedWords_size c p len]; omega),toNat_toWord b,number_le]
  let front := PublicSeedWords.header ++ digestBytes c
  have f : front.size = 68 := by
    unfold front
    rw [ByteArray.size_append,
      show (digestBytes c).size = 32 from c.size_toArray,
      show PublicSeedWords.header.size = 36 by decide]
  have lt (u : Proof) : ofLE u.data.toList < 256^u.size := by simpa using ofLE_lt u.data.toList
  have eq : seedWords c p = front ++ tail59 p ++ ByteArray.mk #[0] := rfl
  have pad : ofLE (ByteArray.mk #[0]).data.toList = 0 := rfl
  rw [eq,ByteArray.data_append,Array.toList_append,ofLE_concat,pad,mul_zero,add_zero,
    ByteArray.data_append,Array.toList_append,ofLE_concat,Array.length_toList,ByteArray.size_data,f]
  exact seed_tail _ _ _ (by rw [← f]; exact lt front) (by rw [← n]; exact lt _) hj lim
def Filled (p : Proof) (s : St) :=
  ∀ i < 16, rd s.M (slot i) =
    toWord (_root_.Trial.number (tail59 p) / 2^(bit i) % 2^(width i))
theorem Filled.start {p : Proof} {s : St} (h : Filled p s) (second : Bool) (j : Nat) (hi : j < 4) :
    let pair := _root_.Trial.unpack 20 20 (_root_.Trial.number (tail59 p))
    let x := if second then pair.2 else pair.1
    rd s.M ((if second then denseBase+2052 else denseBase+2048)+j) =
      (packBytes (_root_.Trial.bytes 32 x).data.toList).getD j 0 := by
  let i := if second then 4+j else j
  have hi' : i < 8 := by unfold i; split <;> omega
  have pos : slot (8+i) = (if second then denseBase+2052 else denseBase+2048)+j := by
    unfold slot i; split_ifs <;> omega
  dsimp only
  rw [← pos,h _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hw : width (8+i) ≤ 64 := by unfold width startBits; split_ifs <;> omega
  rw [toNat_toWord ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hw))]
  have e := unpack_limb (_root_.Trial.number (tail59 p)) j hi second
  dsimp only at e
  rw [bit,width,ite_eq_right (by omega : ¬8+i < 8),ite_eq_right (by omega : ¬8+i < 8), Nat.add_sub_cancel_left]
  exact e.symm
theorem recovered_chains {p : Proof} {c : Digest} {L : Log} {r : PrefixData}
    (h : recoverPrefix true c p L = some r) :
    let pair := _root_.Trial.unpack 20 20 (_root_.Trial.number (tail59 p))
    ∃ xs ys, follow L 6 pair.1 = some xs ∧ follow L 3 pair.2 = some ys ∧
      r.left = xs.toArray ∧ r.right = ys.toArray := by
  unfold recoverPrefix at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,x,hx,y,hy,_,_,_,_,eq⟩ := h
  cases eq
  exact ⟨x,y,hx,hy,rfl,rfl⟩
end Packed674.Columns14.PublicPrefix
