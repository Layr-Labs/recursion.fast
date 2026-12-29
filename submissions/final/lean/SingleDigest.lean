import PrivateVerifier

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm6.CompactB
set_option autoImplicit false

def stripHeader (p : Proof) := p.extract 0 8 ++ p.extract 104 p.size

theorem digest_size (d : Digest) : (digestBytes d).size = 32 := d.size_toArray

theorem pieces (vk stmt : Digest) (p : Proof) (h : 8 ≤ p.size) :
    let q := unpackHeader vk stmt p
    q.size = p.size+96 ∧ q.extract 0 8 = p.extract 0 8 ∧
    q.extract 8 104 = digestBytes stmt ++ digestBytes zeroDigest ++ digestBytes vk ∧
    q.extract 104 q.size = p.extract 8 p.size := by
  let a := p.extract 0 8
  let b := digestBytes stmt ++ digestBytes zeroDigest ++ digestBytes vk
  let c := p.extract 8 p.size
  have ha : a.size = 8 := by simp [a,ByteArray.size_extract,Nat.min_eq_left h]
  have hb : b.size = 96 := by simp [b,ByteArray.size_append,digest_size]
  have hc : c.size = p.size-8 := by simp [c,ByteArray.size_extract]
  have hab : (a++b).size = 104 := by rw [ByteArray.size_append,ha,hb]
  have e : unpackHeader vk stmt p = a++b++c := by
    simp only [unpackHeader,a,b,c,ByteArray.append_assoc]
  dsimp only
  rw [e]
  refine ⟨by rw [ByteArray.size_append,hab,hc]; omega,?_,?_,?_⟩
  · rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ ha.ge,← ha,ByteArray.extract_zero_size]
    rw [ha]
  · rw [ByteArray.extract_append_left_exact _ _ _ _ hab.ge,
      ByteArray.extract_append_right_exact _ _ _ _ ha.le,ha]
    change b.extract 0 96 = b
    rw [← hb,ByteArray.extract_zero_size]
  · rw [ByteArray.extract_append_right_exact _ _ _ _ hab.le,@ByteArray.size_append (a++b) c,hab,
      Nat.sub_self,Nat.add_sub_cancel_left,ByteArray.extract_zero_size]

theorem roundtrip (vk stmt : Digest) (p : Proof) (h : 8 ≤ p.size) :
    stripHeader (unpackHeader vk stmt p) = p := by
  obtain ⟨_,a,_,c⟩ := pieces vk stmt p h
  rw [stripHeader,a,c,ByteArray.extract_append_extract,Nat.max_eq_right h,Nat.min_eq_left (by decide : 0 ≤ 8),ByteArray.extract_zero_size]

end Packed674.Columns14.Internal
