import ProjectedTapeWords
import Lvm6QLinkBridge

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.QLink

def projectNat (l a : Nat) : Nat :=
  if l = 3 then a / 2^trimShift * 2^trimShift else a

theorem projectLane_toNat (l : Nat) (a : Word) :
    (projectLane l a).toNat = projectNat l a.toNat := by
  by_cases h : l = 3 <;> simp [projectLane, projectNat, h, wordLabel_toNat]

theorem projected_digest_slice {d : Digest} {ws : List Word} {a b : Nat}
    (source : d.toList = wordsBytes ((ws.drop b).take 4))
    (ha : a+4 ≤ ws.length) (hb : b+4 ≤ ws.length)
    (eq : ∀ l < 4, lw ws (a+l) = projectNat l (lw ws (b+l))) :
    wordsBytes ((ws.drop a).take 4) = (trimDigest d).toList := by
  have sourceWords : packBytes d.toList = (ws.drop b).take 4 := by
    rw [source,packBytes_wordsBytes]
  have sliced : (ws.drop a).take 4 = packBytes (trimDigest d).toList := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,packBytes_digest_length]
      omega
    · intro k h1 h2
      have hk : k < 4 := lt_of_lt_of_le h1 (List.length_take_le _ _)
      have p := packed_trim_lane d k hk
      have p' := congrArg BitVec.toNat p
      rw [sourceWords, projectLane_toNat, lw_of_slice hk hb] at p'
      have value := eq k hk
      unfold lw at value
      rw [← lw_of_slice hk ha] at value
      have v := value.trans p'.symm
      rw [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2] at v
      exact BitVec.eq_of_toNat_eq v
  rw [sliced,wordsBytes_pack_digest]

end Multiproof.TruncatedMerkle
