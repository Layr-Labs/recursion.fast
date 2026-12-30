import JointXLift

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

theorem len (r : Bool) {π : Proof} (h : π.size = 225256) :
    (Front.component r π).size = Front.length r := by
  rw [Front.component,ByteArray.size_extract,h]
  have := Front.fits r
  omega

theorem aligned (r : Bool) : Front.length r = 8 * (Front.length r / 8) := by
  cases r <;> decide

theorem tape_len (c : Digest) (π : Proof) (L : Log) :
    (extractorInput c π L).length = 5 + (π.size+7)/8 + (logWords L).length := by
  rw [tape_eq,List.length_append,List.length_append,tape_len5,packBytes_length,
    ← WitnessSending.size_eq_length]

theorem tape_delta (r : Bool) (c : Digest) {π : Proof} (L : Log) (h : π.size = 225256) :
    (extractorInput c (Front.component r π) L).length + delta r =
    (extractorInput c π L).length := by
  rw [tape_len,tape_len,len r h,h]
  have eq : 5 + (Front.length r + 7) / 8 + delta r = 5 + (225256+7)/8 := by
    cases r <;> decide
  omega

theorem tape_prefix (c : Digest) (π : Proof) (L : Log) (i : Nat) (hi : i < 4) :
    (extractorInput c π L).getD i 0 = (packBytes c.toList).getD i 0 := by
  rw [tape_eq, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by
    rw [packBytes_digest_length]; exact hi)]

theorem tape_log (c : Digest) (π : Proof) (L : Log) (i : Nat) (hi : 5 + (π.size+7)/8 ≤ i) :
    (extractorInput c π L).getD i 0 = (logWords L).getD (i - (5 + (π.size+7)/8)) 0 := by
  have n : ((packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList).length =
       5 + (π.size+7)/8 := by
    rw [List.length_append,tape_len5,packBytes_length,← WitnessSending.size_eq_length]
  rw [tape_eq,List.getD_append_right _ _ _ _ (by rw [n]; exact hi),n]

theorem tape_word (c : Digest) (π : Proof) (L : Log) (i : Nat)
    (hi : 5 ≤ i) (hj : i < 5 + (π.size+7)/8) :
    (extractorInput c π L).getD i 0 = (packBytes π.data.toList).getD (i-5) 0 := by
  have hk : i-5 < (π.size+7)/8 := by omega
  rw [← Nat.add_sub_of_le hi, tape_getD_proof c π L hk,Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by rw [packBytes_length,← WitnessSending.size_eq_length]; exact hk)]

theorem tape_matches (r : Bool) (c : Digest) {π : Proof} (L : Log)
    (h : π.size = 225256) (ht : (extractorInput c π L).length ≤ 2^64) :
    Matches (extractorInput c π L).toArray (extractorInput c (Front.component r π) L).toArray r := by
  intro i
  simp only [atWord,getD_toArray]
  have aligned' : (Front.length r + 7) / 8 = Front.length r / 8 := by cases r <;> decide
  have pre : start r + Front.shift r ≤ 5 + (225256 + 7) / 8 := by cases r <;> decide
  have post : start r + delta r = 5 + (225256 + 7) / 8 := by cases r <;> decide
  unfold start at *
  split
  · next hi => rw [tape_prefix _ _ _ _ hi,tape_prefix _ _ _ _ hi]
  split
  · have : i = 4 := by omega
    rw [this,tape_getD4,len _ h]
  split
  · rw [tape_word _ _ _ _ (by omega) (by rw [len _ h,aligned']; omega),
        tape_word _ _ _ _ (by omega) (by rw [h]; omega)]
    have eq : Front.component r π =
        π.extract (8 * Front.shift r) (8 * Front.shift r + 8 * (Front.length r / 8)) :=
      congrArg (fun n => π.extract (8 * Front.shift r) (8 * Front.shift r + n)) (aligned r)
    rw [eq,extract_words π (by rw [h,← aligned r]; exact Front.fits r) (by omega),
        show Front.shift r + (i - 5) = i + Front.shift r - 5 by omega]
  split
  · rw [tape_log _ _ _ _ (by rw [len _ h,aligned']; omega),
        tape_log _ _ _ _ (by rw [h]; omega),len _ h,h,aligned']
    exact congrArg (fun n => (logWords L).getD n 0) (show i - (5 + Front.length r / 8) = i + delta r - (5 + (225256+7)/8) by omega)
  · have := tape_delta r c L h
    apply List.getD_eq_default
    omega

end Packed674.JointInner.View
