import PrivateDispatch

-- Adapted from SharedChain. Only the first 1949 words are live.
namespace Packed674.Columns14.PrivatePrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem read_size (p : Proof) (s : Slot) : ((chosen p).read p s).size = 8 := by
  unfold SharedPlan.read
  split
  · rfl
  · apply inflateWord_size

theorem tape_size (p : Proof) : (tape p).size = 15592 := by
  have n (xs : List Slot) : (concatBytes (xs.map ((chosen p).read p))).size = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((chosen p).read p x ++ concatBytes (xs.map ((chosen p).read p))).size = _
      rw [ByteArray.size_append,read_size,ih,List.length_cons]; omega
  rw [tape,n,decoded_length]

attribute [local irreducible] fields narrowFields chosen plan14 narrowPlan restoreCode code semXIR

theorem replay_size (c : Digest) (p : Proof) : (PrivateEntry.replayPrefix c p).size = 15592 := by
  simp only [PrivateEntry.replayPrefix,prefix_eq,ByteArray.size_append,ByteArray.size_extract,
    tape_size,Internal.digest_size]
  decide

private theorem splice_word (a : Proof) (c : Digest) (n : a.size = 15592)
    {j : Nat} (hj : j < 1949) :
    let b := a.extract 0 24 ++ digestBytes c ++ a.extract 56 a.size
    (packBytes b.data.toList).getD j 0 =
      if 3 ≤ j ∧ j < 7 then (packBytes c.toList).getD (j-3) 0
      else (packBytes a.data.toList).getD j 0 := by
  let x := a.extract 0 24
  let y := digestBytes c
  have hx : x.size = 24 := by simp [x,ByteArray.size_extract,n]
  have hy : y.size = 32 := Internal.digest_size c
  have hxy : (x++y).size = 56 := by rw [ByteArray.size_append,hx,hy]
  have nb : (x++y++a.extract 56 a.size).size = 15592 := by
    rw [ByteArray.size_append,hxy,ByteArray.size_extract,n]; decide
  dsimp only
  rw [alignedWord _ (by change 8*j+8 ≤ (x++y++a.extract 56 a.size).size; omega)]
  split
  · rename_i h
    change _ = (packBytes y.data.toList).getD (j-3) 0
    rw [alignedWord y (by omega),ByteArray.extract_append_left_exact _ _ _ _ (show 8*j+8 ≤ (x++y).size by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (show x.size ≤ 8*j by omega),hx,
      show 8*j-24 = 8*(j-3) by omega,show 8*j+8-24 = 8*(j-3)+8 by omega]
  · rename_i h
    rw [alignedWord a (by omega)]
    by_cases small : j < 3
    · rw [ByteArray.extract_append_left_exact _ _ _ _ (show 8*j+8 ≤ (x++y).size by omega),
        ByteArray.extract_append_left_exact _ _ _ _ (show 8*j+8 ≤ x.size by omega),
        ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,Nat.min_eq_left (by omega)]
    · rw [ByteArray.extract_append_right_exact _ _ _ _ (show (x++y).size ≤ 8*j by omega),
        hxy,ByteArray.extract_extract,Nat.min_eq_left (by omega),
        show 56+(8*j-56) = 8*j by omega,show 56+(8*j+8-56) = 8*j+8 by omega]

private theorem tape_word (p : Proof) {j : Nat} (hj : j < 1949) :
    (tape p).extract (8*j) (8*j+8) =
      (chosen p).read p ((decodedFields p)[j]'(by rw [decoded_length]; exact hj)) :=
  extract_slots _ (read_size p) (decodedFields p) (j := j) (by rw [decoded_length]; exact hj)

attribute [local irreducible] decodedFields tape

set_option maxHeartbeats 1800000 in
theorem prefix_words (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size) :
    let v := semXIR (extractorInput c p L).toArray code s
    (Dense.prefixWords v).take 1949 = packBytes (PrivateEntry.replayPrefix c p).data.toList := by
  apply List.ext_getElem
  · rw [List.length_take,Dense.prefixWords_length,packBytes_length,Array.length_toList,
      ByteArray.size_data,replay_size]; rfl
  intro j hj hk
  rw [List.length_take,Dense.prefixWords_length] at hj
  have hj' : j < 1949 := by omega
  rw [List.getElem_take,← List.getD_eq_getElem _ 0 hk,PrivateEntry.replayPrefix,prefix_eq,
    splice_word _ _ (tape_size p) hj',alignedWord _ (by rw [tape_size]; omega), tape_word p hj']
  simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
  exact code_read c p L s hp hs hz hj'

end Packed674.Columns14.PrivatePrefix
