import TruncatedDigest
import LvmXRead2
import RecursionFast.Library.Words

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

private theorem digestEquiv_at (d : Digest) (i : Fin 32) :
    digestEquiv d i = d[i].toFin := rfl

theorem ofLE_concat (a b : List UInt8) : ofLE (a ++ b) = ofLE a + 256 ^ a.length * ofLE b := by
  induction a with
  | nil => simp [ofLE]
  | cons x a ih =>
    rw [List.cons_append, ofLE_cons, ih, ofLE_cons, List.length_cons, Nat.pow_succ]
    ring

theorem ofLE_split (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs = ofLE (xs.take n) + 256 ^ n * ofLE (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [ofLE_concat, List.length_take, Nat.min_eq_left h]

theorem ofLE_drop_div (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs / 256 ^ n = ofLE (xs.drop n) := by
  have small := ofLE_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left h] at small
  rw [ofLE_split xs n h, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small, Nat.zero_add]

private theorem trim_getElem (d : Digest) (i : Nat) (hi : i < 32) :
    (trimDigest d)[i] = if i < 24 ∨ 27 ≤ i then (if i = 27 then clearLow4 d[i] else d[i]) else 0 := by
  exact trimDigest_at d ⟨i, hi⟩

private theorem prefix_slice (d : Digest) (j : Nat) (hj : j < 3) :
    ((trimDigest d).toList.drop (8*j)).take 8 = (d.toList.drop (8*j)).take 8 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hl hr
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trim_getElem, ite_eq_left (Or.inl (show 8 * j + k < 24 by omega)),
      ite_eq_right (show 8 * j + k ≠ 27 by omega)]

private theorem last_slice (d : Digest) :
    ((trimDigest d).toList.drop 24).take 8 = [0,0,0,clearLow4 d[27]] ++ d.toList.drop 28 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    have hk : k < 8 := by simpa using hl
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trim_getElem]
    by_cases h : k < 3
    · have no : ¬ (24 + k < 24 ∨ 27 ≤ 24+k) := by omega
      rw [ite_eq_right no, List.getElem_append_left (show k < ([0,0,0,clearLow4 d[27]] : List UInt8).length by simp; omega)]
      interval_cases k <;> rfl
    · have yes : 24 + k < 24 ∨ 27 ≤ 24+k := Or.inr (by omega)
      rw [ite_eq_left yes]
      by_cases h3 : k = 3
      · subst k
        rfl
      · rw [ite_eq_right (show 24 + k ≠ 27 by omega), List.getElem_append_right
          (show ([0,0,0,clearLow4 d[27]] : List UInt8).length ≤ k by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem_drop, Vector.getElem_toList]
        congr 1
        omega

theorem packed_trim_early (d : Digest) {j : Nat} (hj : j < 3) :
    (packBytes (trimDigest d).toList).getD j 0 = (packBytes d.toList).getD j 0 := by
  rw [cr_pk_getD', cr_pk_getD', prefix_slice d j hj]

theorem packed_trim_last (d : Digest) :
    (packBytes (trimDigest d).toList).getD 3 0 = wordLabel ((packBytes d.toList).getD 3 0) := by
  rw [cr_pk_getD', cr_pk_getD']
  change toWord (ofLE (((trimDigest d).toList.drop 24).take 8)) =
    wordLabel (toWord (ofLE ((d.toList.drop 24).take 8)))
  rw [last_slice]
  have len : (d.toList.drop 24).length = 8 := by simp
  have whole : (d.toList.drop 24).take 8 = d.toList.drop 24 := List.take_of_length_le len.le
  rw [whole]
  have split : (d.toList.drop 24).drop 3 = d.toList.drop 27 := by simp [List.drop_drop]
  have div : ofLE (d.toList.drop 27) = ofLE (d.toList.drop 24) / 2^24 := by
    rw [← split]
    exact (ofLE_drop_div _ 3 (by omega : 3 ≤ (d.toList.drop 24).length)).symm
  have fit : ofLE (d.toList.drop 24) < 2^64 := by
    have fit := ofLE_lt (d.toList.drop 24)
    rwa [len] at fit
  have high : d.toList.drop 27 = d[27] :: d.toList.drop 28 := by
    rw [List.drop_eq_getElem_cons (by simp : 27 < d.toList.length)]
    rfl
  have adjust : ofLE (clearLow4 d[27] :: d.toList.drop 28) = ofLE (d.toList.drop 27) / 16 * 16 := by
    rw [high, ofLE_cons, ofLE_cons, clearLow4_toNat]
    omega
  have tail : ofLE ([0,0,0,clearLow4 d[27]] ++ d.toList.drop 28) =
      2^24 * (ofLE (d.toList.drop 27) / 16 * 16) := by
    change ofLE (([0,0,0] : List UInt8) ++ (clearLow4 d[27] :: d.toList.drop 28)) = _
    rw [ofLE_concat, show ofLE ([0,0,0] : List UInt8) = 0 from rfl, Nat.zero_add, adjust]
    rfl
  apply BitVec.eq_of_toNat_eq
  simp only [tail, div, wordLabel, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_toWord fit,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_div_eq_div_mul]
  simp only [toWord, BitVec.toNat_ofNat]
  norm_num
  ring_nf

def projectLane (i : Nat) (w : Word) : Word :=
  if i = 3 then wordLabel w else w

theorem packed_trim_lane (d : Digest) (i : Nat) (hi : i < 4) :
    (packBytes (trimDigest d).toList).getD i 0 =
      projectLane i ((packBytes d.toList).getD i 0) := by
  by_cases h : i = 3
  · subst i
    simpa [projectLane] using packed_trim_last d
  · unfold projectLane
    rw [ite_eq_right h]
    exact packed_trim_early d (by omega)

theorem wordLabel_toNat (w : Word) : (wordLabel w).toNat = w.toNat / 2^28 * 2^28 := by
  simp only [wordLabel, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h : w.toNat / 2^28 * 2^28 ≤ w.toNat := Nat.div_mul_le_self _ _
  exact Nat.mod_eq_of_lt (h.trans_lt w.isLt)

theorem wordLabel_le (w : Word) : wordLabel w ≤ w := by
  rw [BitVec.le_def, wordLabel_toNat]
  exact Nat.div_mul_le_self _ _

theorem wordLabel_le_mono {a b : Word} (h : a ≤ b) : wordLabel a ≤ wordLabel b := by
  rw [BitVec.le_def, wordLabel_toNat, wordLabel_toNat]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem wordLabel_idempotent (w : Word) : wordLabel (wordLabel w) = wordLabel w := by
  apply BitVec.eq_of_toNat_eq
  rw [wordLabel_toNat, wordLabel_toNat, Nat.mul_div_cancel _ (by decide : 0 < 2^28)]

theorem wordLabel_lower_bound (q a : Word) (ht : wordLabel q = q) :
    a < q ↔ wordLabel a < q := by
  constructor
  · intro h
    have le : (wordLabel a).toNat ≤ a.toNat := wordLabel_le a
    change a.toNat < q.toNat at h
    change (wordLabel a).toNat < q.toNat
    omega
  · intro h
    by_contra hc
    have w := wordLabel_le_mono (BitVec.not_lt.mp hc)
    rw [ht] at w
    change q.toNat ≤ (wordLabel a).toNat at w
    change (wordLabel a).toNat < q.toNat at h
    omega

def lanes (d : Digest) : List Word := packBytes d.toList

theorem trimmed_lex_compare (q a : Digest) (hq : trimDigest q = q) :
    lexW (lanes a) (lanes q) = lexW (lanes (trimDigest a)) (lanes q) := by
  have wordFixed : wordLabel ((lanes q).getD 3 0) = (lanes q).getD 3 0 := by
    have h := (packed_trim_last q).symm
    rwa [hq] at h
  unfold lanes at wordFixed ⊢
  rw [cr_pk_digest_eq4 a, cr_pk_digest_eq4 (trimDigest a), cr_pk_digest_eq4 q,
    packed_trim_early _ (by decide : 0 < 3), packed_trim_early _ (by decide : 1 < 3),
    packed_trim_early _ (by decide : 2 < 3), packed_trim_last]
  have same : decide ((packBytes a.toList).getD 3 0 < (packBytes q.toList).getD 3 0) =
      decide (wordLabel ((packBytes a.toList).getD 3 0) < (packBytes q.toList).getD 3 0) :=
    congrArg (fun prop : Prop => @decide prop (Classical.propDecidable prop))
      (propext (wordLabel_lower_bound _ _ wordFixed)) |> fun h => by simpa using h
  simp only [lexW, Bool.and_false, Bool.or_false, same]

theorem label_lex_le (d : Digest) :
    lexW (lanes (trimDigest d)) (lanes d) = true ∨ lanes (trimDigest d) = lanes d := by
  by_cases e : wordLabel ((lanes d).getD 3 0) = (lanes d).getD 3 0
  · right
    unfold lanes at e ⊢
    rw [cr_pk_digest_eq4 (trimDigest d), cr_pk_digest_eq4 d,
      packed_trim_early _ (by decide : 0 < 3), packed_trim_early _ (by decide : 1 < 3),
      packed_trim_early _ (by decide : 2 < 3), packed_trim_last, e]
  · left
    have le := wordLabel_le ((lanes d).getD 3 0)
    have lt : wordLabel ((lanes d).getD 3 0) < (lanes d).getD 3 0 := by
      apply BitVec.lt_def.mpr
      have lower : (wordLabel ((lanes d).getD 3 0)).toNat ≤ ((lanes d).getD 3 0).toNat := le
      exact Nat.lt_of_le_of_ne lower (fun h => e (BitVec.eq_of_toNat_eq h))
    unfold lanes at lt ⊢
    rw [cr_pk_digest_eq4 (trimDigest d), cr_pk_digest_eq4 d,
      packed_trim_early _ (by decide : 0 < 3), packed_trim_early _ (by decide : 1 < 3),
      packed_trim_early _ (by decide : 2 < 3), packed_trim_last]
    simp only [lexW, lt, decide_true, decide_eq_true_eq, Bool.or_true, Bool.or_false,
      Bool.and_true, Bool.and_false, lt_irrefl, true_and, false_or, or_false]

set_option maxHeartbeats 800000 in
theorem projected_before {a b : Digest} (before : lexW (lanes a) (lanes b) = true)
    (unique : trimDigest a ≠ trimDigest b) :
    lexW (lanes a) (lanes (trimDigest b)) = true := by
  have diff : lanes (trimDigest a) ≠ lanes (trimDigest b) :=
    fun e => unique (packBytes_digest_inj e)
  have len : (lanes (trimDigest a)).length = (lanes (trimDigest b)).length := by
    simp [lanes,packBytes_digest_length]
  rcases lexW_total _ _ len diff with forward | backward
  · rwa [trimmed_lex_compare _ _ (trimDigest_idempotent b)]
  · rw [← trimmed_lex_compare _ _ (trimDigest_idempotent a)] at backward
    have opposite : lexW (lanes b) (lanes a) = true := by
      rcases label_lex_le a with earlier | equal
      · exact lexW_trans _ _ _ backward earlier
      · rwa [equal] at backward
    have cycle := lexW_trans _ _ _ before opposite
    rw [lexW_irrefl] at cycle
    exact Bool.noConfusion cycle

theorem wordsBytes_pack_digest (d : Digest) :
    wordsBytes (packBytes d.toList) = d.toList := by
  have h := unpack_packBytes d.toList
  rwa [List.take_of_length_le (by rw [wordsBytes_length, packBytes_digest_length]; simp)] at h

end Multiproof.TruncatedMerkle
