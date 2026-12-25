import PackedBundle0043
import PackedBundle0083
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

private theorem trim_getFin (d : Digest) (i : Fin 32) :
    (trimDigest d)[i] =
      if Lvm6.Params17BS.logCapBits = 96 then
        if i.val = 27 then trimByte27 (d[27]'(by decide))
        else if kept i then d[i] else 0
      else d[i] := by
  have value := trimDigest_byte d i
  rw [digestEquiv_at (trimDigest d), digestEquiv_at d] at value
  by_cases h96 : Lvm6.Params17BS.logCapBits = 96
  · rw [ite_eq_left h96] at value ⊢
    by_cases h27 : i.val = 27
    · rw [ite_eq_left h27] at value ⊢
      exact UInt8.toFin_inj.mp value
    · rw [ite_eq_right h27] at value ⊢
      by_cases h : kept i
      · rw [ite_eq_left h] at value ⊢
        exact UInt8.toFin_inj.mp value
      · rw [ite_eq_right h] at value ⊢
        exact UInt8.toFin_inj.mp value
  · rw [ite_eq_right h96] at value ⊢
    exact UInt8.toFin_inj.mp value

private theorem trim_getElem (d : Digest) (i : Nat) (hi : i < 32) :
    (trimDigest d)[i] =
      if Lvm6.Params17BS.logCapBits = 96 then
        if i = 27 then trimByte27 (d[27]'(by decide))
        else if i < 24 ∨ 28 ≤ i then d[i] else 0
      else d[i] := by
  exact trim_getFin d ⟨i, hi⟩

private theorem prefix_slice (d : Digest) (j : Nat) (hj : j < 3) :
    ((trimDigest d).toList.drop (8*j)).take 8 = (d.toList.drop (8*j)).take 8 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hl hr
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trim_getElem]
    split_ifs with h96 h27 hk
    · omega
    · rfl
    · exfalso; exact hk (Or.inl (by omega))
    · rfl

private theorem last_slice (d : Digest) (h96 : Lvm6.Params17BS.logCapBits = 96) :
    ((trimDigest d).toList.drop 24).take 8 =
      [0, 0, 0, trimByte27 (d[27]'(by decide))] ++ d.toList.drop 28 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    have hk : k < 8 := by simpa using hl
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trim_getElem, ite_eq_left h96]
    by_cases h3 : k < 3
    · have n27 : ¬ (24 + k = 27) := by omega
      have no : ¬ (24 + k < 24 ∨ 28 ≤ 24 + k) := by omega
      rw [ite_eq_right n27, ite_eq_right no,
        List.getElem_append_left (show k < ([0, 0, 0, trimByte27 (d[27]'(by decide))] : List UInt8).length by simpa using (by omega : k < 4))]
      interval_cases k <;> rfl
    · by_cases h27 : k = 3
      · subst k
        rw [ite_eq_left (by decide : 24 + 3 = 27),
          List.getElem_append_left (by simp : 3 < ([0, 0, 0, trimByte27 (d[27]'(by decide))] : List UInt8).length)]
        rfl
      · have n27 : ¬ (24 + k = 27) := by omega
        have yes : 24 + k < 24 ∨ 28 ≤ 24 + k := Or.inr (by omega)
        rw [ite_eq_right n27, ite_eq_left yes,
          List.getElem_append_right (show ([0, 0, 0, trimByte27 (d[27]'(by decide))] : List UInt8).length ≤ k by simpa using (by omega : 4 ≤ k))]
        simp only [List.length_cons, List.length_nil, List.getElem_drop, Vector.getElem_toList]
        congr 1
        omega

theorem packed_trim_early (d : Digest) {j : Nat} (hj : j < 3) :
    (packBytes (trimDigest d).toList).getD j 0 = (packBytes d.toList).getD j 0 := by
  rw [cr_pk_getD', cr_pk_getD', prefix_slice d j hj]

theorem packed_trim_last (d : Digest) :
    (packBytes (trimDigest d).toList).getD 3 0 = wordLabel ((packBytes d.toList).getD 3 0) := by
  by_cases h96 : Lvm6.Params17BS.logCapBits = 96
  · rw [cr_pk_getD', cr_pk_getD']
    change toWord (ofLE (((trimDigest d).toList.drop 24).take 8)) =
      wordLabel (toWord (ofLE ((d.toList.drop 24).take 8)))
    rw [last_slice d h96]
    have len : (d.toList.drop 24).length = 8 := by simp
    have whole : (d.toList.drop 24).take 8 = d.toList.drop 24 := List.take_of_length_le len.le
    rw [whole]
    have split : (d.toList.drop 24).drop 3 = d.toList.drop 27 := by simp [List.drop_drop]
    have div24 : ofLE (d.toList.drop 27) = ofLE (d.toList.drop 24) / 2^24 := by
      rw [← split]
      exact (ofLE_drop_div _ 3 (by omega : 3 ≤ (d.toList.drop 24).length)).symm
    have cons27 : d.toList.drop 27 = d[27]'(by decide) :: d.toList.drop 28 := by
      rw [List.drop_eq_getElem_cons (by simp : 27 < d.toList.length)]
      simp
    have drop27 : ofLE (d.toList.drop 27) = (d[27]'(by decide)).toNat + 256 * ofLE (d.toList.drop 28) := by
      rw [cons27, ofLE_cons]
    have div28 : ofLE (d.toList.drop 24) / 2^28 =
        (d[27]'(by decide)).toNat / 16 + 16 * ofLE (d.toList.drop 28) := by
      have h1 : ofLE (d.toList.drop 24) / 2^28 = ofLE (d.toList.drop 27) / 16 := by
        rw [div24, Nat.div_div_eq_div_mul]
        rfl
      rw [h1, drop27, show (256 : Nat) * ofLE (d.toList.drop 28) = 16 * (16 * ofLE (d.toList.drop 28)) by omega,
        Nat.add_mul_div_left _ _ (by decide : 0 < 16)]
    have fit : ofLE (d.toList.drop 24) < 2^64 := by
      have fit := ofLE_lt (d.toList.drop 24)
      rwa [len] at fit
    have zeros : ofLE ([0, 0, 0, trimByte27 (d[27]'(by decide))] ++ d.toList.drop 28) =
        ofLE (d.toList.drop 24) / 2^28 * 2^28 := by
      have hsplit : ([0, 0, 0, trimByte27 (d[27]'(by decide))] : List UInt8) ++ d.toList.drop 28 =
          ([0, 0, 0] : List UInt8) ++ (trimByte27 (d[27]'(by decide)) :: d.toList.drop 28) := rfl
      rw [hsplit, ofLE_concat, show ofLE ([0, 0, 0] : List UInt8) = 0 from rfl, Nat.zero_add,
        ofLE_cons, trimByte27_toNat, div28]
      change 2^24 * ((d[27]'(by decide)).toNat / 16 * 16 + 256 * ofLE (d.toList.drop 28)) = _
      omega
    have fit2 : ofLE (d.toList.drop 24) / 2^28 * 2^28 < 2^64 := by
      have hle : ofLE (d.toList.drop 24) / 2^28 * 2^28 ≤ ofLE (d.toList.drop 24) := Nat.div_mul_le_self _ _
      omega
    apply BitVec.eq_of_toNat_eq
    rw [zeros, toNat_toWord fit2]
    simp only [wordLabel, trimShift, h96, ↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      toNat_toWord fit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact (Nat.mod_eq_of_lt fit2).symm
  · have htd : trimDigest d = d := by unfold trimDigest; rw [if_neg h96]
    have hwl : ∀ w : Word, wordLabel w = w := fun w => by
      unfold wordLabel trimShift; rw [if_neg h96]; simp
    rw [htd, hwl]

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

theorem wordLabel_toNat (w : Word) : (wordLabel w).toNat = w.toNat / 2^trimShift * 2^trimShift := by
  simp only [wordLabel, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h : w.toNat / 2^trimShift * 2^trimShift ≤ w.toNat := Nat.div_mul_le_self _ _
  exact Nat.mod_eq_of_lt (h.trans_lt w.isLt)

theorem wordLabel_le (w : Word) : wordLabel w ≤ w := by
  rw [BitVec.le_def, wordLabel_toNat]
  exact Nat.div_mul_le_self _ _

theorem wordLabel_le_mono {a b : Word} (h : a ≤ b) : wordLabel a ≤ wordLabel b := by
  rw [BitVec.le_def, wordLabel_toNat, wordLabel_toNat]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem wordLabel_idempotent (w : Word) : wordLabel (wordLabel w) = wordLabel w := by
  apply BitVec.eq_of_toNat_eq
  rw [wordLabel_toNat, wordLabel_toNat, Nat.mul_div_cancel _ (by positivity : 0 < 2^trimShift)]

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
