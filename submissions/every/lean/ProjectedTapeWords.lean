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

/-! At 256-bit labels the trim is the identity: a trimmed digest packs to the same four words. -/

theorem packed_trim_early (d : Digest) {j : Nat} (_hj : j < 3) :
    (packBytes (trimDigest d).toList).getD j 0 = (packBytes d.toList).getD j 0 := rfl

theorem packed_trim_last (d : Digest) :
    (packBytes (trimDigest d).toList).getD 3 0 = wordLabel ((packBytes d.toList).getD 3 0) := rfl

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

theorem wordLabel_toNat (w : Word) : (wordLabel w).toNat = w.toNat := rfl

theorem wordLabel_le (w : Word) : wordLabel w ≤ w := BitVec.le_def.mpr (Nat.le_refl _)

theorem wordLabel_le_mono {a b : Word} (h : a ≤ b) : wordLabel a ≤ wordLabel b := h

theorem wordLabel_idempotent (w : Word) : wordLabel (wordLabel w) = wordLabel w := rfl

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
