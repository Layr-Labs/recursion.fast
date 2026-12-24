-- WP-5 (FS). New for lvm (BLUEPRINT §7.3, A8). After FR's `FRLog` (`Bad`, `bad_step_le`), with
-- the digests a reading follows as the referenced targets.
import LvmCompile

/-!
# The bad events of a log (252-bit labels)

A query *targets* (`InTgt`) its window at offset `0` (a Fiat–Shamir state, for a query of `32` to
`queryCap` bytes) and, for a 64-byte Merkle node query, its window at `32`: the digests a forest
reading or a descent follows from it. Labels are 252-bit projections (`trimDigest`), so the events are read on
projected values.

* **`Bad L`**: a repeated query, a **projected collision** (two entries, one label), or a **projected target hit**
  (`InTgtP`): an answer whose label is the label of a target of a query asked before it or by the same entry.
* **`CapHit offs L`**: the answer of a 64-byte query equal to a cap node of a message (full digests), the window at
  `32 + o` of a query asked before it or by the same entry, for `o ∈ offs` of the message's length
  (the format's cap offsets, `Scheme.Fmt`).
* **`badCap_step_le`**: on a log with neither, at most `(3|L| + 2)·2^4` of the `2^256` answers to a fresh
  query make it bad (each label has `2^4` preimages), plus `N·(|L| + 1)` cap hits when the query has 64 bytes;
  **`badCap_step_frac`**: below `logCap`, at most `badCount = 3·2^124` (`(48 + N)·2^120` on 64 bytes).
* `not_bad_of_append`: a prefix of a log without bad events has none.
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open Multiproof.TruncatedMerkle (trimDigest logicalAnswer card_trim_mem_le)
open scoped NNReal

/-- `v` is a target of the query `q`: its window at `0` (`32 ≤ |q| ≤ queryCap`) or, on 64 bytes, at `32`. -/
def InTgt (v : Digest) (q : ByteArray) : Prop :=
  (32 ≤ q.size ∧ q.size ≤ queryCap ∧ v = win q 0) ∨ (q.size = 64 ∧ v = win q 32)

/-- `v` hits a target of `q` on labels: its label is the label of a target. -/
def InTgtP (v : Digest) (q : ByteArray) : Prop := ∃ t, InTgt t q ∧ trimDigest v = trimDigest t

theorem inTgtP_of_inTgt {v : Digest} {q : ByteArray} (h : InTgt v q) : InTgtP v q := ⟨v, h, rfl⟩

/-- *Projected target hit*: an answer whose label is the label of a target of a query asked before it or by the
same entry. -/
def TgtHit (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (hij : i ≤ j) (hj : j < L.length), InTgtP L[j].2 (L[i]'(by omega)).1

/-- **The bad events of a log**: a repeated query, a projected collision, a projected target hit. -/
def Bad (L : Log) : Prop := ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map logicalAnswer).Nodup ∨ TgtHit L

/-- **A cap hit**: a 64-byte query answering the window at `32 + o` of a query asked before it or by the same entry,
`o ∈ offs (|q| - 32)`. -/
def CapHit (offs : ℕ → List ℕ) (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (hij : i ≤ j) (hj : j < L.length), L[j].1.size = 64 ∧
    ∃ o ∈ offs ((L[i]'(by omega)).1.size - 32), L[j].2 = win (L[i]'(by omega)).1 (32 + o)

/-- The bad-answer count below `logCap`: `3·2^120` labels, `2^4` answers each. -/
def badCount : ℕ := 3 * 2 ^ 124

theorem not_bad_nil : ¬ Bad [] := by
  rintro (h | h | ⟨i, j, -, hj, -⟩)
  · exact h List.nodup_nil
  · exact h List.nodup_nil
  · simp at hj

theorem not_capHit_nil (offs : ℕ → List ℕ) : ¬ CapHit offs [] := by
  rintro ⟨i, j, -, hj, -⟩; simp at hj

/-- A prefix of a log without bad events has none. -/
theorem not_bad_of_append {L L₂ : Log} (h : ¬ Bad (L ++ L₂)) : ¬ Bad L := by
  rintro (h1 | h2 | ⟨i, j, hij, hj, hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i, j, hij, by simp; (clear * - hj; omega), ?_⟩))
    rwa [List.getElem_append_left hj, List.getElem_append_left (by (clear * - i L j hij hj; omega))]

/-- A finite set holding the targets of a query. -/
def tgtsF (q : ByteArray) : Finset Digest := {win q 0, win q 32}

theorem mem_tgtsF {v : Digest} {q : ByteArray} (h : InTgt v q) : v ∈ tgtsF q := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> simp [tgtsF]

theorem card_tgtsF_le (q : ByteArray) : (tgtsF q).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

/-- The labels of the targets of a query. -/
def tgtsP (q : ByteArray) : Finset Digest := (tgtsF q).image trimDigest

theorem mem_tgtsP {v : Digest} {q : ByteArray} (h : InTgtP v q) : trimDigest v ∈ tgtsP q := by
  obtain ⟨t, ht, he⟩ := h
  exact Finset.mem_image.mpr ⟨t, mem_tgtsF ht, he.symm⟩

theorem card_tgtsP_le (q : ByteArray) : (tgtsP q).card ≤ 2 :=
  Finset.card_image_le.trans (card_tgtsF_le q)

/-- The cap nodes of a query at the offsets `offs`, as a finite set. -/
def capsF (offs : ℕ → List ℕ) (q : ByteArray) : Finset Digest :=
  ((offs (q.size - 32)).map fun o => win q (32 + o)).toFinset

theorem mem_capsF {offs : ℕ → List ℕ} {v : Digest} {q : ByteArray} :
    v ∈ capsF offs q ↔ ∃ o ∈ offs (q.size - 32), v = win q (32 + o) := by
  unfold capsF
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨o, ho, he⟩ => ⟨o, ho, he.symm⟩, fun ⟨o, ho, he⟩ => ⟨o, ho, he.symm⟩⟩

theorem card_capsF_le {offs : ℕ → List ℕ} {N : ℕ} (hN : ∀ n, (offs n).length ≤ N) (q : ByteArray) :
    (capsF offs q).card ≤ N :=
  (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hN _)

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **The bad answers of a fresh query**: the labels of at most `|L| + 2(|L| + 1)` values make the log bad, `2^4`
answers each, and cap hits need a 64-byte query and one of `N(|L| + 1)` answers. -/
theorem badCap_step_le {offs : ℕ → List ℕ} {N : ℕ} (hN : ∀ n, (offs n).length ≤ N) {L : Log}
    {q : ByteArray} (hb : ¬ Bad L) (hc : ¬ CapHit offs L) (hq : q ∉ L.map Prod.fst) :
    (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])).card ≤
      (L.length + (L.length + 1) * 2) * 2 ^ 4 + (if q.size = 64 then (L.length + 1) * N else 0) := by
  set A := (L.map logicalAnswer).toFinset
  set B := L.toFinset.biUnion fun e => tgtsP e.1
  set B' := tgtsP q
  set C : Finset Digest := if q.size = 64 then (q :: L.map Prod.fst).toFinset.biUnion (capsF offs) else ∅
  have hA : A.card ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  have hB : B.card ≤ L.length * 2 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_tgtsP_le _).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have hB' : B'.card ≤ 2 := card_tgtsP_le q
  have hE : (A ∪ B ∪ B').card ≤ L.length + (L.length + 1) * 2 := by
    have := (Finset.card_union_le (A ∪ B) B').trans
      (Nat.add_le_add_right (Finset.card_union_le A B) _)
    (clear * - this hA hB hB'; omega)
  have hC : C.card ≤ if q.size = 64 then (L.length + 1) * N else 0 := by
    unfold C
    split_ifs
    · refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_capsF_le hN _).trans
        (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (by simp)))
    · simp
  have hn1 : (L.map Prod.fst).Nodup := by by_contra h; exact hb (Or.inl h)
  have hn2 : (L.map logicalAnswer).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hw : ¬ TgtHit L := fun h => hb (Or.inr (Or.inr h))
  have hsub : (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])) ⊆
      (Finset.univ.filter fun a : Digest => trimDigest a ∈ A ∪ B ∪ B') ∪ C := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with (h1 | h2 | ⟨i, j, hij, hj, hm⟩) | ⟨i, j, hij, hj, h64, o, ho, hm⟩
    · exfalso
      apply h1
      rw [List.map_append, List.nodup_append]
      refine ⟨hn1, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hq hx
    · left; left; left
      by_contra hA'
      apply h2
      rw [List.map_append, List.nodup_append]
      refine ⟨hn2, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hA' (List.mem_toFinset.mpr hx)
    · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
      rw [hlen] at hj
      by_cases hjL : j < L.length
      · refine absurd ⟨i, j, hij, hjL, ?_⟩ hw
        rwa [List.getElem_append_left hjL, List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at hm
      · have hj' : j = L.length := by (clear * - hj hlen hjL; omega)
        subst hj'
        rw [List.getElem_concat_length rfl] at hm
        by_cases hiL : i < L.length
        · rw [List.getElem_append_left hiL] at hm
          left; left; right
          exact Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hiL),
            mem_tgtsP hm⟩
        · have hi' : i = L.length := by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm
          left; right
          exact mem_tgtsP hm
    · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
      rw [hlen] at hj
      by_cases hjL : j < L.length
      · refine absurd ⟨i, j, hij, hjL, ?_, o, ?_, ?_⟩ hc
        · rwa [List.getElem_append_left hjL] at h64
        · rwa [List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at ho
        · rwa [List.getElem_append_left hjL, List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at hm
      · have hj' : j = L.length := by (clear * - hj hlen hjL; omega)
        subst hj'
        rw [List.getElem_concat_length rfl] at hm h64
        right
        unfold C
        rw [if_pos h64]
        refine Finset.mem_biUnion.mpr ?_
        by_cases hiL : i < L.length
        · rw [List.getElem_append_left hiL] at hm ho
          exact ⟨L[i].1, List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (List.getElem_mem hiL))), mem_capsF.mpr ⟨o, ho, hm⟩⟩
        · have hi' : i = L.length := by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm ho
          exact ⟨q, List.mem_toFinset.mpr List.mem_cons_self, mem_capsF.mpr ⟨o, ho, hm⟩⟩
  have hP : (Finset.univ.filter fun a : Digest => trimDigest a ∈ A ∪ B ∪ B').card ≤ (A ∪ B ∪ B').card * 2 ^ 4 := by
    convert card_trim_mem_le (A ∪ B ∪ B')
  calc (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])).card
      ≤ ((Finset.univ.filter fun a : Digest => trimDigest a ∈ A ∪ B ∪ B') ∪ C).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun a : Digest => trimDigest a ∈ A ∪ B ∪ B').card + C.card := Finset.card_union_le _ _
    _ ≤ (L.length + (L.length + 1) * 2) * 2 ^ 4 + (if q.size = 64 then (L.length + 1) * N else 0) :=
      Nat.add_le_add (hP.trans (Nat.mul_le_mul_right _ hE)) hC

open Classical in
/-- **`badCap_step_frac`**: below `logCap`, at most `badCount` answers are bad, `(48 + N)·2^120` on 64 bytes. -/
theorem badCap_step_frac {offs : ℕ → List ℕ} {N : ℕ} (hN : ∀ n, (offs n).length ≤ N) {L : Log}
    {q : ByteArray} (hb : ¬ Bad L) (hc : ¬ CapHit offs L) (hq : q ∉ L.map Prod.fst)
    (hl : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])).card ≤
      if q.size = 64 then (48 + N) * 2 ^ 120 else badCount := by
  refine (badCap_step_le hN hb hc hq).trans ?_
  unfold logCap at hl
  unfold badCount
  split_ifs
  · nlinarith
  · omega

/-- The hash term is `3·2^-132`. -/
theorem badCount_div_le : (badCount : ℝ≥0) / 2 ^ 256 ≤ 3 * (2 : ℝ≥0)⁻¹ ^ 132 := by
  unfold badCount
  rw [div_le_iff₀ (by positivity)]
  norm_num

end Lvm.FS

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.FS

open Classical in
/-- The labels of the children a 64-byte Merkle node query references: its windows at `0` and `32`. -/
noncomputable def referenced (q : ByteArray) : Finset Digest :=
  if q.size = 64 then {trimDigest (win q 0), trimDigest (win q 32)} else ∅

end Multiproof.TruncatedMerkle
