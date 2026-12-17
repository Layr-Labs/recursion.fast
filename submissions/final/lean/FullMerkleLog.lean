-- WP-5 (FS). New for lvm (BLUEPRINT §7.3, A8). After FR's `FRLog` (`FullBad`, `full_bad_step_le`), with
-- every 32-byte window of every query as the referenced digests.
import LvmCompile

/-!
# The bad events of a log

A digest a query *references* is any of its 32-byte windows (`InWins`), for a query of at most
`queryCap` bytes (no verifier asks a longer one). This covers, at once, a Fiat–Shamir state (the
window at offset `0`), a cap node absorbed in a message (BLUEPRINT A8), and the two children of a
Merkle node query.

* **`FullBad L`**: a repeated query, a collision (two entries, one answer), or a **window hit**: an
  answer equal to a window of a query asked before it or by the same entry.
* **`full_bad_step_le`**: on a log with no bad event, at most `|L| + (|L| + 1)·2^20` of the `2^256`
  answers to a fresh query make it bad; **`full_bad_step_frac`**: at most `fullBadCount = 2^96 + 2^116`
  below `logCap` (a per-query charge of `fullBadCount / 2^256 < 2^-139`).
* `not_fullBad_of_append`: a prefix of a log without bad events has none.
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal

/-- Structured reference offsets of a query of length `n` (`K_ref = 18 = kRef4Ary`, identical to `refOffsets4Ary`):
* `0, 32, ..., 512`: Fiat–Shamir previous state `st`, 4-ary node children, 16-root cap chunks, and `lv = 0` caps at `32*k`;
* `n - 40`: `lv = 0` cap digest immediately before an 8-byte `.G` nonce + `.sample` (`commitPartB`). -/
def refOffsets (n : ℕ) : List ℕ :=
  [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, n - 40]

theorem mem_refOffsets_zero (n : ℕ) : 0 ∈ refOffsets n := by simp [refOffsets]

theorem mem_refOffsets_32 (n : ℕ) : 32 ∈ refOffsets n := by simp [refOffsets]

/-- `v` is one of the structured 32-byte reference windows (`refOffsets q.size`, `K_ref = 7`) of
the query `q`, of at most `queryCap` bytes. -/
def InWins (v : Digest) (q : ByteArray) : Prop :=
  q.size ≤ queryCap ∧ ∃ k ∈ refOffsets q.size, k + 32 ≤ q.size ∧ v = win q k

/-- *Window hit*: an answer equal to a window of a query asked before it or by the same entry. -/
def WinHit (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (hij : i ≤ j) (hj : j < L.length), InWins L[j].2 (L[i]'(by omega)).1

/-- **The bad events of a log**: a repeated query, a collision, a window hit. -/
def FullBad (L : Log) : Prop := ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup ∨ WinHit L

/-- The bad-answer count below `logCap`: `|L| + (|L| + 1)·18 ≤ 19·logCap`. -/
def fullBadCount : ℕ := 19 * logCap

/-- Units of `2^-139` charged to `fullBadCount / 2^256`: `1` at `logCap = 2^96`, `152` at `logCap = 2^120`. -/
def fullBadUnits : ℕ := if logCap ≤ 2 ^ 96 then 1 else 152

theorem not_fullBad_nil : ¬ FullBad [] := by
  rintro (h | h | ⟨i, j, -, hj, -⟩)
  · exact h List.nodup_nil
  · exact h List.nodup_nil
  · simp at hj

/-- A prefix of a log without bad events has none. -/
theorem not_fullBad_of_append {L L₂ : Log} (h : ¬ FullBad (L ++ L₂)) : ¬ FullBad L := by
  rintro (h1 | h2 | ⟨i, j, hij, hj, hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i, j, hij, by simp; (clear * - hj; omega), ?_⟩))
    rwa [List.getElem_append_left hj, List.getElem_append_left (by (clear * - i L j hij hj; omega))]

/-- The structured reference windows of a query, as a finite set (`≤ 7` elements). -/
def winsF (q : ByteArray) : Finset Digest :=
  if q.size ≤ queryCap then
    ((refOffsets q.size).filter fun k => decide (k + 32 ≤ q.size)).toFinset.image (win q)
  else ∅

theorem mem_winsF {v : Digest} {q : ByteArray} : v ∈ winsF q ↔ InWins v q := by
  unfold winsF InWins
  split_ifs with h
  · simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨hmem, hk⟩, rfl⟩; exact ⟨h, k, hmem, hk, rfl⟩
    · rintro ⟨-, k, hmem, hk, rfl⟩; exact ⟨k, ⟨hmem, hk⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', -⟩; exact h h'

theorem card_winsF_le (q : ByteArray) : (winsF q).card ≤ 18 := by
  unfold winsF
  split_ifs with h
  · refine Finset.card_image_le.trans ?_
    refine (List.toFinset_card_le _).trans ?_
    exact (List.length_filter_le _ _).trans (by simp [refOffsets])
  · simp

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **The bad answers of a fresh query**: at most `|L| + (|L| + 1)·18`. -/
theorem full_bad_step_le {L : Log} {q : ByteArray} (hb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst) :
    (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤
      L.length + (L.length + 1) * 18 := by
  set A := (L.map Prod.snd).toFinset
  set B := L.toFinset.biUnion fun e => winsF e.1
  set B' := winsF q
  have hA : A.card ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  have hB : B.card ≤ L.length * 18 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_winsF_le _).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have hB' : B'.card ≤ 18 := card_winsF_le q
  have hn1 : (L.map Prod.fst).Nodup := by by_contra h; exact hb (Or.inl h)
  have hn2 : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hw : ¬ WinHit L := fun h => hb (Or.inr (Or.inr h))
  have hsub : (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])) ⊆ A ∪ B ∪ B' := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_union]
    rcases ha with h1 | h2 | ⟨i, j, hij, hj, hm⟩
    · exfalso
      apply h1
      rw [List.map_append, List.nodup_append]
      refine ⟨hn1, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hq hx
    · left; left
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
          left; right
          exact Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hiL),
            mem_winsF.mpr hm⟩
        · have hi' : i = L.length := by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm
          right
          exact mem_winsF.mpr hm
  calc (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card
      ≤ (A ∪ B ∪ B').card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + B'.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ L.length + (L.length + 1) * 18 := by nlinarith

open Classical in
/-- **`full_bad_step_frac`**: below `logCap`, at most `fullBadCount` answers are bad (for any `logCap`). -/
theorem full_bad_step_frac {L : Log} {q : ByteArray} (hb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst)
    (hl : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount :=
  (full_bad_step_le hb hq).trans (by unfold fullBadCount; omega)

/-- The hash term in units of `2^-139` (`1` at `logCap = 2^96`, `152` at `logCap = 2^120`). -/
theorem full_badCount_div_le_units :
    (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount fullBadUnits
  split_ifs with h
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (logCap : ℝ≥0) ≤ 2 ^ 96 := by exact_mod_cast h
    calc ((19 * logCap : ℕ) : ℝ≥0) = (19 : ℝ≥0) * logCap := by push_cast; rfl
      _ ≤ 19 * 2 ^ 96 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 * (2 : ℝ≥0)⁻¹ ^ 139 * 2 ^ 256 := by norm_num
  · unfold logCap
    rw [div_le_iff₀ (by positivity)]
    norm_num

/-- The hash term is at most `152·2^-139` (holds for both `logCap = 2^96` and `logCap = 2^120`). -/
theorem full_badCount_div_le : (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ 152 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount logCap
  rw [div_le_iff₀ (by positivity)]
  norm_num

end Lvm.FS
