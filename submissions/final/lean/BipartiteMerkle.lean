-- 224-bit bipartite-parity Merkle truncation and 4-tag query projection (`Lvm.Bip`),
-- leaving the legacy 228-bit `TruncatedDigest`/`TruncatedMerkleBad` untouched for P17 Q-circuit compatibility.
import TruncatedMerkleBad

set_option autoImplicit false
set_option maxRecDepth 2000

/-! ## Name bridge to this tree's `LvmLog` (`Bad`/`badCount` are PR 370's `FullBad`/`fullBadCount`). -/
namespace Lvm.FS
open RecursionFast
abbrev FullBad (L : Log) : Prop := Bad L
def fullBadCount : ℕ := 2 ^ 96 + 2 ^ 116
theorem fullBadCount_eq : fullBadCount = badCount := rfl
theorem not_fullBad_nil : ¬ FullBad [] := not_bad_nil
theorem not_fullBad_of_append {L L₂ : Log} (h : ¬ FullBad (L ++ L₂)) : ¬ FullBad L := not_bad_of_append h
open Classical in
theorem full_bad_step_frac {L : Log} {q : ByteArray} (hb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst)
    (hl : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount :=
  bad_step_frac hb hq hl
end Lvm.FS

namespace Lvm.Bip

open RecursionFast
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append full_bad_step_frac)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le)
open scoped NNReal

attribute [local irreducible] Finset.univ

/-! ## 224-bit digest truncation (`trimDigest224`, clearing bytes 24..27) -/

/-- Bytes preserved by 224-bit truncation (`0..23` and `28..31`, 28 aligned bytes on the wire). -/
def kept224 (i : Fin 32) : Prop := i.val < 24 ∨ 28 ≤ i.val

instance (i : Fin 32) : Decidable (kept224 i) := by
  unfold kept224
  infer_instance

/-- Clear bytes 24..27 (the low 32 bits of the fourth little-endian 64-bit word).
Clearing a low prefix of the fourth 64-bit word preserves lexicographic word order. -/
def trimDigest224 (d : Digest) : Digest :=
  (((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set 27 0 (by decide)

/-- The 4 cleared bytes (32 bits) of a digest. -/
def trailingBytes224 (d : Digest) : Fin 4 → Fin 256 :=
  fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩

theorem trimDigest224_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest224 d) i = if kept224 i then digestEquiv d i else 0 := by
  rcases i with ⟨j, hj⟩
  rcases (show j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j < 24 ∨ 28 ≤ j by omega) with
    h | h | h | h | h | h
  · subst j; simp [trimDigest224, digestEquiv, kept224]
  · subst j; simp [trimDigest224, digestEquiv, kept224]
  · subst j; simp [trimDigest224, digestEquiv, kept224]
  · subst j; simp [trimDigest224, digestEquiv, kept224]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    simp [trimDigest224, digestEquiv, kept224, h, x24, x25, x26, x27]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    simp [trimDigest224, digestEquiv, kept224, h, x24, x25, x26, x27]

theorem trimDigest224_idempotent (d : Digest) : trimDigest224 (trimDigest224 d) = trimDigest224 d := by
  apply digestEquiv.injective
  funext i
  by_cases low : kept224 i <;> simp [trimDigest224_byte, low]

theorem restore224_injective {a b : Digest} (front : trimDigest224 a = trimDigest224 b)
    (back : trailingBytes224 a = trailingBytes224 b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases low : kept224 i
  · have hfront := congrArg (fun d => digestEquiv d i) front
    simpa only [trimDigest224_byte, ite_eq_left low] using hfront
  · have hrange : 24 ≤ i.val ∧ i.val < 28 := by
      unfold kept224 at low
      omega
    let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have hidx : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
      apply Fin.ext
      change 24 + (i.val - 24) = i.val
      omega
    have hbytes := congrFun back j
    simpa only [trailingBytes224, hidx] using hbytes

theorem card_trailing224 : Fintype.card (Fin 4 → Fin 256) = 2 ^ 32 := by
  simp

open Classical in
theorem card_trim224_fiber (target : Digest) :
    (satisfying fun a : Digest => trimDigest224 a = target).card ≤ 2 ^ 32 :=
  (card_fiber_le (A := Digest) (B := Digest) (C := Fin 4 → Fin 256)
    trimDigest224 trailingBytes224 target (fun _ _ => restore224_injective)).trans card_trailing224.le

/-- Word-level projection of the fourth 64-bit answer word for 224-bit truncation. -/
def wordLabel224 (w : BitVec 64) : BitVec 64 := (w >>> 32) <<< 32

/-! ## Four-tag query classification and bipartite Merkle queries -/

/-- Query bucket by byte length (this tree's shape B):
  * `1`: 224-bit even parity: `66` B odd-level internal nodes and tagged leaves (`237` B projected
    `Lvm6.Leaf.project` image of a 368 B row at L0, `257`/`513` B `row ++ [0x00]` at L1/L2),
  * `2`: 224-bit odd parity: `65` B even-level internal nodes,
  * `3`: everything else, answered in full (Fiat-Shamir queries and the full-digest Merkle queries of
    the untruncated P17/P17S statements: zero truncation loss).
  Tag `0` (PR 370's legacy 228-bit bucket) is never assigned here. -/
def qTagLen (n : ℕ) : Fin 4 :=
  if n = 66 ∨ n = 237 ∨ n = 257 ∨ n = 513 then 1
  else if n = 65 then 2
  else 3

def qTag (q : ByteArray) : Fin 4 := qTagLen q.size

theorem qTagLen_66 : qTagLen 66 = 1 := rfl
theorem qTagLen_237 : qTagLen 237 = 1 := rfl
theorem qTagLen_257 : qTagLen 257 = 1 := rfl
theorem qTagLen_513 : qTagLen 513 = 1 := rfl
theorem qTagLen_65 : qTagLen 65 = 2 := rfl
theorem qTagLen_ne_zero (n : ℕ) : qTagLen n ≠ 0 := by
  unfold qTagLen; split_ifs <;> decide

/-- Digest truncation corresponding to each tag bucket. -/
def trimForTag (t : Fin 4) (d : Digest) : Digest :=
  match t with
  | ⟨0, _⟩ => trimDigest d
  | ⟨1, _⟩ => trimDigest224 d
  | ⟨2, _⟩ => trimDigest224 d
  | ⟨3, _⟩ => d

theorem trimForTag_idempotent (t : Fin 4) (d : Digest) :
    trimForTag t (trimForTag t d) = trimForTag t d := by
  rcases t with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Multiproof.TruncatedMerkle.trimDigest_idempotent d
  · exact trimDigest224_idempotent d
  · exact trimDigest224_idempotent d
  · rfl

/-- Tagged projected label. -/
abbrev ProjLabel : Type := Fin 4 × Digest

/-- Tagged answer projection of a query-answer pair. -/
def projectAnswerBip (q : ByteArray) (a : Digest) : ProjLabel :=
  (qTag q, trimForTag (qTag q) a)

/-- Logical label of a log entry. -/
def logicalAnswerBip (e : ByteArray × Digest) : ProjLabel :=
  projectAnswerBip e.1 e.2

/-- Bipartite tag at height `n` above the leaf (`n = 0` leaf has tag `1`; `n = 1` has tag `2`; alternates). -/
def bipTag (n : ℕ) : Fin 4 := if n % 2 = 0 then 1 else 2

/-- Bipartite internal-node query byte length at height `n` above the leaf (`n ≥ 1`):
`65` at odd height (`level = n - 1` even), `66` at even height (`level = n - 1` odd). -/
def bipNodeSize (n : ℕ) : ℕ := if n % 2 = 1 then 65 else 66

theorem qTagLen_bipNodeSize (n : ℕ) : qTagLen (bipNodeSize (n + 1)) = bipTag (n + 1) := by
  unfold bipNodeSize bipTag
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h1, qTagLen]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h1, qTagLen]

/-- Bipartite internal-node query at `level` above the leaf (`level = 0, 1, ...`):
appends `[0x01]` (`65 B`) on even `level` and `[0x02, 0x02]` (`66 B`) on odd `level`. -/
def pathQueryBip (level : ℕ) (d sibling : Digest) (b : ℕ) : ByteArray :=
  let pair :=
    if b = 0 then (trimDigest224 d).toList ++ sibling.toList
    else sibling.toList ++ (trimDigest224 d).toList
  if level % 2 = 0 then toQ (pair ++ [1]) else toQ (pair ++ [2, 2])

@[simp] theorem pathQueryBip_size (level : ℕ) (d s : Digest) (b : ℕ) :
    (pathQueryBip level d s b).size = bipNodeSize (level + 1) := by
  unfold pathQueryBip bipNodeSize
  by_cases hl : level % 2 = 0 <;> by_cases hb : b = 0 <;>
    simp [hl, hb, show (level + 1) % 2 = 1 ↔ level % 2 = 0 by omega]

theorem qTag_pathQueryBip (level : ℕ) (d s : Digest) (b : ℕ) :
    qTag (pathQueryBip level d s b) = bipTag (level + 1) := by
  unfold qTag
  rw [pathQueryBip_size, qTagLen_bipNodeSize]

/-- 224-bit child extraction from a 65- or 66-byte internal-node query. -/
def child224 (q : ByteArray) (b : ℕ) : Digest :=
  trimDigest224 (if b = 0 then win q 0 else win q 32)

private theorem dg_toList_append_bip (d : Digest) (r : Bytes) : dg (d.toList ++ r) = d := by
  unfold dg
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

private theorem dg_drop_32_append_bip (a b : Digest) (r : Bytes) :
    dg ((a.toList ++ b.toList ++ r).drop 32) = b := by
  rw [List.append_assoc, List.drop_left' (by simp)]
  exact dg_toList_append_bip b r

theorem child224_pathQueryBip (level : ℕ) (d s : Digest) (b : ℕ) :
    child224 (pathQueryBip level d s b) b = trimDigest224 d := by
  unfold child224 pathQueryBip win
  by_cases hl : level % 2 = 0 <;> by_cases hb : b = 0 <;>
    simp only [hl, hb, ↓reduceIte, Lvm.FS.qb_toQ, List.drop_zero]
  · rw [List.append_assoc, dg_toList_append_bip, trimDigest224_idempotent]
  · rw [dg_drop_32_append_bip, trimDigest224_idempotent]
  · rw [List.append_assoc, dg_toList_append_bip, trimDigest224_idempotent]
  · rw [dg_drop_32_append_bip, trimDigest224_idempotent]

/-! ## Bipartite bad event (`BadBip`) and exact per-tag exposure counts -/

open Classical in
/-- Tagged children referenced by a Merkle internal-node query:
  * `64 B` (`P17`): tag `0` (228-bit)
  * `65 B` (`P17B` even level): tag `1` (224-bit)
  * `66 B` (`P17B` odd level): tag `2` (224-bit)
  * all other sizes: empty. -/
noncomputable def referencedBip (q : ByteArray) : Finset ProjLabel :=
  if q.size = 64 then {(0, trimDigest (win q 0)), (0, trimDigest (win q 32))}
  else if q.size = 65 then {(1, trimDigest224 (win q 0)), (1, trimDigest224 (win q 32))}
  else if q.size = 66 then {(2, trimDigest224 (win q 0)), (2, trimDigest224 (win q 32))}
  else ∅

open Classical in
/-- Digests referenced at a fixed tag `t` by a query `q`. -/
noncomputable def refDigests (t : Fin 4) (q : ByteArray) : Finset Digest :=
  if t = 0 ∧ q.size = 64 then {trimDigest (win q 0), trimDigest (win q 32)}
  else if t = 1 ∧ q.size = 65 then {trimDigest224 (win q 0), trimDigest224 (win q 32)}
  else if t = 2 ∧ q.size = 66 then {trimDigest224 (win q 0), trimDigest224 (win q 32)}
  else ∅

theorem mem_referencedBip_iff {t : Fin 4} {d : Digest} {q : ByteArray} :
    (t, d) ∈ referencedBip q ↔ d ∈ refDigests t q := by
  classical
  rcases t with ⟨v, hv⟩
  unfold referencedBip refDigests
  by_cases h64 : q.size = 64
  · rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [h64]
  · by_cases h65 : q.size = 65
    · rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [h64, h65]
    · by_cases h66 : q.size = 66
      · rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [h64, h65, h66]
      · simp [h64, h65, h66]

theorem card_refDigests_le (t : Fin 4) (q : ByteArray) : (refDigests t q).card ≤ 2 := by
  classical
  unfold refDigests
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

theorem mem_referencedBip_pathQueryBip (level : ℕ) (d s : Digest) (b : ℕ) :
    (bipTag level, trimDigest224 d) ∈ referencedBip (pathQueryBip level d s b) := by
  classical
  have hc := child224_pathQueryBip level d s b
  unfold child224 at hc
  unfold referencedBip bipTag
  rw [pathQueryBip_size]
  unfold bipNodeSize
  by_cases hl : level % 2 = 0
  · have h1 : (level + 1) % 2 = 1 := by omega
    simp only [hl, h1, ↓reduceIte, show (65 : ℕ) ≠ 64 by decide, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, true_and]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte] at hc ⊢
      exact Or.inl hc.symm
    · simp only [hb, ↓reduceIte] at hc ⊢
      exact Or.inr hc.symm
  · have h1 : (level + 1) % 2 = 0 := by omega
    simp only [hl, h1, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, show (66 : ℕ) ≠ 64 by decide,
      show (66 : ℕ) ≠ 65 by decide, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte] at hc ⊢
      exact Or.inl hc.symm
    · simp only [hb, ↓reduceIte] at hc ⊢
      exact Or.inr hc.symm

/-- A later entry's tagged projected label hits a label referenced earlier or by itself. -/
def ChildHitBip (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (hij : i ≤ j) (hj : j < L.length),
    logicalAnswerBip L[j] ∈ referencedBip (L[i]'(by omega)).1

/-- Tagged projected bad event: duplicate tagged label or tagged child hit. -/
def ProjectedBadBip (L : Log) : Prop := ¬ (L.map logicalAnswerBip).Nodup ∨ ChildHitBip L

/-- Full bad event for the bipartite 224-bit + P17 228-bit compiler. -/
def BadBip (L : Log) : Prop := FullBad L ∨ ProjectedBadBip L

theorem not_projectedBadBip_nil : ¬ ProjectedBadBip [] := by
  rintro (h | ⟨i, j, -, hj, -⟩)
  · exact h List.nodup_nil
  · simp at hj

theorem not_badBip_nil : ¬ BadBip [] :=
  fun h => h.elim not_fullBad_nil not_projectedBadBip_nil

theorem not_projectedBadBip_of_append {L suffix : Log} (h : ¬ ProjectedBadBip (L ++ suffix)) :
    ¬ ProjectedBadBip L := by
  rintro (dup | ⟨i, j, hij, hj, hit⟩)
  · apply h; left; rw [List.map_append]; exact fun nd => dup nd.of_append_left
  · have hi : i < L.length := hij.trans_lt hj
    apply h; right
    refine ⟨i, j, hij, by simp only [List.length_append]; omega, ?_⟩
    rwa [List.getElem_append_left hj, List.getElem_append_left hi]

theorem not_badBip_of_append {L suffix : Log} (h : ¬ BadBip (L ++ suffix)) : ¬ BadBip L :=
  fun pref => pref.elim
    (not_fullBad_of_append (fun f => h (Or.inl f)))
    (not_projectedBadBip_of_append (fun p => h (Or.inr p)))

/-- Count of tag-1 (`P17B` even-parity) queries in the log. -/
def m0 (L : Log) : ℕ := (L.filter fun e => decide (qTag e.1 = 1)).length

/-- Count of tag-2 (`P17B` odd-parity) queries in the log. -/
def m1 (L : Log) : ℕ := (L.filter fun e => decide (qTag e.1 = 2)).length

@[simp] theorem m0_nil : m0 [] = 0 := rfl
@[simp] theorem m1_nil : m1 [] = 0 := rfl

theorem m0_snoc (L : Log) (q : ByteArray) (a : Digest) :
    m0 (L ++ [(q, a)]) = m0 L + if qTag q = 1 then 1 else 0 := by
  unfold m0
  rw [List.filter_append, List.length_append]
  by_cases h : qTag q = 1 <;> simp [h]

theorem m1_snoc (L : Log) (q : ByteArray) (a : Digest) :
    m1 (L ++ [(q, a)]) = m1 L + if qTag q = 2 then 1 else 0 := by
  unfold m1
  rw [List.filter_append, List.length_append]
  by_cases h : qTag q = 2 <;> simp [h]

theorem m0_add_m1_le (L : Log) : m0 L + m1 L ≤ L.length := by
  induction L with
  | nil => simp [m0, m1]
  | cons e t ih =>
    unfold m0 m1 at ih ⊢
    by_cases h1 : qTag e.1 = 1
    · have h2 : qTag e.1 ≠ 2 := by rw [h1]; decide
      simp [h1, h2]; omega
    · by_cases h2 : qTag e.1 = 2
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := filter_length_le_of_imp p q h xs
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases q x <;> simp <;> omega
    · have hq := h x hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega

open Classical in
/-- Digests exposed at tag `t` by a log `L` and fresh query `q`. -/
noncomputable def exposedTag (t : Fin 4) (L : Log) (q : ByteArray) : Finset Digest :=
  (((L.filter fun e => decide (qTag e.1 = t)).map fun e => trimForTag t e.2).toFinset ∪
    (L.filter fun e => decide (
      (t = 0 ∧ e.1.size = 64) ∨ (t = 1 ∧ e.1.size = 65) ∨ (t = 2 ∧ e.1.size = 66))).toFinset.biUnion
      fun e => refDigests t e.1) ∪ refDigests t q

open Classical in
theorem projectedBadBip_snoc_exposed {L : Log} {q : ByteArray} {a : Digest}
    (old : ¬ ProjectedBadBip L) (new : ProjectedBadBip (L ++ [(q, a)])) :
    trimForTag (qTag q) a ∈ exposedTag (qTag q) L q := by
  unfold exposedTag
  simp only [Finset.mem_union]
  rcases new with dup | ⟨i, j, hij, hj, hit⟩
  · left; left
    by_contra miss
    apply dup
    rw [List.map_append, List.nodup_append]
    refine ⟨Classical.byContradiction (fun h => old (Or.inl h)), by simp, ?_⟩
    intro x hx y hy xy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy; subst xy
    obtain ⟨e, he, hle⟩ := List.mem_map.mp hx
    have htag : qTag e.1 = qTag q := congrArg Prod.fst hle
    have htr : trimForTag (qTag q) e.2 = trimForTag (qTag q) a := by
      have h2 := congrArg Prod.snd hle
      simpa only [logicalAnswerBip, projectAnswerBip, htag] using h2
    apply miss
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true htag⟩, htr⟩
  · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases oldAns : j < L.length
    · have hi : i < L.length := hij.trans_lt oldAns
      apply (old (Or.inr ⟨i, j, hij, oldAns, ?_⟩)).elim
      rwa [List.getElem_append_left oldAns, List.getElem_append_left hi] at hit
    · have hlast : j = L.length := by omega
      subst j
      rw [List.getElem_concat_length rfl] at hit
      change (qTag q, trimForTag (qTag q) a) ∈ _ at hit
      rw [mem_referencedBip_iff] at hit
      by_cases oldQ : i < L.length
      · rw [List.getElem_append_left oldQ] at hit
        left; right
        have hpred : (qTag q = 0 ∧ L[i].1.size = 64) ∨ (qTag q = 1 ∧ L[i].1.size = 65) ∨
            (qTag q = 2 ∧ L[i].1.size = 66) := by
          unfold refDigests at hit
          split_ifs at hit with h0 h1 h2
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · simp at hit
        exact Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.getElem_mem oldQ, decide_eq_true hpred⟩), hit⟩
      · have hil : i = L.length := by omega
        subst i
        rw [List.getElem_concat_length rfl] at hit
        exact Or.inr hit

open Classical in
theorem card_badBip_tag0 {L : Log} {q : ByteArray} (old : ¬ BadBip L)
    (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) (ht : qTag q = 0) :
    (satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card ≤ fullBadCount + 3 * 2 ^ 124 := by
  let regular : Finset Digest := satisfying fun a => FullBad (L ++ [(q, a)])
  let extra : Finset Digest := satisfying fun a => ProjectedBadBip (L ++ [(q, a)])
  have hboth : (satisfying fun a : Digest => BadBip (L ++ [(q, a)])) = regular ∪ extra := by
    ext a; simp only [mem_satisfying, Finset.mem_union, regular, extra, BadBip]
  have hreg : regular.card ≤ fullBadCount := by
    change (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount
    exact full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen
  have hexp : (exposedTag 0 L q).card ≤ 3 * 2 ^ 96 := by
    unfold exposedTag
    have h1 : (((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimForTag 0 e.2).toFinset).card ≤ L.length := by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map]
      exact List.length_filter_le _ _
    have h2 : ((L.filter fun e => decide ((0 : Fin 4) = 0 ∧ e.1.size = 64 ∨ (0 : Fin 4) = 1 ∧ e.1.size = 65 ∨
        (0 : Fin 4) = 2 ∧ e.1.size = 66)).toFinset.biUnion fun e => refDigests 0 e.1).card ≤ L.length * 2 := by
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_refDigests_le 0 e.1).trans ?_
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (List.length_filter_le _ _))
    have h3 : (refDigests 0 q).card ≤ 2 := card_refDigests_le 0 q
    have hu1 := Finset.card_union_le
      (((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimForTag 0 e.2).toFinset)
      ((L.filter fun e => decide ((0 : Fin 4) = 0 ∧ e.1.size = 64 ∨ (0 : Fin 4) = 1 ∧ e.1.size = 65 ∨
        (0 : Fin 4) = 2 ∧ e.1.size = 66)).toFinset.biUnion fun e => refDigests 0 e.1)
    have hu2 := Finset.card_union_le
      ((((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimForTag 0 e.2).toFinset) ∪
        ((L.filter fun e => decide ((0 : Fin 4) = 0 ∧ e.1.size = 64 ∨ (0 : Fin 4) = 1 ∧ e.1.size = 65 ∨
          (0 : Fin 4) = 2 ∧ e.1.size = 66)).toFinset.biUnion fun e => refDigests 0 e.1))
      (refDigests 0 q)
    unfold logCap at hlen
    omega
  have hext : extra.card ≤ 3 * 2 ^ 124 := by
    have hsub : extra ⊆ satisfying fun a : Digest => trimDigest a ∈ exposedTag 0 L q := by
      intro a ha
      rw [mem_satisfying]
      have h := projectedBadBip_snoc_exposed (fun p => old (Or.inr p)) ((mem_satisfying _ a).mp ha)
      rwa [ht] at h
    calc extra.card ≤ (satisfying fun a : Digest => trimDigest a ∈ exposedTag 0 L q).card :=
          Finset.card_le_card hsub
      _ ≤ (exposedTag 0 L q).card * 2 ^ 28 :=
          card_filter_mem_le trimDigest (exposedTag 0 L q) (2 ^ 28) card_trim_fiber
      _ ≤ (3 * 2 ^ 96) * 2 ^ 28 := Nat.mul_le_mul_right _ hexp
      _ = 3 * 2 ^ 124 := by norm_num
  rw [hboth]
  exact (Finset.card_union_le regular extra).trans (Nat.add_le_add hreg hext)

open Classical in
theorem card_badBip_tag1 {L : Log} {q : ByteArray} (old : ¬ BadBip L)
    (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) (ht : qTag q = 1) :
    (satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card ≤
      fullBadCount + (m0 L + 2 * m1 L) * 2 ^ 32 := by
  let regular : Finset Digest := satisfying fun a => FullBad (L ++ [(q, a)])
  let extra : Finset Digest := satisfying fun a => ProjectedBadBip (L ++ [(q, a)])
  have hboth : (satisfying fun a : Digest => BadBip (L ++ [(q, a)])) = regular ∪ extra := by
    ext a; simp only [mem_satisfying, Finset.mem_union, regular, extra, BadBip]
  have hreg : regular.card ≤ fullBadCount := by
    change (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount
    exact full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen
  have hown : refDigests 1 q = ∅ := by
    have hne : q.size ≠ 65 := by
      intro h65; unfold qTag at ht; rw [h65] at ht; exact absurd ht (by decide)
    unfold refDigests; simp [hne]
  have hexp : (exposedTag 1 L q).card ≤ m0 L + 2 * m1 L := by
    unfold exposedTag
    rw [hown, Finset.union_empty]
    have h1 : (((L.filter fun e => decide (qTag e.1 = 1)).map fun e => trimForTag 1 e.2).toFinset).card ≤ m0 L := by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map]; rfl
    have h2 : ((L.filter fun e => decide ((1 : Fin 4) = 0 ∧ e.1.size = 64 ∨ (1 : Fin 4) = 1 ∧ e.1.size = 65 ∨
        (1 : Fin 4) = 2 ∧ e.1.size = 66)).toFinset.biUnion fun e => refDigests 1 e.1).card ≤ 2 * m1 L := by
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_refDigests_le 1 e.1).trans ?_
      rw [Nat.mul_comm]
      refine Nat.mul_le_mul_left 2 ((List.toFinset_card_le _).trans ?_)
      exact filter_length_le_of_imp _ _ (fun e he => by
        simp only [decide_eq_true_eq] at he ⊢
        rcases he with ⟨h0, _⟩ | ⟨_, h65⟩ | ⟨h2, _⟩
        · exact absurd h0 (by decide)
        · unfold qTag; rw [h65]; rfl
        · exact absurd h2 (by decide)) L
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hext : extra.card ≤ (m0 L + 2 * m1 L) * 2 ^ 32 := by
    have hsub : extra ⊆ satisfying fun a : Digest => trimDigest224 a ∈ exposedTag 1 L q := by
      intro a ha
      rw [mem_satisfying]
      have h := projectedBadBip_snoc_exposed (fun p => old (Or.inr p)) ((mem_satisfying _ a).mp ha)
      rwa [ht] at h
    calc extra.card ≤ (satisfying fun a : Digest => trimDigest224 a ∈ exposedTag 1 L q).card :=
          Finset.card_le_card hsub
      _ ≤ (exposedTag 1 L q).card * 2 ^ 32 :=
          card_filter_mem_le trimDigest224 (exposedTag 1 L q) (2 ^ 32) card_trim224_fiber
      _ ≤ (m0 L + 2 * m1 L) * 2 ^ 32 := Nat.mul_le_mul_right _ hexp
  rw [hboth]
  exact (Finset.card_union_le regular extra).trans (Nat.add_le_add hreg hext)

open Classical in
theorem card_badBip_tag2 {L : Log} {q : ByteArray} (old : ¬ BadBip L)
    (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) (ht : qTag q = 2) :
    (satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card ≤
      fullBadCount + (m1 L + 2 * m0 L) * 2 ^ 32 := by
  let regular : Finset Digest := satisfying fun a => FullBad (L ++ [(q, a)])
  let extra : Finset Digest := satisfying fun a => ProjectedBadBip (L ++ [(q, a)])
  have hboth : (satisfying fun a : Digest => BadBip (L ++ [(q, a)])) = regular ∪ extra := by
    ext a; simp only [mem_satisfying, Finset.mem_union, regular, extra, BadBip]
  have hreg : regular.card ≤ fullBadCount := by
    change (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount
    exact full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen
  have hown : refDigests 2 q = ∅ := by
    have hne : q.size ≠ 66 := by
      intro h66; unfold qTag at ht; rw [h66] at ht; exact absurd ht (by decide)
    unfold refDigests; simp [hne]
  have hexp : (exposedTag 2 L q).card ≤ m1 L + 2 * m0 L := by
    unfold exposedTag
    rw [hown, Finset.union_empty]
    have h1 : (((L.filter fun e => decide (qTag e.1 = 2)).map fun e => trimForTag 2 e.2).toFinset).card ≤ m1 L := by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map]; rfl
    have h2 : ((L.filter fun e => decide ((2 : Fin 4) = 0 ∧ e.1.size = 64 ∨ (2 : Fin 4) = 1 ∧ e.1.size = 65 ∨
        (2 : Fin 4) = 2 ∧ e.1.size = 66)).toFinset.biUnion fun e => refDigests 2 e.1).card ≤ 2 * m0 L := by
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_refDigests_le 2 e.1).trans ?_
      rw [Nat.mul_comm]
      refine Nat.mul_le_mul_left 2 ((List.toFinset_card_le _).trans ?_)
      exact filter_length_le_of_imp _ _ (fun e he => by
        simp only [decide_eq_true_eq] at he ⊢
        rcases he with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h66⟩
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
        · unfold qTag; rw [h66]; rfl) L
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hext : extra.card ≤ (m1 L + 2 * m0 L) * 2 ^ 32 := by
    have hsub : extra ⊆ satisfying fun a : Digest => trimDigest224 a ∈ exposedTag 2 L q := by
      intro a ha
      rw [mem_satisfying]
      have h := projectedBadBip_snoc_exposed (fun p => old (Or.inr p)) ((mem_satisfying _ a).mp ha)
      rwa [ht] at h
    calc extra.card ≤ (satisfying fun a : Digest => trimDigest224 a ∈ exposedTag 2 L q).card :=
          Finset.card_le_card hsub
      _ ≤ (exposedTag 2 L q).card * 2 ^ 32 :=
          card_filter_mem_le trimDigest224 (exposedTag 2 L q) (2 ^ 32) card_trim224_fiber
      _ ≤ (m1 L + 2 * m0 L) * 2 ^ 32 := Nat.mul_le_mul_right _ hexp
  rw [hboth]
  exact (Finset.card_union_le regular extra).trans (Nat.add_le_add hreg hext)

open Classical in
/-- On a tag-3 (Fiat-Shamir) query, `ProjectedBadBip` cannot trigger without `FullBad`! -/
theorem card_badBip_tag3 {L : Log} {q : ByteArray} (old : ¬ BadBip L)
    (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) (ht : qTag q = 3) :
    (satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card ≤ fullBadCount := by
  have hsub : (satisfying fun a : Digest => BadBip (L ++ [(q, a)])) ⊆
      (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)])) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (mem_satisfying _ a).mp ha with hf | hp
    · exact hf
    · have hex := projectedBadBip_snoc_exposed (fun p => old (Or.inr p)) hp
      rw [ht] at hex
      unfold exposedTag at hex
      have hown : refDigests 3 q = ∅ := by unfold refDigests; simp
      have href : (L.filter fun e => decide ((3 : Fin 4) = 0 ∧ e.1.size = 64 ∨ (3 : Fin 4) = 1 ∧ e.1.size = 65 ∨
          (3 : Fin 4) = 2 ∧ e.1.size = 66)) = [] := by
        simp [List.filter_eq_nil_iff]
      rw [hown, href, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty, Finset.union_empty,
        List.mem_toFinset] at hex
      obtain ⟨e, he, hea⟩ := List.mem_map.mp hex
      have heL : e ∈ L := (List.mem_filter.mp he).1
      change e.2 = a at hea
      right; left
      intro hnd
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 e.2 (List.mem_map.mpr ⟨e, heL, rfl⟩) a (by simp) hea
  exact (Finset.card_le_card hsub).trans (full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen)

/-! ## Quadratic-compensated disjoint-query potential `P2` -/

/-- Exact integer numerator of the bipartite quadratic potential (`N = logCap = 2^96`). -/
def P2Num (a b : ℕ) : ℕ := 3 * logCap * (a + b) - (2 * a * a + 2 * b * b + 8 * a * b)

theorem P2Num_le_3N {a b : ℕ} (h : a + b ≤ logCap) :
    2 * a * a + 2 * b * b + 8 * a * b ≤ 3 * logCap * (a + b) := by
  have h1 : 2 * a * a + 2 * b * b + 8 * a * b ≤ 3 * (a + b) * (a + b) := by
    by_cases hab : a ≤ b
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have eq : 2 * a * a + 2 * (a + d) * (a + d) + 8 * a * (a + d) + d * d =
          3 * (a + (a + d)) * (a + (a + d)) := by ring
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hab)
      have eq : 2 * (b + d) * (b + d) + 2 * b * b + 8 * (b + d) * b + d * d =
          3 * (b + d + b) * (b + d + b) := by ring
      omega
  have h2 : 3 * (a + b) * (a + b) ≤ 3 * logCap * (a + b) := by
    rw [mul_assoc 3 (a + b), mul_assoc 3 logCap]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (a + b) h)
  exact h1.trans h2

/-- Quadratic-compensated potential term in `ℝ≥0` (`P2Num a b / (4 * 2^224)`). -/
noncomputable def P2 (a b : ℕ) : ℝ≥0 := (P2Num a b : ℝ≥0) / (4 * (2 : ℝ≥0) ^ 224)

@[simp] theorem P2_zero : P2 0 0 = 0 := by
  simp [P2, P2Num]

theorem P2_step_left_real {a b : ℕ} (h : a + b < logCap) :
    ((a + 2 * b) * 2 ^ 32 : ℝ) + (2 : ℝ) ^ 256 * ((P2 (a + 1) b : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ 256 * ((P2 a b : ℝ≥0) : ℝ) + (2 : ℝ) ^ 30 * (3 * (logCap : ℝ) - 2) := by
  have hle1 : 2 * a * a + 2 * b * b + 8 * a * b ≤ 3 * logCap * (a + b) :=
    P2Num_le_3N (by omega)
  have hle2 : 2 * (a + 1) * (a + 1) + 2 * b * b + 8 * (a + 1) * b ≤ 3 * logCap * ((a + 1) + b) :=
    P2Num_le_3N (by omega)
  have hcast1 : ((P2Num a b : ℕ) : ℝ) =
      3 * (logCap : ℝ) * (a + b) - (2 * a * a + 2 * b * b + 8 * a * b) := by
    unfold P2Num
    rw [Nat.cast_sub hle1]
    push_cast
    ring
  have hcast2 : ((P2Num (a + 1) b : ℕ) : ℝ) =
      3 * (logCap : ℝ) * ((a + 1) + b) - (2 * (a + 1) * (a + 1) + 2 * b * b + 8 * (a + 1) * b) := by
    unfold P2Num
    rw [Nat.cast_sub hle2]
    push_cast
    ring
  have hmul : ∀ x : ℝ, (2 : ℝ) ^ 256 * (x / (4 * (2 : ℝ) ^ 224)) = (2 : ℝ) ^ 30 * x := fun x => by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) x, mul_assoc]
    have hp : (2 : ℝ) ^ 256 * (4 * (2 : ℝ) ^ 224)⁻¹ = (2 : ℝ) ^ 30 := by norm_num
    rw [hp, mul_comm]
  simp only [P2, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hmul, hmul, hcast1, hcast2]
  ring

theorem P2_step_right_real {a b : ℕ} (h : a + b < logCap) :
    ((b + 2 * a) * 2 ^ 32 : ℝ) + (2 : ℝ) ^ 256 * ((P2 a (b + 1) : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ 256 * ((P2 a b : ℝ≥0) : ℝ) + (2 : ℝ) ^ 30 * (3 * (logCap : ℝ) - 2) := by
  have hle1 : 2 * a * a + 2 * b * b + 8 * a * b ≤ 3 * logCap * (a + b) :=
    P2Num_le_3N (by omega)
  have hle2 : 2 * a * a + 2 * (b + 1) * (b + 1) + 8 * a * (b + 1) ≤ 3 * logCap * (a + (b + 1)) :=
    P2Num_le_3N (by omega)
  have hcast1 : ((P2Num a b : ℕ) : ℝ) =
      3 * (logCap : ℝ) * (a + b) - (2 * a * a + 2 * b * b + 8 * a * b) := by
    unfold P2Num
    rw [Nat.cast_sub hle1]
    push_cast
    ring
  have hcast2 : ((P2Num a (b + 1) : ℕ) : ℝ) =
      3 * (logCap : ℝ) * (a + (b + 1)) - (2 * a * a + 2 * (b + 1) * (b + 1) + 8 * a * (b + 1)) := by
    unfold P2Num
    rw [Nat.cast_sub hle2]
    push_cast
    ring
  have hmul : ∀ x : ℝ, (2 : ℝ) ^ 256 * (x / (4 * (2 : ℝ) ^ 224)) = (2 : ℝ) ^ 30 * x := fun x => by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) x, mul_assoc]
    have hp : (2 : ℝ) ^ 256 * (4 * (2 : ℝ) ^ 224)⁻¹ = (2 : ℝ) ^ 30 := by norm_num
    rw [hp, mul_comm]
  simp only [P2, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hmul, hmul, hcast1, hcast2]
  ring

end Lvm.Bip
