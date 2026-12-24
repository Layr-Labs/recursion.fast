-- Milestone B2 (part 1): 4-ary `lv = 6` `FullMerkleLog` instantiation (`FullBad4`, `K_ref = 18 <= 2^8`,
-- `fullBadUnits4 = 1` at `2^96` / `152` at `2^120`), 4-ary `133 B` Merkle node & path verification (`openN4`,
-- 2-bit child selector per level, `4` chunks of `16` cap roots = `544 B`/chunk with `.B` flush, first-preimage
-- binding under `¬ FullBad4 L`), and 3-mode `VInner4_2220` header/schedule (`b = 0` leaf, `b = 1` comb node,
-- `b = 2` tree-free pure binary node for Step 15 giving `3,848 <= 4,096` Step-16 sponge rows!).
import PackedBundle0214Part1
import PackedBundle0078
import PackedBundle0125

set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast LeanVM.Parameters Lvm.FS Lvm6.TwoLevel
open scoped NNReal ENNReal

/-! ## 1. 4-ary `lv = 6` `FullMerkleLog` instantiation (`K_ref = 18 <= 2^8`, `2^96` & `2^120`) -/

/-- `v` is one of the `K_ref = 18` structured 32-byte reference windows (`refOffsets4Ary q.size`) of
a query `q` of at most `queryCap` bytes. Covers:
* offset `0`: FS previous state `st`, continuation draw, 4-ary child `0`;
* offsets `32, 64, 96`: 4-ary children `1, 2, 3`, and cap-chunk roots `0..2`;
* offsets `128..512` (step `32`): cap-chunk roots `3..15` in every `544 B` cap-chunk absorb;
* offset `n - 40`: `lv = 0` cap digest immediately before an 8-byte `.G` nonce. -/
def InWins4 (v : Digest) (q : ByteArray) : Prop :=
  q.size ≤ queryCap ∧ ∃ k ∈ refOffsets4Ary q.size, k + 32 ≤ q.size ∧ v = win q k

/-- Window hit for 4-ary `lv = 6` chunked logs: an answer matches a structured reference window of
an earlier or current query. -/
def WinHit4 (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (_hij : i ≤ j) (hj : j < L.length), InWins4 L[j].2 (L[i]'(by omega)).1

/-- Bad events of a 4-ary `lv = 6` log: repeated query, digest collision, or structured window hit. -/
def FullBad4 (L : Log) : Prop :=
  ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup ∨ WinHit4 L

/-- Bad-answer ceiling below query cap `cap`: `|L| + (|L| + 1) * 18 <= 19 * cap`. -/
def fullBadCount4 (cap : ℕ) : ℕ := (1 + kRef4Ary) * cap

/-- First-class `LogCapProfile` for `VInner4` at `logCap = 2^96` (`K_ref = 18`, `fullBadUnits = 1`, `epsIBNum = 2046`). -/
def profile4_96 : LogCapProfile where
  logCapBits   := 96
  topBytes     := 32
  innerBytes   := 32
  kRefFull     := kRef4Ary
  fullBadUnits := fullBadUnits4_96
  epsIBNum     := epsIBNum4_96

/-- First-class `LogCapProfile` for `VInner4` at `logCap = 2^120` (`K_ref = 18`, `fullBadUnits = 152`, `epsIBNum = 1895`). -/
def profile4_120 : LogCapProfile where
  logCapBits   := 120
  topBytes     := 32
  innerBytes   := 32
  kRefFull     := kRef4Ary
  fullBadUnits := fullBadUnits4_120
  epsIBNum     := epsIBNum4_120

theorem profile4_96_ledger_ok  : profile4_96.ledgerOK = true  := by decide
theorem profile4_120_ledger_ok : profile4_120.ledgerOK = true := by decide

theorem not_fullBad4_nil : ¬ FullBad4 [] := by
  rintro (h | h | ⟨i, j, -, hj, -⟩)
  · exact h List.nodup_nil
  · exact h List.nodup_nil
  · simp at hj

theorem not_fullBad4_of_append {L L₂ : Log} (h : ¬ FullBad4 (L ++ L₂)) : ¬ FullBad4 L := by
  rintro (h1 | h2 | ⟨i, j, hij, hj, hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i, j, hij, by simp; (clear * - hj; omega), ?_⟩))
    rwa [List.getElem_append_left hj, List.getElem_append_left (by (clear * - i L j hij hj; omega))]

/-- The structured reference windows of a query as a finite set (`card <= 18`). -/
def winsF4 (q : ByteArray) : Finset Digest :=
  if q.size ≤ queryCap then
    ((refOffsets4Ary q.size).filter fun k => decide (k + 32 ≤ q.size)).toFinset.image (win q)
  else ∅

theorem mem_winsF4 {v : Digest} {q : ByteArray} : v ∈ winsF4 q ↔ InWins4 v q := by
  unfold winsF4 InWins4
  split_ifs with h
  · simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨hmem, hk⟩, rfl⟩; exact ⟨h, k, hmem, hk, rfl⟩
    · rintro ⟨-, k, hmem, hk, rfl⟩; exact ⟨k, ⟨hmem, hk⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', -⟩; exact h h'

theorem card_winsF4_le (q : ByteArray) : (winsF4 q).card ≤ kRef4Ary := by
  unfold winsF4
  split_ifs with h
  · refine Finset.card_image_le.trans ?_
    refine (List.toFinset_card_le _).trans ?_
    exact (List.length_filter_le _ _).trans (by rw [refOffsets4Ary_length])
  · simp

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **Per-query bad-answer count for 4-ary `lv = 6` logs**: at most `|L| + (|L| + 1) * 18`. -/
theorem full_bad4_step_le {L : Log} {q : ByteArray} (hb : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst) :
    (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])).card ≤
      L.length + (L.length + 1) * kRef4Ary := by
  set A := (L.map Prod.snd).toFinset
  set B := L.toFinset.biUnion fun e => winsF4 e.1
  set B' := winsF4 q
  have hA : A.card ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  have hB : B.card ≤ L.length * kRef4Ary :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_winsF4_le _).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have hB' : B'.card ≤ kRef4Ary := card_winsF4_le q
  have hn1 : (L.map Prod.fst).Nodup := by by_contra h; exact hb (Or.inl h)
  have hn2 : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hw : ¬ WinHit4 L := fun h => hb (Or.inr (Or.inr h))
  have hsub : (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])) ⊆ A ∪ B ∪ B' := by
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
            mem_winsF4.mpr hm⟩
        · have hi' : i = L.length := by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm
          right
          exact mem_winsF4.mpr hm
  calc (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])).card
      ≤ (A ∪ B ∪ B').card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + B'.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ L.length + (L.length + 1) * kRef4Ary := by unfold kRef4Ary at *; nlinarith

open Classical in
/-- Below query cap `cap`, at most `fullBadCount4 cap = 19 * cap` answers to a fresh query trigger `FullBad4`. -/
theorem full_bad4_step_frac {cap : ℕ} {L : Log} {q : ByteArray}
    (hb : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst) (hl : L.length < cap) :
    (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])).card ≤ fullBadCount4 cap :=
  (full_bad4_step_le hb hq).trans (by unfold fullBadCount4 kRef4Ary; omega)

/-- Exact hash-error fraction at `logCap = 2^96`: `19 * 2^96 / 2^256 <= 1 * 2^-139`. -/
theorem full_bad4_div_le_96 :
    (fullBadCount4 (2 ^ 96) : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount4 kRef4Ary fullBadUnits4_96
  rw [div_le_iff₀ (by positivity)]
  norm_num

/-- Exact hash-error fraction at `logCap = 2^120`: `19 * 2^120 / 2^256 <= 152 * 2^-139`. -/
theorem full_bad4_div_le_120 :
    (fullBadCount4 (2 ^ 120) : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount4 kRef4Ary fullBadUnits4_120
  rw [div_le_iff₀ (by positivity)]
  norm_num

/-- Active contract `logCap` hash-error bound (holds whether `logCap = 2^96` or `logCap = 2^120`). -/
theorem full_bad4_div_le_active :
    (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256 ≤
      (if logCap ≤ 2 ^ 96 then (fullBadUnits4_96 : ℝ≥0) else (fullBadUnits4_120 : ℝ≥0)) *
        (2 : ℝ≥0)⁻¹ ^ 139 := by
  split_ifs with h
  · have h1 : (fullBadCount4 logCap : ℝ≥0) ≤ fullBadCount4 (2 ^ 96) := by
      unfold fullBadCount4; exact_mod_cast Nat.mul_le_mul_left _ h
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans full_bad4_div_le_96
  · unfold fullBadCount4 kRef4Ary fullBadUnits4_120 logCap
    rw [div_le_iff₀ (by positivity)]
    norm_num

/-! ## 2. 4-ary `32 B` (`133 B`) Merkle node, chunked `544 B` cap absorb & path verification -/

/-- 5-byte domain/position header for a 4-ary internal node (`[0x40 + tree, b0, b1, b2, b3]`, `length = 5`). -/
def hdr5Node4 (tree depth idx : ℕ) : Bytes :=
  let tag := ((0x40 + (tree % 4)) % 256).toUInt8
  let nid := (depth % 16) * 2 ^ 28 + (idx % 2 ^ 28)
  [tag, (nid % 256).toUInt8, ((nid / 256) % 256).toUInt8,
        ((nid / 65536) % 256).toUInt8, ((nid / 16777216) % 256).toUInt8]

theorem hdr5Node4_length (tree depth idx : ℕ) : (hdr5Node4 tree depth idx).length = 5 := rfl

/-- Arrange `cur` into 4-ary child slot `slot % 4 ∈ {0, 1, 2, 3}` alongside three sibling digests
`(s0, s1, s2)` in ascending order of the remaining slots. -/
def children4 (slot : ℕ) (cur s0 s1 s2 : Digest) : List Digest :=
  match slot % 4 with
  | 0 => [cur, s0, s1, s2]
  | 1 => [s0, cur, s1, s2]
  | 2 => [s0, s1, cur, s2]
  | _ => [s0, s1, s2, cur]

/-- Exact `133 B` 4-ary internal Merkle node query: `c0 ‖ c1 ‖ c2 ‖ c3 ‖ hdr5Node4`. -/
def nodeQuery4 (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) : ByteArray :=
  let cs := children4 slot cur s0 s1 s2
  toQ (cs.flatMap Vector.toList ++ hdr5Node4 tree depth idx)

theorem nodeQuery4_size (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) :
    (nodeQuery4 tree depth idx slot cur s0 s1 s2).size = nodePayloadBytes4 := by
  unfold nodeQuery4 children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 | 1 | 2 | 3 => simp [hdr5Node4, nodePayloadBytes4]
  | k + 4 => omega

private theorem dg_append_left (d : Digest) (rest : Bytes) : dg (d.toList ++ rest) = d := by
  ext i hi
  simp [dg, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < d.toList.length by simpa using hi), hi]

private theorem drop_32_digest (d : Digest) (rest : Bytes) : (d.toList ++ rest).drop 32 = rest := by
  rw [List.drop_append_of_le_length (by simp)]
  simp

/-- The 32-byte window at offset `32 * (slot % 4)` of `nodeQuery4` is `cur`. -/
theorem nodeQuery4_win_cur (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) :
    win (nodeQuery4 tree depth idx slot cur s0 s1 s2) (32 * (slot % 4)) = cur := by
  unfold win nodeQuery4 children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 =>
    simp [dg_append_left]
  | 1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, qb_toQ,
      Nat.mul_one, drop_32_digest, dg_append_left]
  | 2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, qb_toQ]
    rw [show (32 * 2 : ℕ) = 32 + 32 by decide, ← List.drop_drop, drop_32_digest, drop_32_digest, dg_append_left]
  | 3 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, qb_toQ]
    rw [show (32 * 3 : ℕ) = 32 + (32 + 32) by decide, ← List.drop_drop, ← List.drop_drop,
      drop_32_digest, drop_32_digest, drop_32_digest, dg_append_left]
  | k + 4 => omega

/-- Every 4-ary child (`slot % 4 ∈ {0, 1, 2, 3}`) of a `133 B` internal node query is tracked by `InWins4`. -/
theorem inWins4_nodeQuery4 (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) :
    InWins4 cur (nodeQuery4 tree depth idx slot cur s0 s1 s2) := by
  have hsz := nodeQuery4_size tree depth idx slot cur s0 s1 s2
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨by rw [hsz]; decide, 32 * (slot % 4), ?_, ?_, (nodeQuery4_win_cur ..).symm⟩
  · match h : slot % 4 with
    | 0 | 1 | 2 | 3 => simp [refOffsets4Ary]
    | k + 4 => omega
  · rw [hsz]; unfold nodePayloadBytes4; omega

/-- Chunked cap-absorb query (`32 B` prev FS state `st` + `512 B` = `16` cap roots = `544 B`). -/
def capChunkQuery4 (st : Digest) (chunk : ByteArray) : ByteArray :=
  Lvm.digestBytes st ++ chunk

theorem capChunkQuery4_size (st : Digest) {chunk : ByteArray} (h : chunk.size = 32 * capChunkRoots4) :
    (capChunkQuery4 st chunk).size = capChunkQueryBytes4 := by
  unfold capChunkQuery4 capChunkQueryBytes4
  have hst : (Lvm.digestBytes st).size = 32 := st.size_toArray
  rw [ByteArray.size_append, hst, h]

/-- Previous FS state at offset `0` of any query of size `32 <= q.size <= queryCap` is in `InWins4`. -/
theorem inWins4_fs_state {q : ByteArray} (hlo : 32 ≤ q.size) (hhi : q.size ≤ queryCap) :
    InWins4 (win q 0) q :=
  ⟨hhi, 0, by simp [refOffsets4Ary], by omega, rfl⟩

/-- Every cap root `i < 16` inside a `544 B` cap-chunk query is tracked by `InWins4`. -/
theorem inWins4_capChunk_root (st : Digest) {chunk : ByteArray} (h : chunk.size = 32 * capChunkRoots4)
    {i : ℕ} (hi : i < capChunkRoots4) :
    InWins4 (win (capChunkQuery4 st chunk) (32 * (i + 1))) (capChunkQuery4 st chunk) := by
  have hsz := capChunkQuery4_size st h
  refine ⟨by rw [hsz]; decide, 32 * (i + 1), refOffsets4Ary_covers_capChunk _ i hi, ?_, rfl⟩
  rw [hsz]; unfold capChunkQueryBytes4 capChunkRoots4 at *; omega

/-! ## 3. Executable 4-ary `lv = 6` Merkle climb, batch opening & first-preimage binding -/

/-- Executable 4-ary Merkle climb of `rem` levels from `d` at position `q`, reading `3 * 32 = 96 B` of
siblings per level and using the 2-bit child selector `q % 4`. -/
def climbN4 (π : ByteArray) (tree : ℕ) :
    ℕ → ℕ → Digest → ℕ → ℕ → (Digest → ℕ → OProg Bool) → OProg Bool
  | 0, _, d, _, off, k => k d off
  | rem + 1, depth, d, q, off, k =>
    if π.size < off + 96 then .ret false else
    let s0 := Lvm.digestAt π off
    let s1 := Lvm.digestAt π (off + 32)
    let s2 := Lvm.digestAt π (off + 64)
    .query (nodeQuery4 tree depth (q / 4) (q % 4) d s0 s1 s2) fun d' =>
      climbN4 π tree rem (depth + 1) d' (q / 4) (off + 96) k

/-- Check that `top` equals cap entry `(p % 2^ht) / 2^(ht - lv)` at cap offset `co` (`lv = 6 -> 64` entries). -/
def capHit4 (π : ByteArray) (co ht lv p : ℕ) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  decide (idx < 2 ^ lv) && decide (Lvm.digestAt π (co + 32 * idx) = top)

/-- Executable batch 4-ary opening for positions `ps`: leaf query (`lb` bytes), `(ht - lv) / 2` 4-ary climb
steps (`96 B` siblings each), and `capHit4` check against the `64`-entry cap. -/
def openN4 (π : ByteArray) (tree co ht lv lb : ℕ) :
    List ℕ → ℕ → (ℕ → List ℕ → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN4 π tree ((ht - lv) / 2) 0 d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit4 π co ht lv p top then
          openN4 π tree co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

theorem climbN4_queries_le (H : ByteArray → Digest) (π : ByteArray) (tree : ℕ) :
    ∀ (rem depth : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool) (B : ℕ),
      (∀ d' off', ((k d' off').queries H).length ≤ B) →
      ((climbN4 π tree rem depth d q off k).queries H).length ≤ rem + B
  | 0, _, d, _, off, k, B, hk => by simpa [climbN4] using hk d off
  | rem + 1, depth, d, q, off, k, B, hk => by
    unfold climbN4
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have ih := climbN4_queries_le H π tree rem (depth + 1)
        (H (nodeQuery4 tree depth (q / 4) (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))))
        (q / 4) (off + 96) k B hk
      omega

theorem openN4_queries_le (H : ByteArray → Digest) (π : ByteArray) (tree co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool) (B : ℕ),
      (∀ off' os, ((k off' os).queries H).length ≤ B) →
      ((openN4 π tree co ht lv lb ps off k).queries H).length ≤
        ps.length * (1 + (ht - lv) / 2) + B
  | [], off, k, B, hk => by simpa [openN4] using hk off []
  | p :: ps, off, k, B, hk => by
    unfold openN4
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have h1 := climbN4_queries_le H π tree ((ht - lv) / 2) 0
        (H (π.extract off (off + lb))) (p % 2 ^ ht) (off + lb)
        (fun top off' => if capHit4 π co ht lv p top then
          openN4 π tree co ht lv lb ps off' fun off'' os => k off'' (off :: os) else .ret false)
        (ps.length * (1 + (ht - lv) / 2) + B)
        (fun top off' => by
          split
          · exact openN4_queries_le H π tree co ht lv lb ps off'
              (fun off'' os => k off'' (off :: os)) B (fun off'' os => hk off'' (off :: os))
          · simp [OProg.queries])
      have hmul : (ps.length + 1) * (1 + (ht - lv) / 2) =
          1 + ((ht - lv) / 2 + ps.length * (1 + (ht - lv) / 2)) := by ring
      omega

/-- First preimage of digest `d` in query log `L`. -/
def findA4 (L : Log) (d : Digest) : Option ByteArray :=
  (L.find? fun e => decide (e.2 = d)).map Prod.fst

/-- Under `¬ FullBad4 L`, answers in `L` are unique (`Nodup`), so `findA4 L e.2 = some e.1` for every `e ∈ L`. -/
theorem findA4_of_find_query {L : Log} (hb : ¬ FullBad4 L) {q : ByteArray} {e : ByteArray × Digest}
    (hf : L.find? (fun x => decide (x.1 = q)) = some e) :
    findA4 L e.2 = some q := by
  have hnodup : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hmem : e ∈ L := List.mem_of_find?_eq_some hf
  have hqeq : e.1 = q := by simpa using List.find?_some hf
  subst hqeq
  unfold findA4
  cases h2 : L.find? (fun x => decide (x.2 = e.2)) with
  | none =>
    exfalso
    exact absurd (by simp : decide (e.2 = e.2) = true) (List.find?_eq_none.mp h2 e hmem)
  | some e' =>
    have hmem' : e' ∈ L := List.mem_of_find?_eq_some h2
    have hdeq : e'.2 = e.2 := by simpa using List.find?_some h2
    have heq : e' = e := by
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
      obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hmem'
      have hij : i = j := by
        have hnd := List.pairwise_iff_getElem.mp hnodup
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hnd i j (by simp [hi]) (by simp [hj]) hlt (by simp [hei, hej, hdeq])
        · exact hnd j i (by simp [hj]) (by simp [hi]) hgt (by simp [hei, hej, hdeq])
      subst hij
      exact hej.symm.trans hei
    simp [heq]

/-- Top-down 4-ary first-preimage walk in log `L`: walks `rem` 4-ary levels downward from `root`
extracting the 2-bit child selector `(pos / 4^(rem - 1)) % 4` at each step. -/
def walkDown4 (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, d, _ => some d
  | rem + 1, d, pos =>
    match findA4 L d with
    | none => none
    | some q =>
      let slot := (pos / 4 ^ rem) % 4
      walkDown4 L rem (win q (32 * slot)) (pos % 4 ^ rem)

/-- **4-ary Merkle binding under `¬ FullBad4 L`**: any `climbN4` run accepting against `L` from `d` at
position `q` to root `top` satisfies `walkDown4 L rem top (q % 4^rem) = some d` (first-preimage uniqueness). -/
theorem climbN4_runLog_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (tree : ℕ) :
    ∀ (rem depth : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4 π tree rem depth d q off k).runLog L = some true →
      ∃ top off', walkDown4 L rem top (q % 4 ^ rem) = some d ∧ (k top off').runLog L = some true
  | 0, _, d, _, off, k, hrun => ⟨d, off, rfl, hrun⟩
  | rem + 1, depth, d, q, off, k, hrun => by
    unfold climbN4 at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = nodeQuery4 tree depth (q / 4) (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        obtain ⟨top, off', hwalk, hk⟩ := climbN4_runLog_binds hb π tree rem (depth + 1) e.2 (q / 4) (off + 96) k hrun
        refine ⟨top, off', ?_, hk⟩
        have hfind := findA4_of_find_query hb hf
        have hwin := nodeQuery4_win_cur tree depth (q / 4) (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))
        have hstep : ∀ (n : ℕ) (r : Digest) (p : ℕ),
            p % 4 = q % 4 →
            walkDown4 L n r (p / 4) = some e.2 →
            walkDown4 L (n + 1) r p = some d := by
          intro n
          induction n with
          | zero =>
            intro r p hp hw
            simp only [walkDown4, Option.some.injEq] at hw
            subst hw
            simp only [walkDown4, pow_zero, Nat.div_one, hfind, hp]
            simpa [Nat.mod_mod] using congrArg some hwin
          | succ m ih =>
            intro r p hp hw
            unfold walkDown4 at hw ⊢
            cases hfr : findA4 L r with
            | none => simp [hfr] at hw
            | some qr =>
              rw [hfr] at hw
              have hdiv : p / 4 / 4 ^ m = p / 4 ^ (m + 1) := by
                rw [Nat.div_div_eq_div_mul, pow_succ']
              have hmod : p / 4 % 4 ^ m = (p % 4 ^ (m + 1)) / 4 := by
                rw [pow_succ', Nat.mod_mul_right_div_self]
              have hmod4 : (p % 4 ^ (m + 1)) % 4 = p % 4 :=
                Nat.mod_mod_of_dvd p (dvd_pow_self 4 (Nat.succ_ne_zero m))
              rw [hdiv] at hw
              rw [hmod] at hw
              exact ih (win qr (32 * (p / 4 ^ (m + 1) % 4))) (p % 4 ^ (m + 1)) (hmod4.trans hp) hw
        have hqmod : (q % 4 ^ (rem + 1)) / 4 = (q / 4) % 4 ^ rem := by
          rw [pow_succ', Nat.mod_mul_right_div_self]
        have hqmod4 : (q % 4 ^ (rem + 1)) % 4 = q % 4 :=
          Nat.mod_mod_of_dvd q (dvd_pow_self 4 (Nat.succ_ne_zero rem))
        exact hstep rem top (q % 4 ^ (rem + 1)) hqmod4 (by rw [hqmod]; exact hwalk)

/-! ## 4. 3-Mode `VInner4_2220` Header (`b ∈ {0, 1, 2}`) & `b = 2` Pure-Node Step-15 Shape -/

/-- Wire magic of `VInner4` (`"Slvm4\0\0\2"`, distinct from `P17` `0x01` and `Pure-Leaf_16` `0x04`). -/
def magicInner4 : Bytes := [0x53, 0x6C, 0x76, 0x6D, 0x34, 0x00, 0x00, 0x02]

/-- First oracle query of `VInner4` (`"lvm6/1\0"`, matching `Lvm6.Q.q06` / `lane1C6` baked into `cstOfLeaf4`/`cstOfPure4`;
`magicInner4` already domain-separates headers). -/
def q0Inner4 : Bytes := [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]

/-- 3-mode `VInner4` header:
* `b = 0`: `Leaf4` leaf proof (`leafStmt h n`, `c' = 0`, `n = 2^17`, `hdrLen4 43 = 824 B`),
* `b = 1`: `Pure4` Step-2 binary node (`Leaf4 + Leaf4`, `nodeStmt c' h`, `n = 0`, `hdrLen4 44 = 840 B`),
* `b = 2`: `Pure4` Steps-3..15 binary node (`Pure4 + Leaf4`, `nodeStmt c' h`, `n = 0`, `hdrLen4 44 = 840 B`). -/
structure Hdr4 where
  b     : UInt64
  n     : UInt64
  h     : Digest
  c'    : Digest
  vk    : Digest
  accIn : List E2 × E2

/-- Statement proved by a 3-mode `VInner4` header (`b = 0` leaf; `b = 1` and `b = 2` both binary `nodeStmt c' h`). -/
def stmtOf4 (x : Hdr4) : Digest :=
  if x.b = 0 then leafStmtF x.h x.n.toNat
  else nodeStmtF x.c' x.h

def hdrLen4 (phiVars : ℕ) : ℕ := 136 + 16 * phiVars

def hdrView4 (phiVars : ℕ) (p : Bytes) : Hdr4 :=
  ⟨rdU64 p 8, rdU64 p 16, rdD p 24, rdD p 56, rdD p 88,
    ((List.range phiVars).map fun i => rdE p (120 + 16 * i), rdE p (120 + 16 * phiVars))⟩

/-- Executable 3-mode header check (`b = 0` leaf, `b ∈ {1, 2}` pure 2-child binary node, `vk` match, statement match). -/
def hdrOkWith4 (leafS : Digest → ℕ → Digest) (nodeS : Digest → Digest → Digest)
    (nStar : ℕ) (vk c : Digest) (x : ByteArray) : Bool :=
  let b := Lvm.u64At x 8
  let n := Lvm.u64At x 16
  let h := Lvm.digestAt x 24
  let c' := Lvm.digestAt x 56
  (List.range 8).all (fun i => x.get! i == magicInner4.getD i 0) &&
  decide (Lvm.digestAt x 88 = vk) &&
  (if b == 0 then
    decide (n = nStar ∧ c' = Lvm.zeroDigest ∧ c = leafS h n)
  else if b == 1 || b == 2 then
    decide (n = 0 ∧ c = nodeS c' h)
  else false)

/-- **Verified `b = 2` Tree-Free Pure-Node WHIR parameters for Step 15** (`M = 20`, `fold = [6, 5]`,
`κ = [14, 9]`, `residualLog = 9`, `ht = [22, 20]`, `lv = [6, 6]`, `path4 = [8, 7]`, `q = [27, 20]`,
`L0 = 64 u64 = 512 B` `4p`, `L1 = 32 E2 = 512 B` `4p`). -/
def whir4_2220_pure : Whir4Params where
  stackLog    := 20
  residualLog := 9
  leaf0Lanes  := 64
  stackedJ0   := 64
  ringSwNum   := 4
  levels := [
    (14, 8, 6, 264227, [
      (300, 244560, 262226), (300, 244680, 262226), (300, 244800, 262226),
      (300, 244920, 262226), (300, 245040, 262226), (300, 245160, 262226)]),
    (9, 11, 5, 24151, [
      (300, 132928, 23292), (300, 133078, 23292), (300, 133228, 23292),
      (300, 133378, 23292), (300, 133528, 23292)])]
  logCaps    := [6, 6]
  queries    := [27, 20]
  foldGrind  := [16, 16]
  oodGrind   := [0, 0]
  queryGrind := [24, 20]
  batchGrind := 17
  lamGrind   := 15

theorem whir_ok_2220_pure_120 : whirOK4 whir4_2220_pure epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_2220_pure_96  : whirOK4 whir4_2220_pure epsIBNum4_96  = true := by decide +kernel

/-- Levels of `b = 2` tree-free pure-node Step 15 (`ht = [22, 20]`, `L0 = 512 B`, `L1 = 512 B`, `q = [27, 20]`). -/
def levsPure2220 : List Lev4 :=
  [⟨22, 6, 512, 27, 6, 16, 0, 24⟩, ⟨20, 6, 512, 20, 5, 16, 0, 20⟩]

/-- `κs = 13`, `D = 12, S = 2` sponge schedule for `b = 2` Step 15 (verifies `p_14 (b=1) + p_leaf15 (b=0) = 4,551 <= 8,192`
while fitting `SP 33 * 8192 = 270,336 u64` inside `M = 20`!). -/
def spongePartK13D12 : List Item4 :=
  rep4 13 [.G 1] ++ [.E 25] ++
  [.G 3, .D 5, .E 1] ++
  rep4 12 ([.E 47, .G 6] ++ rep4 10 (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 6 (rnd4 2 2) ++ [.E 1] ++ rep4 10 (rnd4 2 2) ++ [.E 64] ++
  rep4 18 [.G 1] ++ rep4 13 (rnd4 2 2) ++ [.E 4]

/-- Complete `b = 2` tree-free pure-node schedule (ZERO `treePart`! `commit + sponge_k13_D12 + typed + ring + open4`). -/
def schedPure2220 : List Item4 :=
  [.cap4 0, .D 20, .E 2] ++
  spongePartK13D12 ++
  Shape4.typedPart ++
  [.B, .G 17, .D 16] ++
  rep4 6 [.E 4, .G 16, .D 1] ++ [.E 6, .B, .cap4 1, .D 14, .E 2, .pos 0 24, .G 15, .open4 0] ++
  rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B, .pos 1 20, .open4 1]

def allQueryLensPure2220 : List ℕ :=
  7 :: (32 + hdrLen4 43) :: Shape4.chainLensAux4 levsPure2220 schedPure2220 0 ++
    Shape4.merkleLens4 levsPure2220 schedPure2220

def qSPure2220 : ℕ := 2 + (schedPure2220.map (Shape4.queriesI4 levsPure2220)).sum
def bodyLenPure2220 : ℕ := (schedPure2220.map (Shape4.bytesI4 levsPure2220)).sum
def piLenPure2220 : ℕ := hdrLen4 43 + bodyLenPure2220
def hashedLenPure2220 : ℕ := 1 + (allQueryLensPure2220.map (· + 40)).sum
def nBlkPure2220 : ℕ := hashedLenPure2220 / 136 + 1
def maxQueryPure2220 : ℕ := allQueryLensPure2220.foldl max 0
def fsLenOKPure2220 : Bool :=
  let cqs := 7 :: (32 + hdrLen4 43) :: Shape4.chainLensAux4 levsPure2220 schedPure2220 0
  Shape4.capBufAlignedAux4 schedPure2220 0 &&
  cqs.all (fun n => n != nodePayloadBytes4 &&
    levsPure2220.all (fun l => n != l.leafB) && decide (n ≤ RecursionFast.queryCap)) &&
  levsPure2220.all (fun l => l.leafB != nodePayloadBytes4 && decide (l.leafB ≤ RecursionFast.queryCap))
def innerMerklePermsPure2220 : ℕ :=
  (levsPure2220.map fun l =>
    2 ^ l.ht * keccakPermsUnsalted l.leafB + (2 ^ l.ht - 2 ^ l.lv) / 3).sum

/-- **End-to-end 3-mode `VInner4_2220` closure theorem** (kernel-verified!):
* `b = 2` pure-node Step 15: `qS = 907`, `piLen = 100,048 B << 1 MiB`, `nBlk = 1,218`, `fsLenOK = true`, `22.72M` perms;
* `b = 2` Step-15 `M = 20` stack fit (`SP 33 * 8192 + STREAM + X + com = 943,104 <= 2^20`), verifies `p_14 + p_leaf15 = 4,551 <= 8,192`;
* **Step 16 (`0x03`, `1SP-M20-[7,5]-Mask126-2624`)**: verifies `Copy 0 (p_15, b=2) + Copy 1 (p_leaf16, b=0)` =
  `1,667 + 2,181 = 3,848 <= 4,096` rows (`κs = 12`, `+248` spare rows, static `Lvm6QSig`!),
  total child queries = `907 + 1,213 = 2,120` (`2.47x` smaller than `A3b`'s `5,239`). -/
theorem inner4_2220_3mode_closure :
    qSPure2220 = 907 ∧
    piLenPure2220 = 100048 ∧
    piLenPure2220 < 2 ^ 20 ∧
    hashedLenPure2220 = 165604 ∧
    nBlkPure2220 = 1218 ∧
    maxQueryPure2220 = 8304 ∧
    fsLenOKPure2220 = true ∧
    innerMerklePermsPure2220 = 22719104 ∧
    33 * 2 ^ 13 + 2 ^ 17 + 17 * 2 ^ 10 + 2 ^ 19 = 943104 ∧
    943104 ≤ 2 ^ 20 ∧
    (nBlkPure2220 + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) = 3848 ∧
    (nBlkPure2220 + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) ≤ 4096 ∧
    qSPure2220 + PInner4_2220.qSLeaf = 2120 := by
  decide +kernel

/-- Word-aligned `128 B` 4-ary internal Merkle node query: `c0 ‖ c1 ‖ c2 ‖ c3` (`16` `u64` words,
`128 % 8 == 0`, `1` Keccak perm unsalted, `2` salted, zero byte shift in `Q_link` `STREAM`). -/
def nodeQuery4W (slot : ℕ) (cur s0 s1 s2 : Digest) : ByteArray :=
  toQ ((children4 slot cur s0 s1 s2).flatMap Vector.toList)

theorem nodeQuery4W_size (slot : ℕ) (cur s0 s1 s2 : Digest) :
    (nodeQuery4W slot cur s0 s1 s2).size = nodePayloadBytes4W := by
  unfold nodeQuery4W children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 | 1 | 2 | 3 => simp [nodePayloadBytes4W]
  | k + 4 => omega

/-- The 32-byte window at offset `32 * (slot % 4)` of `nodeQuery4W` is `cur`. -/
theorem nodeQuery4W_win_cur (slot : ℕ) (cur s0 s1 s2 : Digest) :
    win (nodeQuery4W slot cur s0 s1 s2) (32 * (slot % 4)) = cur := by
  unfold win nodeQuery4W children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 => simp [dg_append_left]
  | 1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, qb_toQ,
      Nat.mul_one, drop_32_digest, dg_append_left]
  | 2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, qb_toQ]
    rw [show (32 * 2 : ℕ) = 32 + 32 by decide, ← List.drop_drop, drop_32_digest, drop_32_digest, dg_append_left]
  | 3 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, qb_toQ]
    rw [show (32 * 3 : ℕ) = 32 + (32 + 32) by decide, ← List.drop_drop, ← List.drop_drop,
      drop_32_digest, drop_32_digest, drop_32_digest]
    simpa using dg_append_left cur []
  | k + 4 => omega

/-- Every child of a word-aligned `128 B` 4-ary internal node query is tracked by `InWins4`. -/
theorem inWins4_nodeQuery4W (slot : ℕ) (cur s0 s1 s2 : Digest) :
    InWins4 cur (nodeQuery4W slot cur s0 s1 s2) := by
  have hsz := nodeQuery4W_size slot cur s0 s1 s2
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨by rw [hsz]; decide, 32 * (slot % 4), ?_, ?_, (nodeQuery4W_win_cur ..).symm⟩
  · match h : slot % 4 with
    | 0 | 1 | 2 | 3 => simp [refOffsets4Ary]
    | k + 4 => omega
  · rw [hsz]; unfold nodePayloadBytes4W; omega

/-- Word-aligned `128 B` 4-ary Merkle climb (`96 B` siblings per level, 2-bit selector `q % 4`). -/
def climbN4W (π : ByteArray) :
    ℕ → Digest → ℕ → ℕ → (Digest → ℕ → OProg Bool) → OProg Bool
  | 0, d, _, off, k => k d off
  | rem + 1, d, q, off, k =>
    if π.size < off + 96 then .ret false else
    let s0 := Lvm.digestAt π off
    let s1 := Lvm.digestAt π (off + 32)
    let s2 := Lvm.digestAt π (off + 64)
    .query (nodeQuery4W (q % 4) d s0 s1 s2) fun d' =>
      climbN4W π rem d' (q / 4) (off + 96) k

/-- Word-aligned `128 B` batch 4-ary opening against the `64`-entry chunked cap. -/
def openN4W (π : ByteArray) (co ht lv lb : ℕ) :
    List ℕ → ℕ → (ℕ → List ℕ → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN4W π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit4 π co ht lv p top then
          openN4W π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

theorem climbN4W_queries_le (H : ByteArray → Digest) (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool) (B : ℕ),
      (∀ d' off', ((k d' off').queries H).length ≤ B) →
      ((climbN4W π rem d q off k).queries H).length ≤ rem + B
  | 0, d, _, off, k, B, hk => by simpa [climbN4W] using hk d off
  | rem + 1, d, q, off, k, B, hk => by
    unfold climbN4W
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have ih := climbN4W_queries_le H π rem
        (H (nodeQuery4W (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))))
        (q / 4) (off + 96) k B hk
      omega

theorem openN4W_queries_le (H : ByteArray → Digest) (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool) (B : ℕ),
      (∀ off' os, ((k off' os).queries H).length ≤ B) →
      ((openN4W π co ht lv lb ps off k).queries H).length ≤
        ps.length * (1 + (ht - lv) / 2) + B
  | [], off, k, B, hk => by simpa [openN4W] using hk off []
  | p :: ps, off, k, B, hk => by
    unfold openN4W
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have h1 := climbN4W_queries_le H π ((ht - lv) / 2)
        (H (π.extract off (off + lb))) (p % 2 ^ ht) (off + lb)
        (fun top off' => if capHit4 π co ht lv p top then
          openN4W π co ht lv lb ps off' fun off'' os => k off'' (off :: os) else .ret false)
        (ps.length * (1 + (ht - lv) / 2) + B)
        (fun top off' => by
          split
          · exact openN4W_queries_le H π co ht lv lb ps off'
              (fun off'' os => k off'' (off :: os)) B (fun off'' os => hk off'' (off :: os))
          · simp [OProg.queries])
      have hmul : (ps.length + 1) * (1 + (ht - lv) / 2) =
          1 + ((ht - lv) / 2 + ps.length * (1 + (ht - lv) / 2)) := by ring
      omega

/-- **Word-aligned `128 B` 4-ary Merkle binding under `¬ FullBad4 L`**: any accepting `climbN4W` run
uniquely binds `d` to `walkDown4 L rem top (q % 4^rem) = some d`. -/
theorem climbN4W_runLog_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4W π rem d q off k).runLog L = some true →
      ∃ top off', walkDown4 L rem top (q % 4 ^ rem) = some d ∧ (k top off').runLog L = some true
  | 0, d, _, off, k, hrun => ⟨d, off, rfl, hrun⟩
  | rem + 1, d, q, off, k, hrun => by
    unfold climbN4W at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        obtain ⟨top, off', hwalk, hk⟩ := climbN4W_runLog_binds hb π rem e.2 (q / 4) (off + 96) k hrun
        refine ⟨top, off', ?_, hk⟩
        have hfind := findA4_of_find_query hb hf
        have hwin := nodeQuery4W_win_cur (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))
        have hstep : ∀ (n : ℕ) (r : Digest) (p : ℕ),
            p % 4 = q % 4 →
            walkDown4 L n r (p / 4) = some e.2 →
            walkDown4 L (n + 1) r p = some d := by
          intro n
          induction n with
          | zero =>
            intro r p hp hw
            simp only [walkDown4, Option.some.injEq] at hw
            subst hw
            simp only [walkDown4, pow_zero, Nat.div_one, hfind, hp]
            simpa [Nat.mod_mod] using congrArg some hwin
          | succ m ih =>
            intro r p hp hw
            unfold walkDown4 at hw ⊢
            cases hfr : findA4 L r with
            | none => simp [hfr] at hw
            | some qr =>
              rw [hfr] at hw
              have hdiv : p / 4 / 4 ^ m = p / 4 ^ (m + 1) := by
                rw [Nat.div_div_eq_div_mul, pow_succ']
              have hmod : p / 4 % 4 ^ m = (p % 4 ^ (m + 1)) / 4 := by
                rw [pow_succ', Nat.mod_mul_right_div_self]
              have hmod4 : (p % 4 ^ (m + 1)) % 4 = p % 4 :=
                Nat.mod_mod_of_dvd p (dvd_pow_self 4 (Nat.succ_ne_zero m))
              rw [hdiv] at hw
              rw [hmod] at hw
              exact ih (win qr (32 * (p / 4 ^ (m + 1) % 4))) (p % 4 ^ (m + 1)) (hmod4.trans hp) hw
        have hqmod : (q % 4 ^ (rem + 1)) / 4 = (q / 4) % 4 ^ rem := by
          rw [pow_succ', Nat.mod_mul_right_div_self]
        have hqmod4 : (q % 4 ^ (rem + 1)) % 4 = q % 4 :=
          Nat.mod_mod_of_dvd q (dvd_pow_self 4 (Nat.succ_ne_zero rem))
        exact hstep rem top (q % 4 ^ (rem + 1)) hqmod4 (by rw [hqmod]; exact hwalk)

end Lvm6.Inner4Ary
