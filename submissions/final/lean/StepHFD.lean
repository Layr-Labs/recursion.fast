-- Modified by the submitting authors to implement the eight-block recovery argument and decoder.
/-
# Step H (`L0`) 8-block Pigeonhole `FD1` Extractor Core (`StepHFD`)

Given `S_pass : List ℕ` (nodup positions `< 2^ℓ`, `|S_pass| ≥ A`) and `(yRe, yIm) : ℕ → BF64` agreeing with a
degree-`< k` `E2`-polynomial `(cRe, cIm) : Fin k → BF64` at all but at most `j₁` positions of `S_pass`, with
`nb * (k + 2) ≤ A` and `j₁ < 2 * nb`:

1. **`pigeonhole_oneErr_E2`**: Partition the first `nb * (k + 2)` positions of `S_pass` into `nb` disjoint blocks
   `blk b` of length `k + 2`. By Pigeonhole (`2 * nb > j₁`), at least one block `b < nb` has at most `1` combined
   `E2` error, so `OneErr ℓ k (blk b) yRe cRe` and `OneErr ℓ k (blk b) yIm cIm` hold simultaneously on block `b`.
2. **`unique_close_encN`**: Whenever `A + k ≤ 2 * (A - j₁)`, at most one `c : Fin k → BF64` agrees with `y` on at
   least `A - j₁` positions of `S_pass.take A`.
3. **`stepHDecode_exact`**: Running `fd1` on each of the `nb` blocks and keeping any candidate `(candRe, candIm)`
   whose `E2` agreement on `S_pass.take A` is at least `A - j₁` recovers `(cRe, cIm)` exactly (zero-padded to `2^ℓ`).
4. **`stepHDecode_P1a`**: Instantiated at frozen `P1a` (`N = 24, ℓ = 23, k = 65536, nb = 8, j₁ = 14, A = 1563868`,
   `8 * 65538 = 524304 ≤ 1563868`, `14 < 16`, `1563868 + 65536 ≤ 2 * 1563850`).
-/
import Subfield32FDCorrect
import Subfield32FDLam
import Subfield32FDLane
import Subfield32Frame
import Subfield32NTT
import Subfield32Static
import Lvm6XBDesc

set_option autoImplicit false

namespace Lvm6.StepH

open Lvm.Nb Lvm.X Lvm6.Subfield32 Lvm6.Subfield32.FD Finset Polynomial

/-- The `b`-th contiguous slice of length `m` from `S`. -/
def sliceBlk (S : List ℕ) (m b : ℕ) : List ℕ :=
  (S.drop (b * m)).take m

theorem sliceBlk_length {S : List ℕ} {m b : ℕ} (h : (b + 1) * m ≤ S.length) :
    (sliceBlk S m b).length = m := by
  simp only [sliceBlk, List.length_take, List.length_drop]
  have : b * m + m = (b + 1) * m := by ring
  omega

theorem sliceBlk_nodup {S : List ℕ} (hnd : S.Nodup) (m b : ℕ) : (sliceBlk S m b).Nodup :=
  (hnd.drop).take

theorem sliceBlk_subset {S : List ℕ} {m b x : ℕ} (hx : x ∈ sliceBlk S m b) : x ∈ S :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem sliceBlk_disjoint {S : List ℕ} (hnd : S.Nodup) {m b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (sliceBlk S m b₁).toFinset (sliceBlk S m b₂).toFinset := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [List.mem_toFinset, sliceBlk] at h1 h2
  rw [List.mem_iff_getElem] at h1 h2
  obtain ⟨i₁, hi₁, rfl⟩ := h1
  obtain ⟨i₂, hi₂, heq⟩ := h2
  simp only [List.getElem_take, List.getElem_drop] at heq
  have hi₁m : i₁ < m := lt_of_lt_of_le hi₁ (by simp)
  have hi₂m : i₂ < m := lt_of_lt_of_le hi₂ (by simp)
  have hb₁ : b₁ * m + i₁ < S.length := by
    have := lt_of_lt_of_le hi₁ (by simp : ((S.drop (b₁ * m)).take m).length ≤ S.length - b₁ * m)
    omega
  have hb₂ : b₂ * m + i₂ < S.length := by
    have := lt_of_lt_of_le hi₂ (by simp : ((S.drop (b₂ * m)).take m).length ≤ S.length - b₂ * m)
    omega
  have hidx := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨b₁ * m + i₁, hb₁⟩) (a₂ := ⟨b₂ * m + i₂, hb₂⟩) heq.symm
  have heq_idx : b₁ * m + i₁ = b₂ * m + i₂ := congrArg Fin.val hidx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (b₁ + 1) * m ≤ b₂ * m := Nat.mul_le_mul_right m hlt
    have : b₁ * m + m = (b₁ + 1) * m := by ring
    omega
  · have : (b₂ + 1) * m ≤ b₁ * m := Nat.mul_le_mul_right m hgt
    have : b₂ * m + m = (b₂ + 1) * m := by ring
    omega

/-- **Pigeonhole `OneErr` on combined `E2` errors**: if `S` has at least `nb * (k + 2)` distinct positions `< 2^ℓ`
and `(yRe, yIm)` disagrees with `(Enc cRe, Enc cIm)` on at most `j₁ < 2 * nb` positions of `S`, then some block
`b < nb` simultaneously satisfies `OneErr` for both `.re` and `.im`. -/
theorem pigeonhole_oneErr_E2 {ℓ k nb j₁ : ℕ} {S : List ℕ} {yRe yIm : ℕ → BF64} {cRe cIm : Fin k → BF64}
    (hnd : S.Nodup) (hlen : nb * (k + 2) ≤ S.length) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hj : j₁ < 2 * nb)
    (herr : (S.toFinset.filter fun j => yRe j ≠ encN point cRe j ∨ yIm j ≠ encN point cIm j).card ≤ j₁) :
    ∃ b < nb, OneErr ℓ k (sliceBlk S (k + 2) b) yRe cRe ∧ OneErr ℓ k (sliceBlk S (k + 2) b) yIm cIm := by
  classical
  let bad : ℕ → Prop := fun j => yRe j ≠ encN point cRe j ∨ yIm j ≠ encN point cIm j
  let E : ℕ → Finset ℕ := fun b => (sliceBlk S (k + 2) b).toFinset.filter bad
  have hsub : (Finset.range nb).biUnion E ⊆ S.toFinset.filter bad := by
    intro x hx
    simp only [mem_biUnion, mem_range, mem_filter, List.mem_toFinset, E] at hx ⊢
    obtain ⟨b, _, hxb, hbad⟩ := hx
    exact ⟨sliceBlk_subset hxb, hbad⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range nb : Set ℕ) E := by
    intro b₁ _ b₂ _ hne
    exact (sliceBlk_disjoint hnd hne).mono (filter_subset _ _) (filter_subset _ _)
  have hsum : ∑ b ∈ Finset.range nb, (E b).card ≤ j₁ := by
    rw [← card_biUnion hdisj]
    exact (card_le_card hsub).trans herr
  have hex : ∃ b ∈ Finset.range nb, (E b).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : 2 * nb ≤ ∑ b ∈ Finset.range nb, (E b).card := by
      calc 2 * nb = ∑ _b ∈ Finset.range nb, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ Finset.range nb, (E b).card := sum_le_sum fun b hb => hall b hb
    omega
  obtain ⟨b, hb_mem, hb_le⟩ := hex
  have hb : b < nb := mem_range.1 hb_mem
  have hblen : (sliceBlk S (k + 2) b).length = k + 2 :=
    sliceBlk_length (le_trans (Nat.mul_le_mul_right (k + 2) hb) hlen)
  have hbe : ∃ e : ℕ, ∀ j ∈ sliceBlk S (k + 2) b, j ≠ e →
      yRe j = encN point cRe j ∧ yIm j = encN point cIm j := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb_le with h0 | h1
    · refine ⟨0, fun j hj _ => ?_⟩
      by_contra hne
      have hmem : j ∈ E b := mem_filter.2 ⟨List.mem_toFinset.2 hj, by tauto⟩
      rw [card_eq_zero.1 h0] at hmem
      exact notMem_empty j hmem
    · obtain ⟨e, he⟩ := card_eq_one.1 h1
      refine ⟨e, fun j hj hje => ?_⟩
      by_contra hne
      have hmem : j ∈ E b := mem_filter.2 ⟨List.mem_toFinset.2 hj, by tauto⟩
      rw [he, mem_singleton] at hmem
      exact hje hmem
  obtain ⟨e, he⟩ := hbe
  refine ⟨b, hb,
    ⟨sliceBlk_nodup hnd _ _, hblen, fun j hj => hSn j (sliceBlk_subset hj), e, fun j hj hje => (he j hj hje).1⟩,
    ⟨sliceBlk_nodup hnd _ _, hblen, fun j hj => hSn j (sliceBlk_subset hj), e, fun j hj hje => (he j hj hje).2⟩⟩

/-- **Uniqueness of high-agreement RS codewords**: if `c₁, c₂ : Fin k → BF64` both agree with `y` on at least `T`
positions of a nodup list `S` with `S.length + k ≤ 2 * T`, then `c₁ = c₂`. -/
theorem unique_close_encN {N ℓ k T : ℕ} {S : List ℕ} {y : ℕ → BF64} {c₁ c₂ : Fin k → BF64}
    (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hk : k ≤ 2 ^ ℓ)
    (hnd : S.Nodup) (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hT : S.length + k ≤ 2 * T)
    (h1 : T ≤ (S.toFinset.filter fun j => encN point c₁ j = y j).card)
    (h2 : T ≤ (S.toFinset.filter fun j => encN point c₂ j = y j).card) :
    c₁ = c₂ := by
  classical
  set A₁ := S.toFinset.filter fun j => encN point c₁ j = y j
  set A₂ := S.toFinset.filter fun j => encN point c₂ j = y j
  have hunion : (A₁ ∪ A₂).card ≤ S.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hinter : k ≤ (A₁ ∩ A₂).card := by
    have := card_union_add_card_inter A₁ A₂
    omega
  have hpt := point_injOn_N hN64
  have hnN : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hinj : Set.InjOn point ((A₁ ∩ A₂ : Finset ℕ) : Set ℕ) := by
    intro a ha b hb e
    have haS : a ∈ S := List.mem_toFinset.1 (filter_subset _ _ (mem_of_mem_inter_left ha))
    have hbS : b ∈ S := List.mem_toFinset.1 (filter_subset _ _ (mem_of_mem_inter_left hb))
    exact hpt (Set.mem_Iio.2 (lt_of_lt_of_le (hSn a haS) hnN))
      (Set.mem_Iio.2 (lt_of_lt_of_le (hSn b hbS) hnN)) e
  have hpoly : encPoly point c₁ = encPoly point c₂ := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := A₁ ∩ A₂) (v := point) hinj ?_ ?_ fun j hj => ?_
    · exact (mem_degreeLT.1 (encPoly_mem hpt (hk.trans hnN) c₁)).trans_le (by exact_mod_cast hinter)
    · exact (mem_degreeLT.1 (encPoly_mem hpt (hk.trans hnN) c₂)).trans_le (by exact_mod_cast hinter)
    · rw [Subfield32.FD.encPoly_eval_K, encPoly_eval_K]
      have h1j := (mem_filter.1 (mem_of_mem_inter_left hj)).2
      have h2j := (mem_filter.1 (mem_of_mem_inter_right hj)).2
      exact h1j.trans h2j.symm
  by_contra hne
  apply encPoly_ne_zero hpt (hk.trans hnN) (sub_ne_zero.2 hne)
  rw [show encPoly point (c₁ - c₂) = encPoly point c₁ - encPoly point c₂ by
    simp [encPoly, sub_mul, sum_sub_distrib], hpoly, sub_self]

/-- Agreement count of candidate `(cRe, cIm)` with `(yRe, yIm)` over `S`. -/
noncomputable def agreeCntE2 {k : ℕ} (S : List ℕ) (yRe yIm : ℕ → BF64) (cRe cIm : Fin k → BF64) : ℕ :=
  (S.filter fun j => decide (encN point cRe j = yRe j ∧ encN point cIm j = yIm j)).length

theorem agreeCntE2_eq_card {k : ℕ} {S : List ℕ} (hnd : S.Nodup) (yRe yIm : ℕ → BF64) (cRe cIm : Fin k → BF64) :
    agreeCntE2 S yRe yIm cRe cIm =
      (S.toFinset.filter fun j => encN point cRe j = yRe j ∧ encN point cIm j = yIm j).card := by
  classical
  unfold agreeCntE2
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext j
  simp

/-- Candidate decoded from block `b`, truncated to `Fin k`. -/
def candBlk (N ℓ k : ℕ) (S : List ℕ) (y : ℕ → BF64) (b : ℕ) : Fin k → BF64 :=
  fun x => fd1 N ℓ (sliceBlk S (k + 2) b) y x.val

/-- **Pure 8-block Pigeonhole decoder** mirroring `stepHGlueIR`: try blocks `b = 0 .. nb - 1`, returning the first
candidate (zero-padded above `k`) whose `E2` agreement on `S.take A` is at least `T`. -/
noncomputable def stepHDecodeLoop (N ℓ k A T : ℕ) (S : List ℕ) (yRe yIm : ℕ → BF64) : ℕ → Option ((ℕ → BF64) × (ℕ → BF64))
  | 0 => none
  | b + 1 =>
    match stepHDecodeLoop N ℓ k A T S yRe yIm b with
    | some res => some res
    | none =>
      let cRe := candBlk N ℓ k S yRe b
      let cIm := candBlk N ℓ k S yIm b
      if T ≤ agreeCntE2 (S.take A) yRe yIm cRe cIm then
        some (fun x => if hx : x < k then cRe ⟨x, hx⟩ else 0,
              fun x => if hx : x < k then cIm ⟨x, hx⟩ else 0)
      else none

/-- **Exactness of `stepHDecodeLoop`**: under `Step H`'s soundness postcondition (`|S| ≥ A`, `≤ j₁` errors on
`S.take A`, `nb * (k + 2) ≤ A`, `j₁ < 2 * nb`, `A + k ≤ 2 * (A - j₁)`), `stepHDecodeLoop` succeeds and returns the
exact zero-padded coefficients of `(cRe, cIm)`. -/
theorem stepHDecode_exact {N ℓ k nb j₁ A : ℕ} {S : List ℕ} {yRe yIm : ℕ → BF64} {cRe cIm : Fin k → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hk : k ≤ 2 ^ ℓ)
    (hnd : S.Nodup) (hA : A ≤ S.length) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hnb : nb * (k + 2) ≤ A) (hj : j₁ < 2 * nb) (huniq : A + k ≤ 2 * (A - j₁))
    (herr : ((S.take A).toFinset.filter fun j => yRe j ≠ encN point cRe j ∨ yIm j ≠ encN point cIm j).card ≤ j₁) :
    ∃ rRe rIm, stepHDecodeLoop N ℓ k A (A - j₁) S yRe yIm nb = some (rRe, rIm) ∧
      (∀ x < 2 ^ ℓ, rRe x = if hx : x < k then cRe ⟨x, hx⟩ else 0) ∧
      (∀ x < 2 ^ ℓ, rIm x = if hx : x < k then cIm ⟨x, hx⟩ else 0) := by
  classical
  set SA := S.take A with hSA
  have hSA_nd : SA.Nodup := hnd.take
  have hSA_len : SA.length = A := by simp [SA, hA]
  have hSA_lt : ∀ j ∈ SA, j < 2 ^ ℓ := fun j hj => hSn j (List.mem_of_mem_take hj)
  have hblk_eq : ∀ b < nb, sliceBlk S (k + 2) b = sliceBlk SA (k + 2) b := by
    intro b hb
    have hle : b * (k + 2) + (k + 2) ≤ A := by
      have : (b + 1) * (k + 2) ≤ nb * (k + 2) := Nat.mul_le_mul_right (k + 2) hb
      have : b * (k + 2) + (k + 2) = (b + 1) * (k + 2) := by ring
      omega
    simp only [sliceBlk, SA, List.drop_take, List.take_take]
    congr 1; omega
  have htrue_ag : A - j₁ ≤ agreeCntE2 SA yRe yIm cRe cIm := by
    rw [agreeCntE2_eq_card hSA_nd]
    have hsplit := card_filter_add_card_filter_not (s := SA.toFinset)
      (fun j => encN point cRe j = yRe j ∧ encN point cIm j = yIm j)
    rw [List.toFinset_card_of_nodup hSA_nd, hSA_len] at hsplit
    have hneg : (SA.toFinset.filter fun j => ¬(encN point cRe j = yRe j ∧ encN point cIm j = yIm j)).card ≤ j₁ := by
      refine le_trans (card_le_card fun j hj => ?_) herr
      simp only [mem_filter, not_and_or, ne_comm] at hj ⊢
      exact hj
    omega
  have hcand_eq : ∀ b < nb, A - j₁ ≤ agreeCntE2 SA yRe yIm (candBlk N ℓ k S yRe b) (candBlk N ℓ k S yIm b) →
      candBlk N ℓ k S yRe b = cRe ∧ candBlk N ℓ k S yIm b = cIm := by
    intro b _ hag
    rw [agreeCntE2_eq_card hSA_nd] at hag
    have htrue' := htrue_ag
    rw [agreeCntE2_eq_card hSA_nd] at htrue'
    have hRe1 : A - j₁ ≤ (SA.toFinset.filter fun j => encN point (candBlk N ℓ k S yRe b) j = yRe j).card :=
      hag.trans (card_le_card fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
    have hRe2 : A - j₁ ≤ (SA.toFinset.filter fun j => encN point cRe j = yRe j).card :=
      htrue'.trans (card_le_card fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
    have hIm1 : A - j₁ ≤ (SA.toFinset.filter fun j => encN point (candBlk N ℓ k S yIm b) j = yIm j).card :=
      hag.trans (card_le_card fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩)
    have hIm2 : A - j₁ ≤ (SA.toFinset.filter fun j => encN point cIm j = yIm j).card :=
      htrue'.trans (card_le_card fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩)
    exact ⟨unique_close_encN (by omega) hN64 hk hSA_nd hSA_lt (by omega) hRe1 hRe2,
           unique_close_encN (by omega) hN64 hk hSA_nd hSA_lt (by omega) hIm1 hIm2⟩
  obtain ⟨b₀, hb₀, h1Re, h1Im⟩ := pigeonhole_oneErr_E2 hSA_nd (by omega) hSA_lt hj herr
  have h1Re' : OneErr ℓ k (sliceBlk S (k + 2) b₀) yRe cRe := (hblk_eq b₀ hb₀).symm ▸ h1Re
  have h1Im' : OneErr ℓ k (sliceBlk S (k + 2) b₀) yIm cIm := (hblk_eq b₀ hb₀).symm ▸ h1Im
  have hfdRe₀ : ∀ x < 2 ^ ℓ, fd1 N ℓ (sliceBlk S (k + 2) b₀) yRe x = if hx : x < k then cRe ⟨x, hx⟩ else 0 :=
    fd1_correct hN hN64 h1Re'
  have hfdIm₀ : ∀ x < 2 ^ ℓ, fd1 N ℓ (sliceBlk S (k + 2) b₀) yIm x = if hx : x < k then cIm ⟨x, hx⟩ else 0 :=
    fd1_correct hN hN64 h1Im'
  have hcandRe₀ : candBlk N ℓ k S yRe b₀ = cRe := funext fun x => by
    simp [candBlk, hfdRe₀ x.val (lt_of_lt_of_le x.isLt hk), x.isLt]
  have hcandIm₀ : candBlk N ℓ k S yIm b₀ = cIm := funext fun x => by
    simp [candBlk, hfdIm₀ x.val (lt_of_lt_of_le x.isLt hk), x.isLt]
  have hspec : ∀ m ≤ nb, ∀ rRe rIm, stepHDecodeLoop N ℓ k A (A - j₁) S yRe yIm m = some (rRe, rIm) →
      (∀ x, rRe x = if hx : x < k then cRe ⟨x, hx⟩ else 0) ∧
      (∀ x, rIm x = if hx : x < k then cIm ⟨x, hx⟩ else 0) := by
    intro m
    induction m with
    | zero => intro _ _ _ h; simp [stepHDecodeLoop] at h
    | succ m ih =>
      intro hm rRe rIm h
      simp only [stepHDecodeLoop] at h
      cases hprev : stepHDecodeLoop N ℓ k A (A - j₁) S yRe yIm m with
      | some res =>
        rw [hprev] at h
        injection h with hEq
        subst hEq
        exact ih (by omega) rRe rIm hprev
      | none =>
        rw [hprev] at h
        dsimp only at h
        split_ifs at h with hag
        injection h with hEq
        obtain ⟨hcr, hci⟩ := hcand_eq m (by omega) hag
        have hr1 : rRe = fun x => if hx : x < k then candBlk N ℓ k S yRe m ⟨x, hx⟩ else 0 :=
          congrArg Prod.fst hEq.symm
        have hr2 : rIm = fun x => if hx : x < k then candBlk N ℓ k S yIm m ⟨x, hx⟩ else 0 :=
          congrArg Prod.snd hEq.symm
        exact ⟨fun x => by rw [hr1, hcr], fun x => by rw [hr2, hci]⟩
  have hne_none : ∀ m, b₀ < m → m ≤ nb → stepHDecodeLoop N ℓ k A (A - j₁) S yRe yIm m ≠ none := by
    intro m
    induction m with
    | zero => intro hlt; omega
    | succ m ih =>
      intro hlt hm
      simp only [stepHDecodeLoop]
      cases hprev : stepHDecodeLoop N ℓ k A (A - j₁) S yRe yIm m with
      | some res => simp
      | none =>
        by_cases hbm : b₀ = m
        · subst hbm
          dsimp only
          rw [hcandRe₀, hcandIm₀, ite_eq_left htrue_ag]
          simp
        · exact absurd hprev (ih (by omega) (by omega))
  cases hres : stepHDecodeLoop N ℓ k A (A - j₁) S yRe yIm nb with
  | none => exact absurd hres (hne_none nb hb₀ le_rfl)
  | some p =>
    obtain ⟨h1, h2⟩ := hspec nb le_rfl p.1 p.2 hres
    exact ⟨p.1, p.2, rfl, fun x _ => h1 x, fun x _ => h2 x⟩

/-- **Deployed `P1a` instantiation**: `N = 24, ℓ = 23, k = 65536, nb = 8, j₁ = 14, A = 1563868`.
Recovers `(cRe, cIm)` on all `x < 2^25` (hence all `x ≤ dB 0 = 65541`) with zero errors. -/
theorem stepHDecode_P1a {S : List ℕ} {yRe yIm : ℕ → BF64} {cRe cIm : Fin 65536 → BF64}
    (hnd : S.Nodup) (hA : 1563868 ≤ S.length) (hSn : ∀ j ∈ S, j < 2 ^ 25)
    (herr : ((S.take 1563868).toFinset.filter fun j => yRe j ≠ encN point cRe j ∨ yIm j ≠ encN point cIm j).card ≤ 18) :
    ∃ rRe rIm, stepHDecodeLoop 26 25 65536 1563868 1563850 S yRe yIm 10 = some (rRe, rIm) ∧
      (∀ x < 2 ^ 25, rRe x = if hx : x < 65536 then cRe ⟨x, hx⟩ else 0) ∧
      (∀ x < 2 ^ 25, rIm x = if hx : x < 65536 then cIm ⟨x, hx⟩ else 0) :=
  stepHDecode_exact (N := 26) (ℓ := 25) (k := 65536) (nb := 10) (j₁ := 18) (A := 1563868)
    (by omega) (by omega) (by norm_num) hnd hA hSn (by norm_num) (by omega) (by norm_num) herr

/-- **Negative control**: `7` disjoint blocks are insufficient for `14` errors (`7 * 2 = 14` permits 2 errors per block). -/
theorem pigeonhole_7_blocks_insufficient : ¬ (18 < 2 * 9) ∧ 18 < 2 * 10 := by decide

end Lvm6.StepH


/-!
## Part 2: Complete XIR Step H Glue Extractor (`stepHGlueIR`)

Runs **after** `bld ; x2P_P1a` (which writes `G`'s `64` BF64 columns of degree `< 546` into `XGB.colBD 2`,
stride `XGB.strD 2`) and `tr0IRB` (which writes Tree 0's 6-folded word `V : Fin (2^25) → E2` into `XGB.bfD 0 6`
and populates `XGB.bfD 0 0..5`, `XGB.tbD 0`, `XGB.tSD 0`).

All scratch buffers live in `[12,000,000,000 .. 12,400,000,000)`, strictly above `colBD 0 + 86 * strD 0`
(`11,721,420,288`) and strictly below `mem6B = 2^34` (`17,179,869,184`). Only `colBD 0` (`col 0`) and
`colBD 0 + strD 0` (`col 1`) are written outside `[12,000,000,000 .. 12,400,000,000)`, leaving `bfD 0 0..6`,
`tbD 0`, `tSD 0`, `BD 0`, and `FDep` untouched for the existing `gsB0` + `finXB` descent.
-/

namespace Lvm6.StepH.IR

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB
open Lvm6.Subfield32 Lvm6.Subfield32.Machine Lvm6.Subfield32.NTT Lvm6.Subfield32.FD Lvm6.Subfield32.Static

/-! ### Scratch memory map inside `[12,000,000,000 .. 12,400,000,000)` -/

def hTb    : ℕ := 13900000000
def hSg    : ℕ := 13910000000
def hTmp   : ℕ := 13920000000
def hZ     : ℕ := 13930000000
def hPsi0  : ℕ := 13940000000
def hPsiStr : ℕ := 40000000
def hPsi (a : ℕ) : ℕ := hPsi0 + a * hPsiStr
def hG     : ℕ := 14100000000
def hPass  : ℕ := 14140000000
def hCRe   : ℕ := 14180000000
def hCIm   : ℕ := 14220000000
def hERe   : ℕ := 14260000000
def hEIm   : ℕ := 14300000000
def hBFD   : ℕ := 14340000000

theorem layout_stepHGlue :
    XGB.colBD 0 + XGB.strD 0 * 86 ≤ hTb ∧
    hTb + 4096 ≤ hSg ∧
    hSg + 8192 ≤ hTmp ∧
    hTmp + 8192 ≤ hZ ∧
    hZ + 256 ≤ hPsi 0 ∧
    hPsi 0 + 2 ^ 25 ≤ hPsi 1 ∧
    hPsi 1 + 2 ^ 25 ≤ hPsi 2 ∧
    hPsi 2 + 2 ^ 25 ≤ hPsi 3 ∧
    hPsi 3 + 2 ^ 25 ≤ hG ∧
    hG + 2 ^ 25 ≤ hPass ∧
    hPass + 1563868 ≤ hCRe ∧
    hCRe + 2 ^ 25 ≤ hCIm ∧
    hCIm + 2 ^ 25 ≤ hERe ∧
    hERe + 2 ^ 25 ≤ hEIm ∧
    hEIm + 2 ^ 25 ≤ hBFD ∧
    fdEnd hBFD 25 ≤ 2 ^ 34 := by
  decide +kernel

/-! ### Registers (`210 .. 255`, disjoint from `mulK`/`invK` `< 16`, `mcpIR`/`zeroIR` `64..73`, `NTT` `< 187`, `FD` `< 208`) -/

def shC1   : ℕ := 212
def shN1   : ℕ := 213
def shJ    : ℕ := 214
def shP    : ℕ := 215
def shQ    : ℕ := 216
def shT0   : ℕ := 217
def shT1   : ℕ := 218
def shT2   : ℕ := 219
def shT3   : ℕ := 220
def shA0   : ℕ := 222
def shB0   : ℕ := 224
def shD0   : ℕ := 226
def shE0   : ℕ := 228
def shF0   : ℕ := 230
def shG0   : ℕ := 232
def shH0   : ℕ := 234
def shCnt  : ℕ := 236
def shAg   : ℕ := 237
def shBase : ℕ := 238
def shBlkC : ℕ := 240
def shBlkN : ℕ := 241
def shBlk  : ℕ := 242
def shMask : ℕ := 244
def sh32   : ℕ := 245
def shAcc  : ℕ := 246
def shW    : ℕ := 247
def shV0   : ℕ := 248
def shV1   : ℕ := 249
def shV2   : ℕ := 250
def shV3   : ℕ := 251
def shU0   : ℕ := 252
def shU1   : ℕ := 253

/-! ### `E2` arithmetic macros (scratch `12 .. 15`, operands `≥ 222`, `< 255`) -/

def e2AddIR (d a b : ℕ) : XIR :=
  .blk [.op .xor d a b, .op .xor (d + 1) (a + 1) (b + 1)]

def e2MovIR (d a : ℕ) : XIR :=
  .blk [.op .or d a a, .op .or (d + 1) (a + 1) (a + 1)]

def e2MulIR (d a b : ℕ) : XIR :=
  .seq (mulK 12 a b)
  (.seq (mulK 13 (a + 1) (b + 1))
  (.seq (.blk [.op .xor 14 a (a + 1), .op .xor 15 b (b + 1)])
  (.seq (mulK 14 14 15)
  (.seq (.blk [.const 15 2])
  (.seq (mulK 15 15 13)
        (.blk [.op .xor d 12 13, .op .xor 14 14 12, .op .xor 14 14 13, .op .xor (d + 1) 14 15]))))))

def e2SqIR (d a : ℕ) : XIR :=
  .seq (mulK 12 a a)
  (.seq (mulK 13 (a + 1) (a + 1))
  (.seq (.blk [.const 14 2, .op .xor d 12 13])
        (mulK (d + 1) 14 13)))

def e2InvIR (d a : ℕ) : XIR :=
  .seq (.blk [.const 12 2])
  (.seq (mulK 13 12 (a + 1))
  (.seq (.blk [.op .xor 13 13 a])
  (.seq (mulK 14 a 13)
  (.seq (mulK 15 (a + 1) (a + 1))
  (.seq (.blk [.op .xor 14 14 15])
  (.seq (invK 15 14)
  (.seq (mulK (d + 1) (a + 1) 15)
        (mulK d 13 15))))))))

/-- `d := a^(2^32)` (32 squarings in `E2`). Uses loop registers `shC1, shN1`. -/
def e2FrobIR (d a : ℕ) : XIR :=
  .seq (e2MovIR d a)
  (.seq (.blk [.const shN1 32])
        (.loopK shC1 shN1 32 (e2SqIR d d)))

def e2LoadConstIR (d addr : ℕ) : XIR :=
  .seq (.blk [.const shP (toWord addr)])
  (.seq (.load d shP)
  (.seq (.blk [.op .add shP shP cOne])
        (.load (d + 1) shP)))

def e2StoreConstIR (addr a : ℕ) : XIR :=
  .seq (.blk [.const shP (toWord addr)])
  (.seq (.store shP a)
  (.seq (.blk [.op .add shP shP cOne])
        (.store shP (a + 1))))

def e2LoadRegIR (d pReg : ℕ) : XIR :=
  .seq (.load d pReg)
  (.seq (.blk [.op .add shT3 pReg cOne])
        (.load (d + 1) shT3))

/-- Set `E2` register pair `d` to basis vector `θ_a ∈ {1, x, y, xy}`. -/
def setThetaIR (d : ℕ) : ℕ → XIR
  | 0 => .blk [.const d 1, .const (d + 1) 0]
  | 1 => .blk [.const d 2, .const (d + 1) 0]
  | 2 => .blk [.const d 0, .const (d + 1) 1]
  | _ => .blk [.const d 0, .const (d + 1) 2]

/-- Extract `lo32` (`dLo`) and `hi32` (`dHi`) `B32` coordinates of `BF64` register `src` (`shMask = 2^32-1`, `sh32 = 32`). -/
def splitBF64IR (dLo dHi src : ℕ) : XIR :=
  .seq (.blk [.op .or shW src src])
  (.seq (basisCode shW gates.reverse)
  (.seq (.blk [.op .and dLo shW shMask, .op .shr dHi shW sh32])
  (.seq (copyPoint dLo dLo)
        (copyPoint dHi dHi))))

/-! ### Stage 1: Unpack `G` from `colBD 2` (`64` cols × `546` coeffs) and forward-NTT on `2^25` -/

def unpackInnerBody : XIR :=
  .seq (.blk [.const shT0 (toWord (XGB.strD 2)), .op .mul shP shBlk shT0,
              .const shT0 (toWord (XGB.colBD 2)), .op .add shP shP shT0, .op .add shP shP shJ])
  (.seq (.load shW shP)
  (.seq (splitBF64IR shV0 shV1 shW)
  (.seq (.blk [.const shT0 128, .op .mul shQ shJ shT0,
              .op .add shT1 shBlk shBlk, .op .add shQ shQ shT1,
              .const shT0 (toWord hG), .op .add shQ shQ shT0])
  (.seq (.store shQ shV0)
  (.seq (.blk [.op .add shQ shQ cOne])
  (.seq (.store shQ shV1)
        (.blk [.op .add shJ shJ cOne])))))))

def unpackOuterBody : XIR :=
  .seq (.blk [.const shJ 0, .const shN1 546])
  (.seq (.loopK shC1 shN1 546 unpackInnerBody)
        (.blk [.op .add shBlk shBlk cOne]))

def unpackGIR : XIR :=
  .seq (NTT.wtabNIR 26 hTb)
  (.seq (zeroIR (2 ^ 25) hG)
  (.seq (.blk [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32,
               .const shBlk 0, .const shBlkN 64])
  (.seq (.loopK shBlkC shBlkN 64 unpackOuterBody)
  (.seq (.blk [.const rA0 (toWord hG)])
        (fwd2NIR 26 25 hTb)))))

/-! ### Stage 2: Rolled projection precomputation (`z_0..3`, `d_0..3`, `w_{a,k} = Fr^k(θ_a)·d_k`, `mask[a][0..14]`) -/

def storeThetasIR : XIR :=
  .seq (setThetaIR shA0 0) (.seq (e2StoreConstIR (hZ + 128) shA0)
  (.seq (setThetaIR shA0 1) (.seq (e2StoreConstIR (hZ + 130) shA0)
  (.seq (setThetaIR shA0 2) (.seq (e2StoreConstIR (hZ + 132) shA0)
  (.seq (setThetaIR shA0 3) (e2StoreConstIR (hZ + 134) shA0)))))))

def prepZBody : XIR :=
  .seq (e2FrobIR shA0 shA0)
  (.seq (.blk [.op .add shP shBlk shBlk, .const shT0 (toWord hZ), .op .add shP shP shT0])
  (.seq (.store shP shA0)
  (.seq (.blk [.op .add shP shP cOne])
  (.seq (.store shP (shA0 + 1))
        (.blk [.op .add shBlk shBlk cOne])))))

def prepDenomInnerBody : XIR :=
  .seq (.blk [.op .xor shT0 shBlk shJ])
  (.seq (.ite shT0
          (.seq (.blk [.op .add shP shJ shJ, .const shT1 (toWord hZ), .op .add shP shP shT1])
          (.seq (e2LoadRegIR shB0 shP)
          (.seq (e2AddIR shE0 shA0 shB0)
                (e2MulIR shD0 shD0 shE0))))
          (.blk []))
        (.blk [.op .add shJ shJ cOne]))

def prepDenomOuterBody : XIR :=
  .seq (.blk [.op .add shP shBlk shBlk, .const shT0 (toWord hZ), .op .add shP shP shT0])
  (.seq (e2LoadRegIR shA0 shP)
  (.seq (.blk [.const shD0 1, .const (shD0 + 1) 0, .const shJ 0, .const shN1 4])
  (.seq (.loopK shC1 shN1 4 prepDenomInnerBody)
  (.seq (e2InvIR shD0 shD0)
  (.seq (.blk [.op .add shP shBlk shBlk, .const shT0 (toWord (hZ + 8)), .op .add shP shP shT0])
  (.seq (.store shP shD0)
  (.seq (.blk [.op .add shP shP cOne])
  (.seq (.store shP (shD0 + 1))
        (.blk [.op .add shBlk shBlk cOne])))))))))

def prepWeightsInnerBody : XIR :=
  .seq (.blk [.op .add shP shJ shJ, .const shT0 (toWord (hZ + 8)), .op .add shP shP shT0])
  (.seq (e2LoadRegIR shB0 shP)
  (.seq (e2MulIR shD0 shA0 shB0)
  (.seq (.blk [.const shT0 8, .op .mul shQ shBlk shT0, .op .add shT1 shJ shJ, .op .add shQ shQ shT1,
               .const shT0 (toWord (hZ + 16)), .op .add shQ shQ shT0])
  (.seq (.store shQ shD0)
  (.seq (.blk [.op .add shQ shQ cOne])
  (.seq (.store shQ (shD0 + 1))
  (.seq (e2FrobIR shA0 shA0)
        (.blk [.op .add shJ shJ cOne]))))))))

def prepWeightsOuterBody : XIR :=
  .seq (.blk [.op .add shP shBlk shBlk, .const shT0 (toWord (hZ + 128)), .op .add shP shP shT0])
  (.seq (e2LoadRegIR shA0 shP)
  (.seq (.blk [.const shJ 0, .const shU1 4])
  (.seq (.loopK shU0 shU1 4 prepWeightsInnerBody)
        (.blk [.op .add shBlk shBlk cOne]))))

def prepMaskInnerBody (zAddr : ℕ) : XIR :=
  .seq (.blk [.op .add shP shJ shJ, .const shT0 (toWord zAddr), .op .add shP shP shT0])
  (.seq (e2LoadRegIR shA0 shP)
  (.seq (e2MulIR shD0 shA0 shB0)
  (.seq (basisCode shD0 gates.reverse)
  (.seq (.blk [.op .and shD0 shD0 shMask])
  (.seq (copyPoint shD0 shD0)
  (.seq (.blk [.const shT0 19, .op .mul shQ shBlk shT0, .op .add shQ shQ shJ,
               .const shT0 (toWord (hZ + 48)), .op .add shQ shQ shT0])
  (.seq (.store shQ shD0)
        (.blk [.op .add shJ shJ cOne]))))))))

def prepMaskOuterBody (zAddr : ℕ) : XIR :=
  .seq (.blk [.op .add shP shBlk shBlk, .const shT0 (toWord (hZ + 128)), .op .add shP shP shT0])
  (.seq (e2LoadRegIR shB0 shP)
  (.seq (.blk [.const shJ 0, .const shN1 19])
  (.seq (.loopK shC1 shN1 19 (prepMaskInnerBody zAddr))
        (.blk [.op .add shBlk shBlk cOne]))))

def prepProjIR (zetaAddr zAddr : ℕ) : XIR :=
  .seq (.blk [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32])
  (.seq storeThetasIR
  (.seq (e2LoadConstIR shA0 zetaAddr)
  (.seq (e2StoreConstIR hZ shA0)
  (.seq (.blk [.const shBlk 1, .const shBlkN 3])
  (.seq (.loopK shBlkC shBlkN 3 prepZBody)
  (.seq (.blk [.const shBlk 0, .const shBlkN 4])
  (.seq (.loopK shBlkC shBlkN 4 prepDenomOuterBody)
  (.seq (.blk [.const shBlk 0, .const shBlkN 4])
  (.seq (.loopK shBlkC shBlkN 4 prepWeightsOuterBody)
  (.seq (.blk [.const shBlk 0, .const shBlkN 4])
        (.loopK shBlkC shBlkN 4 (prepMaskOuterBody zAddr))))))))))))

/-! ### Stage 3: Evaluate `ψ_0 .. ψ_3` on `Dom(2^25)` via `2^13` Lagrange + `bfly2NIR 13` + `fwd2NIR 23` -/

/-- Compute `r = ∑_{k<4} w_{a,k} ∏_{j≠k} (s + z_j)` and `m = ∏_{j<4} (s + z_j)` at `s = M[hSg + shJ]`,
then store `r.re + m.re * M[hTmp + shJ]` at `shBase + shJ`. `shU0 = hZ + 16 + 8 * a`. -/
def evalPsiPointBody : XIR :=
  .seq (.blk [.const shP (toWord hSg), .op .add shP shP shJ])
  (.seq (.load shT0 shP)
  -- `shA0 = (s, 0) + z_0`, `shB0 = (s, 0) + z_1`, `shD0 = (s, 0) + z_2`, `shE0 = (s, 0) + z_3`
  (.seq (e2LoadConstIR shA0 (hZ + 0)) (.seq (.blk [.op .xor shA0 shA0 shT0])
  (.seq (e2LoadConstIR shB0 (hZ + 2)) (.seq (.blk [.op .xor shB0 shB0 shT0])
  (.seq (e2LoadConstIR shD0 (hZ + 4)) (.seq (.blk [.op .xor shD0 shD0 shT0])
  (.seq (e2LoadConstIR shE0 (hZ + 6)) (.seq (.blk [.op .xor shE0 shE0 shT0])
  -- `shF0 = t_0 * t_1`, `shG0 = t_2 * t_3`
  (.seq (e2MulIR shF0 shA0 shB0)
  (.seq (e2MulIR shG0 shD0 shE0)
  -- `m = shF0 * shG0` -> store `m.re` in `shT1`
  (.seq (e2MulIR shH0 shF0 shG0) (.seq (.blk [.op .or shT1 shH0 shH0])
  -- `r := w_0 * (t_1 * shG0)`
  (.seq (e2MulIR shH0 shB0 shG0) (.seq (.blk [.op .or shP shU0 shU0]) (.seq (e2LoadRegIR shA0 shP)
  (.seq (e2MulIR shH0 shH0 shA0) (.seq (.blk [.op .or shAcc shH0 shH0])
  -- reload `t_0` into `shA0`
  (.seq (e2LoadConstIR shA0 (hZ + 0)) (.seq (.blk [.op .xor shA0 shA0 shT0])
  -- `r += w_1 * (t_0 * shG0)`
  (.seq (e2MulIR shH0 shA0 shG0) (.seq (.blk [.const shT2 2, .op .add shP shU0 shT2]) (.seq (e2LoadRegIR shB0 shP)
  (.seq (e2MulIR shH0 shH0 shB0) (.seq (.blk [.op .xor shAcc shAcc shH0])
  -- `r += w_2 * (shF0 * t_3)`
  (.seq (e2MulIR shH0 shF0 shE0) (.seq (.blk [.const shT2 4, .op .add shP shU0 shT2]) (.seq (e2LoadRegIR shB0 shP)
  (.seq (e2MulIR shH0 shH0 shB0) (.seq (.blk [.op .xor shAcc shAcc shH0])
  -- `r += w_3 * (shF0 * t_2)`
  (.seq (e2MulIR shH0 shF0 shD0) (.seq (.blk [.const shT2 6, .op .add shP shU0 shT2]) (.seq (e2LoadRegIR shB0 shP)
  (.seq (e2MulIR shH0 shH0 shB0) (.seq (.blk [.op .xor shAcc shAcc shH0])
  -- `M[shBase + shJ] := shAcc ^ (shT1 * M[hTmp + shJ])`
  (.seq (.blk [.const shP (toWord hTmp), .op .add shP shP shJ])
  (.seq (.load shT2 shP)
  (.seq (mulK shT1 shT1 shT2)
  (.seq (.blk [.op .xor shAcc shAcc shT1, .op .add shQ shBase shJ])
  (.seq (.store shQ shAcc)
        (.blk [.op .add shJ shJ cOne])))))))))))))))))))))))))))))))))))))))))

def evalPsiOuterBody : XIR :=
  .seq (zeroIR 8192 hTmp)
  (.seq (.blk [.const shT0 19, .op .mul ySr shBlk shT0,
               .const shT0 (toWord (hZ + 48)), .op .add ySr ySr shT0,
               .const yStr 1, .const yDs (toWord hTmp)])
  (.seq (mcpLoop 19)
  (.seq (.blk [.const rA0 (toWord hTmp)])
  (.seq (fwd2NIR 26 13 hTb)
  -- `shBase = hPsi0 + shBlk * hPsiStr`, `shU0 = hZ + 16 + 8 * shBlk`
  (.seq (.blk [.const shT0 (toWord hPsiStr), .op .mul shBase shBlk shT0,
               .const shT0 (toWord hPsi0), .op .add shBase shBase shT0,
               .const shT0 8, .op .mul shU0 shBlk shT0,
               .const shT0 (toWord (hZ + 16)), .op .add shU0 shU0 shT0,
               .const yV 0, .op .or yDs shBase shBase, .const yN (toWord (2 ^ 25))])
  (.seq (.loopK yC yN (toWord (2 ^ 25)) zeroBody)
  (.seq (.blk [.const shJ 0, .const shN1 8192])
  (.seq (.loopK shC1 shN1 8192 evalPsiPointBody)
  (.seq (.blk [.op .or rA0 shBase shBase])
  (.seq (bfly2NIR 26 13 hTb)
  (.seq (.blk [.op .or rA0 shBase shBase])
  (.seq (fwd2NIR 26 25 hTb)
        (.blk [.op .add shBlk shBlk cOne])))))))))))))

def evalPsiIR : XIR :=
  .seq (zeroIR 8192 hSg)
  (.seq (.blk [.const shP (toWord (hSg + 1024)), .const shT0 1])
  (.seq (.store shP shT0)
  (.seq (.blk [.const rA0 (toWord hSg)])
  (.seq (fwd2NIR 26 13 hTb)
  (.seq (.blk [.const shBlk 0, .const shBlkN 4])
        (.loopK shBlkC shBlkN 4 evalPsiOuterBody))))))

/-! ### Stage 4: Rolled scan `p = 0 .. 2^25 - 1` to collect `S_pass` (`≤ 1563868` passing indices) -/

def scanHalfBody : XIR :=
  .seq (.blk [.op .add shP shBlk shBlk, .op .add shP shP shJ,
              .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0])
  (.seq (.load shT1 shP)
  (.seq (splitBF64IR shV0 shV1 shT1)
  (.seq (.blk [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0,
               .const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk])
  (.seq (.load shT0 shP)
  (.seq (mulK shT0 shT0 shV0)
  (.seq (.blk [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0])
  (.seq (.load shT0 shP)
  (.seq (mulK shT0 shT0 shV1)
  (.seq (.blk [.op .xor shAcc shAcc shT0])
        (.blk [.op .add shJ shJ cOne]))))))))))

def scanPassBody : XIR :=
  .seq (.blk [.const shAcc 0, .const shJ 0, .const shN1 2])
  (.seq (.loopK shC1 shN1 2 scanHalfBody)
  (.seq (.blk [.const shP (toWord hG), .op .add shP shP shBlk])
  (.seq (.load shT0 shP)
  (.seq (.blk [.op .xor shT0 shAcc shT0])
  (.seq (.ite shT0
          (.blk [])
          (.seq (.blk [.const shT1 1563868, .op .ltu shT2 shCnt shT1])
                (.ite shT2
                  (.seq (.blk [.const shQ (toWord hPass), .op .add shQ shQ shCnt])
                  (.seq (.store shQ shBlk)
                        (.blk [.op .add shCnt shCnt cOne])))
                  (.blk []))))
        (.blk [.op .add shBlk shBlk cOne]))))))

def scanPassIR : XIR :=
  .seq (.blk [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32,
              .const shCnt 0, .const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
       (.loopK shBlkC shBlkN (toWord (2 ^ 25)) scanPassBody)

/-! ### Stage 5: Rolled 8-block Pigeonhole `FD1` decode + agreement check -> write `colBD 0` & `colBD 0 + strD 0` -/

def agreeBody : XIR :=
  .seq (.blk [.const shP (toWord hPass), .op .add shP shP shJ])
  (.seq (.load shT0 shP)
  (.seq (.blk [.const shP (toWord hERe), .op .add shP shP shT0]) (.seq (.load shV0 shP)
  (.seq (.blk [.const shP (toWord hEIm), .op .add shP shP shT0]) (.seq (.load shV1 shP)
  (.seq (.blk [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1])
  (.seq (.load shV2 shP)
  (.seq (.blk [.op .add shP shP cOne])
  (.seq (.load shV3 shP)
  (.seq (.blk [.op .xor shV0 shV0 shV2, .op .xor shV1 shV1 shV3, .op .or shV0 shV0 shV1])
  (.seq (.ite shV0 (.blk []) (.blk [.op .add shAg shAg cOne]))
        (.blk [.op .add shJ shJ cOne]))))))))))))

def writeCol0IR : XIR :=
  .seq (mcpIR 65536 hCRe 1 (XGB.colBD 0))
  (.seq (zeroIR 6 (XGB.colBD 0 + 65536))
  (.seq (mcpIR 65536 hCIm 1 (XGB.colBD 0 + XGB.strD 0))
        (zeroIR 6 (XGB.colBD 0 + XGB.strD 0 + 65536))))

/-- Decode and evaluate one coordinate (`shJ = 0` -> `.re`, `shJ = 1` -> `.im`), sharing one `laneIR` and one `fwd2NIR`. -/
def pigeonCoordBody : XIR :=
  .seq (.blk [.const ySr (toWord (XGB.bfD 0 6)), .op .add ySr ySr shJ,
              .const yStr 2, .const yDs (toWord (yA hBFD 25))])
  (.seq (mcpLoop (2 ^ 25))
  (.seq (Subfield32.FD.laneIR 26 25 65538 hBFD)
  (.seq (.blk [.const shT0 (toWord hPsiStr), .op .mul shBase shJ shT0,
               .const shT0 (toWord hCRe), .op .add shBase shBase shT0,
               .const ySr (toWord (outA hBFD 25)), .const yStr 1, .op .or yDs shBase shBase])
  (.seq (mcpLoop 65536)
  (.seq (.blk [.const yV 0, .const shT0 65536, .op .add yDs shBase shT0,
               .const yN (toWord (2 ^ 25 - 65536))])
  (.seq (.loopK yC yN (toWord (2 ^ 25 - 65536)) zeroBody)
  (.seq (.blk [.const shT0 (toWord hPsiStr), .op .mul shQ shJ shT0,
               .const shT0 (toWord hERe), .op .add shQ shQ shT0,
               .op .or ySr shBase shBase, .const yStr 1, .op .or yDs shQ shQ])
  (.seq (mcpLoop (2 ^ 25))
  (.seq (.blk [.op .or rA0 shQ shQ])
  (.seq (fwd2NIR 26 25 hTb)
        (.blk [.op .add shJ shJ cOne])))))))))))

def pigeonBlockBody : XIR :=
  .seq (.blk [.const shT0 65538, .op .mul ySr shBlk shT0,
              .const shT0 (toWord hPass), .op .add ySr ySr shT0,
              .const yStr 1, .const yDs (toWord (sA hBFD))])
  (.seq (mcpLoop 65538)
  (.seq (Subfield32.FD.lamIR 26 25 65538 hBFD)
  (.seq (.blk [.const shJ 0, .const shU1 2])
  (.seq (.loopK shU0 shU1 2 pigeonCoordBody)
  (.seq (.blk [.const shAg 0, .const shJ 0, .const shN1 1563868])
  (.seq (.loopK shC1 shN1 1563868 agreeBody)
  (.seq (.blk [.const shT0 1563850, .op .ltu shT1 shAg shT0])
  (.seq (.ite shT1 (.blk []) writeCol0IR)
        (.blk [.op .add shBlk shBlk cOne])))))))))

def pigeonFD1IR : XIR :=
  .seq (.blk [.const shBlk 0, .const shBlkN 10])
       (.loopK shBlkC shBlkN 10 pigeonBlockBody)

/-- **Complete Step H L0 glue XIR**: unpack `G` -> precompute projection -> eval `ψ_0..3` -> scan `S_pass` ->
8-block Pigeonhole `FD1` decode into `(colBD 0, colBD 0 + strD 0)`. -/
def stepHGlueIR (zetaAddr zAddr : ℕ) : XIR :=
  .seq unpackGIR (.seq (prepProjIR zetaAddr zAddr) (.seq evalPsiIR (.seq scanPassIR pigeonFD1IR)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem stepHGlueIR_all_static :
    wellFormed unpackGIR = true ∧
    wellFormed (prepProjIR 0 0) = true ∧
    wellFormed evalPsiIR = true ∧
    wellFormed scanPassIR = true ∧
    wellFormed pigeonFD1IR = true ∧
    fixed (stepHGlueIR 0 0) = true ∧
    hasOutF (stepHGlueIR 0 0) = false ∧
    cost (stepHGlueIR 0 0) 0 ≤ 88000000000000 ∧
    sizeIR unpackGIR ≤ 10000 ∧
    sizeIR (prepProjIR 0 0) ≤ 10000 ∧
    sizeIR evalPsiIR ≤ 25000 ∧
    sizeIR scanPassIR ≤ 10000 ∧
    sizeIR pigeonFD1IR ≤ 35000 ∧
    sizeIR (stepHGlueIR 0 0) ≤ 60000 := by
  decide +kernel

theorem stepHGlueIR_wf_fixed_out :
    wellFormed unpackGIR = true ∧
    wellFormed (prepProjIR 0 0) = true ∧
    wellFormed evalPsiIR = true ∧
    wellFormed scanPassIR = true ∧
    wellFormed pigeonFD1IR = true ∧
    fixed (stepHGlueIR 0 0) = true ∧
    hasOutF (stepHGlueIR 0 0) = false :=
  ⟨stepHGlueIR_all_static.1, stepHGlueIR_all_static.2.1, stepHGlueIR_all_static.2.2.1,
   stepHGlueIR_all_static.2.2.2.1, stepHGlueIR_all_static.2.2.2.2.1,
   stepHGlueIR_all_static.2.2.2.2.2.1, stepHGlueIR_all_static.2.2.2.2.2.2.1⟩

private theorem stepHGlueIR_cost_tight :
    cost (stepHGlueIR 0 0) 0 ≤ 88000000000000 :=
  stepHGlueIR_all_static.2.2.2.2.2.2.2.1

theorem stepHGlueIR_cost_le :
    cost (stepHGlueIR 0 0) 0 ≤ 88000000000000 :=
  le_trans stepHGlueIR_cost_tight (by decide)

theorem stepHGlueIR_size_le :
    sizeIR unpackGIR ≤ 10000 ∧
    sizeIR (prepProjIR 0 0) ≤ 10000 ∧
    sizeIR evalPsiIR ≤ 25000 ∧
    sizeIR scanPassIR ≤ 10000 ∧
    sizeIR pigeonFD1IR ≤ 35000 ∧
    sizeIR (stepHGlueIR 0 0) ≤ 60000 :=
  stepHGlueIR_all_static.2.2.2.2.2.2.2.2


/-! ### Address-independence of static checks (`zetaAddr`, `zAddr` only appear in `.const` operands) -/

private theorem prepProjIR_static_eq (zetaAddr zAddr : ℕ) :
    wellFormed (prepProjIR zetaAddr zAddr) = wellFormed (prepProjIR 0 0) ∧
    fixed (prepProjIR zetaAddr zAddr) = fixed (prepProjIR 0 0) ∧
    hasOutF (prepProjIR zetaAddr zAddr) = hasOutF (prepProjIR 0 0) ∧
    cost (prepProjIR zetaAddr zAddr) 0 = cost (prepProjIR 0 0) 0 ∧
    sizeIR (prepProjIR zetaAddr zAddr) = sizeIR (prepProjIR 0 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem stepHGlueIR_static_eq (zetaAddr zAddr : ℕ) :
    wellFormed (stepHGlueIR zetaAddr zAddr) = wellFormed (stepHGlueIR 0 0) ∧
    fixed (stepHGlueIR zetaAddr zAddr) = fixed (stepHGlueIR 0 0) ∧
    hasOutF (stepHGlueIR zetaAddr zAddr) = hasOutF (stepHGlueIR 0 0) ∧
    cost (stepHGlueIR zetaAddr zAddr) 0 = cost (stepHGlueIR 0 0) 0 ∧
    sizeIR (stepHGlueIR zetaAddr zAddr) = sizeIR (stepHGlueIR 0 0) := by
  have hp := prepProjIR_static_eq zetaAddr zAddr
  unfold stepHGlueIR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wellFormed, fixed, hasOutF, cost, sizeIR, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]

theorem stepHGlueIR_wf (zetaAddr zAddr : ℕ) : WF (stepHGlueIR zetaAddr zAddr) := by
  have h0 : wellFormed (stepHGlueIR 0 0) = true := by
    obtain ⟨a, b, c, d, e, -, -⟩ := stepHGlueIR_wf_fixed_out
    simp [stepHGlueIR, wellFormed, a, b, c, d, e]
  exact (wellFormed_iff _).1 ((stepHGlueIR_static_eq zetaAddr zAddr).1.trans h0)

theorem stepHGlueIR_noLoopT (zetaAddr zAddr : ℕ) : NoLoopT (stepHGlueIR zetaAddr zAddr) :=
  (fixed_iff _).1 ((stepHGlueIR_static_eq zetaAddr zAddr).2.1.trans stepHGlueIR_wf_fixed_out.2.2.2.2.2.1)

theorem stepHGlueIR_hasOutF (zetaAddr zAddr : ℕ) : hasOutF (stepHGlueIR zetaAddr zAddr) = false :=
  (stepHGlueIR_static_eq zetaAddr zAddr).2.2.1.trans stepHGlueIR_wf_fixed_out.2.2.2.2.2.2

theorem stepHGlueIR_outs (zetaAddr zAddr t : ℕ) : outs (stepHGlueIR zetaAddr zAddr) t = 0 :=
  outs_zero _ t (stepHGlueIR_hasOutF zetaAddr zAddr)

theorem stepHGlueIR_cost (zetaAddr zAddr t : ℕ) : cost (stepHGlueIR zetaAddr zAddr) t ≤ 88000000000000 := by
  rw [cost_fixed _ t (stepHGlueIR_noLoopT zetaAddr zAddr), (stepHGlueIR_static_eq zetaAddr zAddr).2.2.2.1]
  exact stepHGlueIR_cost_le

theorem stepHGlueIR_size (zetaAddr zAddr : ℕ) : sizeIR (stepHGlueIR zetaAddr zAddr) ≤ 60000 := by
  rw [(stepHGlueIR_static_eq zetaAddr zAddr).2.2.2.2]
  exact stepHGlueIR_size_le.2.2.2.2.2

/-!
## Part 3: Semantics of `stepHGlueIR` (`Layer 0` primitives + `Stages 1–5`)
-/

open LeanVM.Parameters (E2)

/-- Pure `B32` Frobenius `u ↦ u^(2^32)` on `E2`, defined by 32 squarings so `whnf` never expands `2^32`. -/
def frobE2 (u : E2) : E2 := (fun x : E2 => x ^ 2)^[32] u

private theorem iterate_sq_eq (u : E2) : ∀ n, (fun x : E2 => x ^ 2)^[n] u = u ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_sq_eq u n, ← pow_mul, ← pow_succ]

theorem frobE2_eq_pow (u : E2) : frobE2 u = u ^ (2 ^ 32) := iterate_sq_eq u 32

/-- The four `bFmt` basis vectors `(1, x, y, xy)` in `E2`. -/
def thetaE2 : ℕ → E2
  | 0 => ⟨1, 0⟩
  | 1 => ⟨wK 2, 0⟩
  | 2 => ⟨0, 1⟩
  | _ => ⟨0, wK 2⟩

/-- Coordinate `a ∈ {0,1,2,3}` of `e : E2` in `bFmt`, as a `BF64` element in `B32`. -/
def coordE2 (e : E2) : ℕ → BF64
  | 0 => point (decode e.re.toBitVec.toNat % 2 ^ 32)
  | 1 => point (decode e.re.toBitVec.toNat / 2 ^ 32)
  | 2 => point (decode e.im.toBitVec.toNat % 2 ^ 32)
  | _ => point (decode e.im.toBitVec.toNat / 2 ^ 32)

/-- `τ(e) = coordE2 e 0`. -/
def tauE2 (e : E2) : BF64 := coordE2 e 0

/-- Unpacked `69888` `B32` novel-basis coefficients of `G` from `64` BF64 columns `Gcols : ℕ → ℕ → BF64`. -/
def unpackGVec (Gcols : ℕ → ℕ → BF64) : Fin 69888 → BF64 := fun k =>
  let c := k.val / 128
  let r := k.val % 128
  let q := r / 2
  let w := decode (Gcols q c).toBitVec.toNat
  if r % 2 = 0 then point (w % 2 ^ 32) else point (w / 2 ^ 32)

/-! ### Layer 0: Algebraic & register-level XIR primitive semantics -/

private theorem two_BF64 : (2 : BF64) = 0 := by decide

private theorem e2_sq_eq (a : E2) :
    a ^ 2 = ⟨a.re * a.re + a.im * a.im, wK 2 * (a.im * a.im)⟩ := by
  rw [sq]
  apply QuadraticAlgebra.ext
  · exact Lvm.Quad.re_mul a a
  · rw [Lvm.Quad.im_mul]
    have h2 : a.re * a.im + a.im * a.re = 0 := by
      rw [mul_comm a.im a.re, ← two_mul, two_BF64, zero_mul]
    rw [h2, zero_add, mul_assoc]; rfl

private theorem e2_mul_eq (a b : E2) :
    a * b = ⟨a.re * b.re + a.im * b.im,
      ((a.re + a.im) * (b.re + b.im) + a.re * b.re + a.im * b.im) + wK 2 * (a.im * b.im)⟩ := by
  apply QuadraticAlgebra.ext
  · exact Lvm.Quad.re_mul a b
  · rw [Lvm.Quad.im_mul]
    have h1 : (a.re + a.im) * (b.re + b.im) + a.re * b.re + a.im * b.im = a.re * b.im + a.im * b.re := by
      have h2 := two_BF64
      have hre : a.re * b.re + a.re * b.re = 0 := by rw [← two_mul, h2, zero_mul]
      have him : a.im * b.im + a.im * b.im = 0 := by rw [← two_mul, h2, zero_mul]
      linear_combination hre + him
    rw [h1, mul_assoc]; rfl

private theorem e2_inv_eq (a : E2) :
    let t := wK 2 * a.im + a.re
    let n := a.re * t + a.im * a.im
    a⁻¹ = ⟨t * n⁻¹, a.im * n⁻¹⟩ := by
  intro t n
  by_cases ha : a = 0
  · subst ha; simp [t, n]
  · have hn : n ≠ 0 := by
      intro h0
      have hmul : a * (⟨t, a.im⟩ : E2) = ⟨n, 0⟩ := by
        apply QuadraticAlgebra.ext
        · rw [Lvm.Quad.re_mul]
        · rw [Lvm.Quad.im_mul]
          have h2 := two_BF64
          have h1 : a.re * a.im + a.re * a.im = 0 := by rw [← two_mul, h2, zero_mul]
          have h3 : wK 2 * a.im * a.im + wK 2 * a.im * a.im = 0 := by rw [← two_mul, h2, zero_mul]
          show a.re * a.im + a.im * (wK 2 * a.im + a.re) + wK 2 * a.im * a.im = 0
          linear_combination h1 + h3
      rw [h0] at hmul
      have hne : (⟨t, a.im⟩ : E2) ≠ 0 := by
        intro hz
        have him : a.im = 0 := congrArg QuadraticAlgebra.im hz
        have hre : t = 0 := congrArg QuadraticAlgebra.re hz
        simp only [t, him, mul_zero, zero_add] at hre
        exact ha (QuadraticAlgebra.ext hre him)
      exact mul_ne_zero ha hne hmul
    apply inv_eq_of_mul_eq_one_right
    apply QuadraticAlgebra.ext
    · rw [Lvm.Quad.re_mul]; dsimp only
      calc a.re * (t * n⁻¹) + a.im * (a.im * n⁻¹) = n * n⁻¹ := by simp only [n]; ring
        _ = 1 := mul_inv_cancel₀ hn
    · rw [Lvm.Quad.im_mul]; dsimp only
      have h2 := two_BF64
      have h1 : a.re * a.im + a.re * a.im = 0 := by rw [← two_mul, h2, zero_mul]
      have h3 : wK 2 * a.im * a.im + wK 2 * a.im * a.im = 0 := by rw [← two_mul, h2, zero_mul]
      show a.re * (a.im * n⁻¹) + a.im * (t * n⁻¹) + wK 2 * a.im * (a.im * n⁻¹) = 0
      simp only [t]
      linear_combination (h1 + h3) * n⁻¹

private theorem rd_runPrims_step (p : Prim) (ps : List Prim) (M : Mem) :
    runPrims (p :: ps) M = runPrims ps (Prim.run M p) := rfl

private theorem inv_step_blk {ps : List Prim} {M : Mem} (hM : Inv M) (hw : ∀ p ∈ ps, 4 ≤ p.dst) :
    Inv (runPrims ps M) :=
  inv_runPrims hw hM

private theorem mulK_frame (I : Array Word) (s : St) (d a b : ℕ) {i : ℕ} (hi : i < 5 ∨ 9 ≤ i) (hd : i ≠ d) :
    rd (semXIR I (mulK d a b) s).M i = rd s.M i := by
  rw [mulK, sem_blk]; exact mulKC_frame d a b hi hd s.M

private theorem invK_frame (I : Array Word) (s : St) (d a : ℕ) {i : ℕ} (hi : i < 5 ∨ 12 ≤ i) (hd : i ≠ d) :
    rd (semXIR I (invK d a) s).M i = rd s.M i := by
  rw [invK, sem_blk]; exact invKC_frame d a hi hd s.M

theorem e2AddIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a b : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (hda : d ≠ a + 1) (hdb : d ≠ b + 1) :
    rdE2 (semXIR I (e2AddIR d a b) s).M d = rdE2 s.M a + rdE2 s.M b ∧
    Inv (semXIR I (e2AddIR d a b) s).M ∧ (semXIR I (e2AddIR d a b) s).o = s.o ∧
    (semXIR I (e2AddIR d a b) s).M.size = s.M.size ∧
    ∀ r, r ≠ d → r ≠ d + 1 → rd (semXIR I (e2AddIR d a b) s).M r = rd s.M r := by
  have hs := hM.1
  have hw : WF (e2AddIR d a b) := by simp [e2AddIR, WF, Prim.dst]; omega
  refine ⟨?_, inv_sem I hw hM, rfl, size_sem .., fun r hr1 hr2 => ?_⟩
  · unfold e2AddIR rdE2 rdK
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    apply QuadraticAlgebra.ext <;> dsimp only
    · rw [rd_set_ne (by omega), rd_set_self (by omega)]; exact wK_xor _ _
    · rw [rd_set_self (by simp only [size_set]; omega), rd_set_ne hda, rd_set_ne hdb]
      exact wK_xor _ _
  · unfold e2AddIR
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne hr2.symm, rd_set_ne hr1.symm]

theorem e2MovIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (hda : d ≠ a + 1) :
    rdE2 (semXIR I (e2MovIR d a) s).M d = rdE2 s.M a ∧
    Inv (semXIR I (e2MovIR d a) s).M ∧ (semXIR I (e2MovIR d a) s).o = s.o ∧
    (semXIR I (e2MovIR d a) s).M.size = s.M.size ∧
    ∀ r, r ≠ d → r ≠ d + 1 → rd (semXIR I (e2MovIR d a) s).M r = rd s.M r := by
  have hs := hM.1
  have hw : WF (e2MovIR d a) := by simp [e2MovIR, WF, Prim.dst]; omega
  refine ⟨?_, inv_sem I hw hM, rfl, size_sem .., fun r hr1 hr2 => ?_⟩
  · unfold e2MovIR rdE2 rdK
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, BitVec.or_self]
    apply QuadraticAlgebra.ext <;> dsimp only
    · rw [rd_set_ne (by omega), rd_set_self (by omega)]
    · rw [rd_set_self (by simp only [size_set]; omega), rd_set_ne hda]
  · unfold e2MovIR
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne hr2.symm, rd_set_ne hr1.symm]

theorem e2SqIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (ha : 16 ≤ a) :
    rdE2 (semXIR I (e2SqIR d a) s).M d = (rdE2 s.M a) ^ 2 ∧
    Inv (semXIR I (e2SqIR d a) s).M ∧ (semXIR I (e2SqIR d a) s).o = s.o ∧
    (semXIR I (e2SqIR d a) s).M.size = s.M.size ∧
    ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2SqIR d a) s).M r = rd s.M r := by
  have hw : WF (e2SqIR d a) := by
    refine ⟨wf_mulK _ _ _ (by omega), wf_mulK _ _ _ (by omega), by simp [WF, Prim.dst]; omega, wf_mulK _ _ _ (by omega)⟩
  have hM1 := inv_sem I hw.1 hM
  have hM2 := inv_sem I hw.2.1 hM1
  have hM3 := inv_sem I hw.2.2.1 hM2
  have hM4 := inv_sem I hw.2.2.2 hM3
  have hs := hM.1
  have hz1 : (semXIR I (mulK 12 a a) s).M.size = s.M.size := size_sem ..
  have hz2 : (semXIR I (mulK 13 (a + 1) (a + 1)) (semXIR I (mulK 12 a a) s)).M.size = s.M.size := (size_sem ..).trans hz1
  have hf : ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2SqIR d a) s).M r = rd s.M r := by
    intro r hr hr1 hr2
    rw [e2SqIR, semXIR_seq, semXIR_seq, semXIR_seq,
      mulK_frame I _ (d + 1) 14 13 (Or.inr (by omega)) hr2]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne hr1.symm, rd_set_ne (by omega : 14 ≠ r),
      mulK_frame I _ 13 (a + 1) (a + 1) (Or.inr (by omega)) (by omega),
      mulK_frame I _ 12 a a (Or.inr (by omega)) (by omega)]
  refine ⟨?_, hM4, by simp [e2SqIR, mulK, semXIR], size_sem .., hf⟩
  rw [e2_sq_eq]
  have m1 := mulK_sem (I := I) hM (d := 12) (a := a) (b := a) (by omega) (by decide) (by omega) (by omega)
  have m2 := mulK_sem (I := I) hM1 (d := 13) (a := a + 1) (b := a + 1) (by omega) (by decide) (by omega) (by omega)
  have ha1 : rdK (semXIR I (mulK 12 a a) s).M (a + 1) = rdK s.M (a + 1) :=
    rdK_eq (mulK_frame I s 12 a a (Or.inr (by omega)) (by omega))
  rw [ha1] at m2
  have h12_2 : rdK (semXIR I (mulK 13 (a + 1) (a + 1)) (semXIR I (mulK 12 a a) s)).M 12 = rdK s.M a * rdK s.M a := by
    rw [← m1]; exact rdK_eq (mulK_frame I _ 13 (a + 1) (a + 1) (Or.inr (by omega)) (by omega))
  simp only [e2SqIR, semXIR_seq]
  set s2 := semXIR I (mulK 13 (a + 1) (a + 1)) (semXIR I (mulK 12 a a) s)
  have h3d : rdK (semXIR I (.blk [.const 14 2, .op .xor d 12 13]) s2).M d = rdK s.M a * rdK s.M a + rdK s.M (a + 1) * rdK s.M (a + 1) := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, rdK]
    rw [rd_set_self (by rw [size_set, hz2]; omega), rd_set_ne (by omega : 14 ≠ 12), rd_set_ne (by omega : 14 ≠ 13)]
    exact (wK_xor _ _).trans (by rw [← rdK, ← rdK, h12_2, m2]; rfl)
  have h3_14 : rdK (semXIR I (.blk [.const 14 2, .op .xor d 12 13]) s2).M 14 = wK 2 := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, rdK]
    rw [rd_set_ne (by omega : d ≠ 14), rd_set_self (by rw [hz2]; omega)]
  have h3_13 : rdK (semXIR I (.blk [.const 14 2, .op .xor d 12 13]) s2).M 13 = rdK s.M (a + 1) * rdK s.M (a + 1) := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, rdK]
    rw [rd_set_ne (by omega : d ≠ 13), rd_set_ne (by omega : 14 ≠ 13)]; exact m2
  apply QuadraticAlgebra.ext
  · change rdK _ d = _
    rw [rdK_eq (mulK_frame I _ (d + 1) 14 13 (Or.inr (by omega)) (by omega)), h3d]; rfl
  · change rdK _ (d + 1) = _
    rw [mulK_sem (I := I) hM3 (d := d + 1) (a := 14) (b := 13) (by omega) hd' (by omega) (by omega), h3_14, h3_13]; rfl

theorem e2FrobIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a : ℕ}
    (hd : 220 ≤ d) (hd' : d + 1 < regs) (ha : 16 ≤ a) (hda : d ≠ a + 1) :
    rdE2 (semXIR I (e2FrobIR d a) s).M d = frobE2 (rdE2 s.M a) ∧
    Inv (semXIR I (e2FrobIR d a) s).M ∧ (semXIR I (e2FrobIR d a) s).o = s.o ∧
    (semXIR I (e2FrobIR d a) s).M.size = s.M.size ∧
    ∀ r, 16 ≤ r → r ≠ shC1 → r ≠ shN1 → r ≠ d → r ≠ d + 1 →
      rd (semXIR I (e2FrobIR d a) s).M r = rd s.M r := by
  obtain ⟨mv1, mv2, mv3, mv4, mv5⟩ := e2MovIR_sem I s hM (by omega) hd' hda
  rw [e2FrobIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (e2MovIR d a) s = s1 at mv1 mv2 mv3 mv4 mv5
  have hw2 : WF (.blk [.const shN1 32]) := by simp [WF, Prim.dst, shN1]
  have hM2 : Inv (semXIR I (.blk [.const shN1 32]) s1).M := inv_sem I hw2 mv2
  have ho2 : (semXIR I (.blk [.const shN1 32]) s1).o = s.o := mv3
  have hz2 : (semXIR I (.blk [.const shN1 32]) s1).M.size = s.M.size := (size_sem ..).trans mv4
  have hN1 : rd (semXIR I (.blk [.const shN1 32]) s1).M shN1 = toWord 32 := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by rw [mv4]; have := hM.1; unfold shN1 regs at *; omega)
  have hd2 : rdE2 (semXIR I (.blk [.const shN1 32]) s1).M d = rdE2 s.M a := by
    unfold rdE2 rdK
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by unfold shN1; omega), rd_set_ne (by unfold shN1; omega)]
    exact mv1
  have hr2 : ∀ r, 16 ≤ r → r ≠ shN1 → r ≠ d → r ≠ d + 1 →
      rd (semXIR I (.blk [.const shN1 32]) s1).M r = rd s.M r := fun r hr hn h1 h2 => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, rd_set_ne hn.symm]
    exact mv5 r h1 h2
  generalize semXIR I (.blk [.const shN1 32]) s1 = s2 at hM2 ho2 hz2 hN1 hd2 hr2
  have hME : Inv (entryK shC1 shN1 (toWord 32) s2.M) := inv_entryK hM2 (by decide)
  let P : ℕ → St → Prop := fun j st =>
    rdE2 st.M d = (fun x : E2 => x ^ 2)^[j] (rdE2 s.M a) ∧ Inv st.M ∧ st.o = s.o ∧ st.M.size = s.M.size ∧
    ∀ r, 16 ≤ r → r ≠ shC1 → r ≠ shN1 → r ≠ d → r ≠ d + 1 → rd st.M r = rd s.M r
  have hP0 : P 0 ⟨entryK shC1 shN1 (toWord 32) s2.M, s2.o⟩ := by
    refine ⟨?_, hME, ho2, (size_entryK ..).trans hz2, fun r hr hc hn h1 h2 => ?_⟩
    · simp only [Function.iterate_zero, id_eq, ← hd2]
      apply QuadraticAlgebra.ext <;> exact rdK_eq (entryK_frame _ (by unfold shC1; omega) (by unfold cTmp; omega))
    · exact (entryK_frame _ hc.symm (by unfold cTmp; omega)).trans (hr2 r hr hn h1 h2)
  have hStep : ∀ j st, j < 32 → P j st → P (j + 1) (decS shC1 (semXIR I (e2SqIR d d) st)) := by
    intro j st _ ⟨ha', hMi, hoi, hzi, hfi⟩
    have advance (v : St)
        (hsq : rdE2 v.M d = (rdE2 st.M d) ^ 2 ∧ Inv v.M ∧ v.o = st.o ∧
          v.M.size = st.M.size ∧
          ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd v.M r = rd st.M r) :
        P (j + 1) (decS shC1 v) := by
      obtain ⟨sq1, sq2, sq3, sq4, sq5⟩ := hsq
      refine ⟨?_, inv_decS (c := shC1) (s := v) sq2 (by decide), sq3.trans hoi, (size_decS ..).trans (sq4.trans hzi),
        fun r hr hc hn h1 h2 => ?_⟩
      · have e : rdE2 (decS shC1 v).M d = rdE2 v.M d := by
          apply QuadraticAlgebra.ext <;> exact rdK_eq (rd_decS (by unfold shC1; omega) _)
        rw [e, sq1, ha', Function.iterate_succ_apply']
      · exact (rd_decS hc.symm _).trans ((sq5 r hr h1 h2).trans (hfi r hr hc hn h1 h2))
    exact advance (semXIR I (e2SqIR d d) st)
      (e2SqIR_sem (a := d) I st hMi (by omega) hd' (by omega))
  have hL32 : (32 : Word) = toWord 32 := rfl
  rw [hL32]
  unfold frobE2
  exact loopK_run (K := 32) I (e2SqIR d d) P s2 hM2 (by decide) (by decide) (by decide) hN1 (by norm_num) hP0 hStep

theorem e2MulIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a b : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (ha : 16 ≤ a) (hb : 16 ≤ b) :
    rdE2 (semXIR I (e2MulIR d a b) s).M d = rdE2 s.M a * rdE2 s.M b ∧
    Inv (semXIR I (e2MulIR d a b) s).M ∧ (semXIR I (e2MulIR d a b) s).o = s.o ∧
    (semXIR I (e2MulIR d a b) s).M.size = s.M.size ∧
    ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2MulIR d a b) s).M r = rd s.M r := by
  have hw : WF (e2MulIR d a b) := by
    refine ⟨wf_mulK _ _ _ (by omega), wf_mulK _ _ _ (by omega), by simp [WF, Prim.dst],
      wf_mulK _ _ _ (by omega), by simp [WF, Prim.dst], wf_mulK _ _ _ (by omega),
      by simp [WF, Prim.dst]; omega⟩
  have hM1 := inv_sem I hw.1 hM
  have hM2 := inv_sem I hw.2.1 hM1
  have hM3 := inv_sem I hw.2.2.1 hM2
  have hM4 := inv_sem I hw.2.2.2.1 hM3
  have hM5 := inv_sem I hw.2.2.2.2.1 hM4
  have hM6 := inv_sem I hw.2.2.2.2.2.1 hM5
  have hM7 := inv_sem I hw.2.2.2.2.2.2 hM6
  have hs := hM.1
  have hz1 : (semXIR I (mulK 12 a b) s).M.size = s.M.size := size_sem ..
  have hz2 : (semXIR I (mulK 13 (a + 1) (b + 1)) _).M.size = s.M.size := (size_sem ..).trans hz1
  have hz3 : (semXIR I (.blk [.op .xor 14 a (a + 1), .op .xor 15 b (b + 1)]) _).M.size = s.M.size := (size_sem ..).trans hz2
  have hz4 : (semXIR I (mulK 14 14 15) _).M.size = s.M.size := (size_sem ..).trans hz3
  have hz5 : (semXIR I (.blk [.const 15 2]) _).M.size = s.M.size := (size_sem ..).trans hz4
  have hz6 : (semXIR I (mulK 15 15 13) _).M.size = s.M.size := (size_sem ..).trans hz5
  have hf : ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2MulIR d a b) s).M r = rd s.M r := by
    intro r hr hr1 hr2
    rw [e2MulIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne hr2.symm, rd_set_ne (by omega : 14 ≠ r), rd_set_ne (by omega : 14 ≠ r),
      rd_set_ne hr1.symm,
      mulK_frame I _ 15 15 13 (Or.inr (by omega)) (by omega)]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega : 15 ≠ r),
      mulK_frame I _ 14 14 15 (Or.inr (by omega)) (by omega)]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega : 15 ≠ r), rd_set_ne (by omega : 14 ≠ r),
      mulK_frame I _ 13 (a + 1) (b + 1) (Or.inr (by omega)) (by omega),
      mulK_frame I _ 12 a b (Or.inr (by omega)) (by omega)]
  refine ⟨?_, hM7, by simp [e2MulIR, mulK, semXIR], size_sem .., hf⟩
  rw [e2_mul_eq]
  simp only [e2MulIR, semXIR_seq]
  set s1 := semXIR I (mulK 12 a b) s
  have m1 : rdK s1.M 12 = rdK s.M a * rdK s.M b :=
    mulK_sem hM (by omega) (by decide) (by omega) (by omega)
  have fr1 : ∀ r, 16 ≤ r → rd s1.M r = rd s.M r := fun r hr => by
    rw [show s1 = semXIR I (mulK 12 a b) s from rfl, mulK, sem_blk]
    exact mulKC_frame 12 a b (Or.inr (by omega)) (by omega) s.M
  set s2 := semXIR I (mulK 13 (a + 1) (b + 1)) s1
  have m2 : rdK s2.M 13 = rdK s.M (a + 1) * rdK s.M (b + 1) := by
    have := mulK_sem (I := I) hM1 (d := 13) (a := a + 1) (b := b + 1) (by omega) (by decide) (by omega) (by omega)
    rwa [rdK_eq (fr1 (a + 1) (by omega)), rdK_eq (fr1 (b + 1) (by omega))] at this
  have h12_2 : rdK s2.M 12 = rdK s.M a * rdK s.M b := by
    rw [← m1]; exact rdK_eq (by rw [show s2 = semXIR I (mulK 13 (a + 1) (b + 1)) s1 from rfl, mulK, sem_blk]; exact mulKC_frame 13 _ _ (Or.inr (by omega)) (by omega) _)
  have fr2 : ∀ r, 16 ≤ r → rd s2.M r = rd s.M r := fun r hr => by
    rw [← fr1 r hr, show s2 = semXIR I (mulK 13 (a + 1) (b + 1)) s1 from rfl, mulK, sem_blk]
    exact mulKC_frame 13 _ _ (Or.inr (by omega)) (by omega) _
  set s3 := semXIR I (.blk [.op .xor 14 a (a + 1), .op .xor 15 b (b + 1)]) s2
  have h14_3 : rdK s3.M 14 = rdK s.M a + rdK s.M (a + 1) := by
    simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, rdK]
    rw [rd_set_ne (by omega), rd_set_self (by rw [hz2]; omega)]
    exact (wK_xor _ _).trans (by rw [← rdK, ← rdK, rdK_eq (fr2 a ha), rdK_eq (fr2 (a + 1) (by omega))]; rfl)
  have h15_3 : rdK s3.M 15 = rdK s.M b + rdK s.M (b + 1) := by
    simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, rdK]
    rw [rd_set_self (by rw [size_set, hz2]; omega), rd_set_ne (by omega), rd_set_ne (by omega)]
    exact (wK_xor _ _).trans (by rw [← rdK, ← rdK, rdK_eq (fr2 b hb), rdK_eq (fr2 (b + 1) (by omega))]; rfl)
  have h12_3 : rdK s3.M 12 = rdK s.M a * rdK s.M b := by
    rw [← h12_2]; simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_ne (by omega), rd_set_ne (by omega)]
  have h13_3 : rdK s3.M 13 = rdK s.M (a + 1) * rdK s.M (b + 1) := by
    rw [← m2]; simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_ne (by omega), rd_set_ne (by omega)]
  set s4 := semXIR I (mulK 14 14 15) s3
  have m4 : rdK s4.M 14 = (rdK s.M a + rdK s.M (a + 1)) * (rdK s.M b + rdK s.M (b + 1)) := by
    rw [← h14_3, ← h15_3]; exact mulK_sem hM3 (by omega) (by decide) (by omega) (by omega)
  have h12_4 : rdK s4.M 12 = rdK s.M a * rdK s.M b := by
    rw [← h12_3]; exact rdK_eq (by rw [show s4 = semXIR I (mulK 14 14 15) s3 from rfl, mulK, sem_blk]; exact mulKC_frame 14 _ _ (Or.inr (by omega)) (by omega) _)
  have h13_4 : rdK s4.M 13 = rdK s.M (a + 1) * rdK s.M (b + 1) := by
    rw [← h13_3]; exact rdK_eq (by rw [show s4 = semXIR I (mulK 14 14 15) s3 from rfl, mulK, sem_blk]; exact mulKC_frame 14 _ _ (Or.inr (by omega)) (by omega) _)
  set s5 := semXIR I (.blk [.const 15 2]) s4
  have h15_5 : rdK s5.M 15 = wK 2 := by
    simp only [s5, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_self (by rw [hz4]; omega)]
  have h12_5 : rdK s5.M 12 = rdK s.M a * rdK s.M b := by
    rw [← h12_4]; simp only [s5, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_ne (by omega)]
  have h13_5 : rdK s5.M 13 = rdK s.M (a + 1) * rdK s.M (b + 1) := by
    rw [← h13_4]; simp only [s5, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_ne (by omega)]
  have h14_5 : rdK s5.M 14 = (rdK s.M a + rdK s.M (a + 1)) * (rdK s.M b + rdK s.M (b + 1)) := by
    rw [← m4]; simp only [s5, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_ne (by omega)]
  set s6 := semXIR I (mulK 15 15 13) s5
  have m6 : rdK s6.M 15 = wK 2 * (rdK s.M (a + 1) * rdK s.M (b + 1)) := by
    rw [← h15_5, ← h13_5]; exact mulK_sem hM5 (by omega) (by decide) (by omega) (by omega)
  have h12_6 : rdK s6.M 12 = rdK s.M a * rdK s.M b := by
    rw [← h12_5]; exact rdK_eq (by rw [show s6 = semXIR I (mulK 15 15 13) s5 from rfl, mulK, sem_blk]; exact mulKC_frame 15 _ _ (Or.inr (by omega)) (by omega) _)
  have h13_6 : rdK s6.M 13 = rdK s.M (a + 1) * rdK s.M (b + 1) := by
    rw [← h13_5]; exact rdK_eq (by rw [show s6 = semXIR I (mulK 15 15 13) s5 from rfl, mulK, sem_blk]; exact mulKC_frame 15 _ _ (Or.inr (by omega)) (by omega) _)
  have h14_6 : rdK s6.M 14 = (rdK s.M a + rdK s.M (a + 1)) * (rdK s.M b + rdK s.M (b + 1)) := by
    rw [← h14_5]; exact rdK_eq (by rw [show s6 = semXIR I (mulK 15 15 13) s5 from rfl, mulK, sem_blk]; exact mulKC_frame 15 _ _ (Or.inr (by omega)) (by omega) _)
  apply QuadraticAlgebra.ext <;> dsimp only [rdE2, rdK]
  · simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_ne (by omega), rd_set_ne (by omega), rd_set_ne (by omega), rd_set_self (by rw [hz6]; omega)]
    exact (wK_xor _ _).trans (by rw [← rdK, ← rdK, h12_6, h13_6]; rfl)
  · simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [size_set]; rw [hz6]; omega),
      rd_set_self (by simp only [size_set]; rw [hz6]; omega),
      rd_set_self (by simp only [size_set]; rw [hz6]; omega),
      rd_set_ne (by omega), rd_set_ne (by omega), rd_set_ne (by omega), rd_set_ne (by omega),
      rd_set_ne (by omega), rd_set_ne (by omega), rd_set_ne (by omega)]
    rw [wK_xor, wK_xor, wK_xor]
    show (rdK s6.M 14 + rdK s6.M 12) + rdK s6.M 13 + rdK s6.M 15 = _
    rw [h14_6, h12_6, h13_6, m6]; rfl

theorem e2InvIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (ha : 16 ≤ a) :
    rdE2 (semXIR I (e2InvIR d a) s).M d = (rdE2 s.M a)⁻¹ ∧
    Inv (semXIR I (e2InvIR d a) s).M ∧ (semXIR I (e2InvIR d a) s).o = s.o ∧
    (semXIR I (e2InvIR d a) s).M.size = s.M.size ∧
    ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2InvIR d a) s).M r = rd s.M r := by
  have hw : WF (e2InvIR d a) := by
    refine ⟨by simp [WF, Prim.dst], wf_mulK _ _ _ (by omega), by simp [WF, Prim.dst],
      wf_mulK _ _ _ (by omega), wf_mulK _ _ _ (by omega), by simp [WF, Prim.dst],
      wf_invK _ _ (by omega), wf_mulK _ _ _ (by omega), wf_mulK _ _ _ (by omega)⟩
  have hM1 := inv_sem I hw.1 hM
  have hM2 := inv_sem I hw.2.1 hM1
  have hM3 := inv_sem I hw.2.2.1 hM2
  have hM4 := inv_sem I hw.2.2.2.1 hM3
  have hM5 := inv_sem I hw.2.2.2.2.1 hM4
  have hM6 := inv_sem I hw.2.2.2.2.2.1 hM5
  have hM7 := inv_sem I hw.2.2.2.2.2.2.1 hM6
  have hM8 := inv_sem I hw.2.2.2.2.2.2.2.1 hM7
  have hM9 := inv_sem I hw.2.2.2.2.2.2.2.2 hM8
  have hs := hM.1
  have hz1 : (semXIR I (.blk [.const 12 2]) s).M.size = s.M.size := size_sem ..
  have hz2 : (semXIR I (mulK 13 12 (a + 1)) _).M.size = s.M.size := (size_sem ..).trans hz1
  have hz3 : (semXIR I (.blk [.op .xor 13 13 a]) _).M.size = s.M.size := (size_sem ..).trans hz2
  have hz4 : (semXIR I (mulK 14 a 13) _).M.size = s.M.size := (size_sem ..).trans hz3
  have hz5 : (semXIR I (mulK 15 (a + 1) (a + 1)) _).M.size = s.M.size := (size_sem ..).trans hz4
  have hz6 : (semXIR I (.blk [.op .xor 14 14 15]) _).M.size = s.M.size := (size_sem ..).trans hz5
  have hf : ∀ r, 16 ≤ r → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2InvIR d a) s).M r = rd s.M r := by
    intro r hr hr1 hr2
    rw [e2InvIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
      mulK_frame I _ d 13 15 (Or.inr (by omega)) hr1,
      mulK_frame I _ (d + 1) (a + 1) 15 (Or.inr (by omega)) hr2,
      invK_frame I _ 15 14 (Or.inr (by omega)) (by omega)]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega : 14 ≠ r),
      mulK_frame I _ 15 (a + 1) (a + 1) (Or.inr (by omega)) (by omega),
      mulK_frame I _ 14 a 13 (Or.inr (by omega)) (by omega)]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega : 13 ≠ r),
      mulK_frame I _ 13 12 (a + 1) (Or.inr (by omega)) (by omega)]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega : 12 ≠ r)]
  refine ⟨?_, hM9, by simp [e2InvIR, mulK, invK, semXIR], size_sem .., hf⟩
  rw [e2_inv_eq]
  simp only [e2InvIR, semXIR_seq]
  set s1 := semXIR I (.blk [.const 12 2]) s
  have h12_1 : rdK s1.M 12 = wK 2 := by
    simp only [s1, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_self (by omega)]
  have fr1 : ∀ r, 16 ≤ r → rd s1.M r = rd s.M r := fun r hr => by
    simp only [s1, sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne (by omega)
  set s2 := semXIR I (mulK 13 12 (a + 1)) s1
  have h13_2 : rdK s2.M 13 = wK 2 * rdK s.M (a + 1) := by
    have := mulK_sem (I := I) hM1 (d := 13) (a := 12) (b := a + 1) (by omega) (by decide) (by omega) (by omega)
    rwa [h12_1, rdK_eq (fr1 (a + 1) (by omega))] at this
  have fr2 : ∀ r, 16 ≤ r → rd s2.M r = rd s.M r := fun r hr => by
    rw [← fr1 r hr, show s2 = semXIR I (mulK 13 12 (a + 1)) s1 from rfl, mulK, sem_blk]
    exact mulKC_frame 13 _ _ (Or.inr (by omega)) (by omega) _
  set s3 := semXIR I (.blk [.op .xor 13 13 a]) s2
  have h13_3 : rdK s3.M 13 = wK 2 * rdK s.M (a + 1) + rdK s.M a := by
    simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, rdK]
    rw [rd_set_self (by rw [hz2]; omega)]
    exact (wK_xor _ _).trans (by rw [← rdK, ← rdK, h13_2, rdK_eq (fr2 a ha)]; rfl)
  have fr3 : ∀ r, 16 ≤ r → rd s3.M r = rd s.M r := fun r hr => by
    rw [← fr2 r hr]; simp only [s3, sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne (by omega)
  set s4 := semXIR I (mulK 14 a 13) s3
  have h14_4 : rdK s4.M 14 = rdK s.M a * (wK 2 * rdK s.M (a + 1) + rdK s.M a) := by
    have := mulK_sem (I := I) hM3 (d := 14) (a := a) (b := 13) (by omega) (by decide) (by omega) (by omega)
    rwa [rdK_eq (fr3 a ha), h13_3] at this
  have h13_4 : rdK s4.M 13 = wK 2 * rdK s.M (a + 1) + rdK s.M a := by
    rw [← h13_3]; exact rdK_eq (by rw [show s4 = semXIR I (mulK 14 a 13) s3 from rfl, mulK, sem_blk]; exact mulKC_frame 14 _ _ (Or.inr (by omega)) (by omega) _)
  have fr4 : ∀ r, 16 ≤ r → rd s4.M r = rd s.M r := fun r hr => by
    rw [← fr3 r hr, show s4 = semXIR I (mulK 14 a 13) s3 from rfl, mulK, sem_blk]
    exact mulKC_frame 14 _ _ (Or.inr (by omega)) (by omega) _
  set s5 := semXIR I (mulK 15 (a + 1) (a + 1)) s4
  have h15_5 : rdK s5.M 15 = rdK s.M (a + 1) * rdK s.M (a + 1) := by
    have := mulK_sem (I := I) hM4 (d := 15) (a := a + 1) (b := a + 1) (by omega) (by decide) (by omega) (by omega)
    rwa [rdK_eq (fr4 (a + 1) (by omega))] at this
  have h14_5 : rdK s5.M 14 = rdK s.M a * (wK 2 * rdK s.M (a + 1) + rdK s.M a) := by
    rw [← h14_4]; exact rdK_eq (by rw [show s5 = semXIR I (mulK 15 (a + 1) (a + 1)) s4 from rfl, mulK, sem_blk]; exact mulKC_frame 15 _ _ (Or.inr (by omega)) (by omega) _)
  have h13_5 : rdK s5.M 13 = wK 2 * rdK s.M (a + 1) + rdK s.M a := by
    rw [← h13_4]; exact rdK_eq (by rw [show s5 = semXIR I (mulK 15 (a + 1) (a + 1)) s4 from rfl, mulK, sem_blk]; exact mulKC_frame 15 _ _ (Or.inr (by omega)) (by omega) _)
  have fr5 : ∀ r, 16 ≤ r → rd s5.M r = rd s.M r := fun r hr => by
    rw [← fr4 r hr, show s5 = semXIR I (mulK 15 (a + 1) (a + 1)) s4 from rfl, mulK, sem_blk]
    exact mulKC_frame 15 _ _ (Or.inr (by omega)) (by omega) _
  set s6 := semXIR I (.blk [.op .xor 14 14 15]) s5
  have h14_6 : rdK s6.M 14 = rdK s.M a * (wK 2 * rdK s.M (a + 1) + rdK s.M a) + rdK s.M (a + 1) * rdK s.M (a + 1) := by
    simp only [s6, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, rdK]
    rw [rd_set_self (by rw [hz5]; omega)]
    exact (wK_xor _ _).trans (by rw [← rdK, ← rdK, h14_5, h15_5]; rfl)
  have h13_6 : rdK s6.M 13 = wK 2 * rdK s.M (a + 1) + rdK s.M a := by
    rw [← h13_5]; simp only [s6, sem_blk, runPrims, List.foldl, Prim.run, rdK]; rw [rd_set_ne (by omega)]
  have fr6 : ∀ r, 16 ≤ r → rd s6.M r = rd s.M r := fun r hr => by
    rw [← fr5 r hr]; simp only [s6, sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne (by omega)
  set s7 := semXIR I (invK 15 14) s6
  have h15_7 : rdK s7.M 15 = (rdK s.M a * (wK 2 * rdK s.M (a + 1) + rdK s.M a) + rdK s.M (a + 1) * rdK s.M (a + 1))⁻¹ := by
    rw [← h14_6]; exact invK_sem hM6 (by omega) (by decide)
  have h13_7 : rdK s7.M 13 = wK 2 * rdK s.M (a + 1) + rdK s.M a := by
    rw [← h13_6]; exact rdK_eq (by rw [show s7 = semXIR I (invK 15 14) s6 from rfl, invK, sem_blk]; exact invKC_frame 15 _ (Or.inr (by omega)) (by omega) _)
  have fr7 : ∀ r, 16 ≤ r → rd s7.M r = rd s.M r := fun r hr => by
    rw [← fr6 r hr, show s7 = semXIR I (invK 15 14) s6 from rfl, invK, sem_blk]
    exact invKC_frame 15 _ (Or.inr (by omega)) (by omega) _
  set s8 := semXIR I (mulK (d + 1) (a + 1) 15) s7
  have hd1_8 : rdK s8.M (d + 1) = rdK s.M (a + 1) * (rdK s.M a * (wK 2 * rdK s.M (a + 1) + rdK s.M a) + rdK s.M (a + 1) * rdK s.M (a + 1))⁻¹ := by
    have := mulK_sem (I := I) hM7 (d := d + 1) (a := a + 1) (b := 15) (by omega) hd' (by omega) (by omega)
    rwa [rdK_eq (fr7 (a + 1) (by omega)), h15_7] at this
  have h13_8 : rdK s8.M 13 = wK 2 * rdK s.M (a + 1) + rdK s.M a := by
    rw [← h13_7]; exact rdK_eq (by rw [show s8 = semXIR I (mulK (d + 1) (a + 1) 15) s7 from rfl, mulK, sem_blk]; exact mulKC_frame (d + 1) _ _ (Or.inr (by omega)) (by omega) _)
  have h15_8 : rdK s8.M 15 = (rdK s.M a * (wK 2 * rdK s.M (a + 1) + rdK s.M a) + rdK s.M (a + 1) * rdK s.M (a + 1))⁻¹ := by
    rw [← h15_7]; exact rdK_eq (by rw [show s8 = semXIR I (mulK (d + 1) (a + 1) 15) s7 from rfl, mulK, sem_blk]; exact mulKC_frame (d + 1) _ _ (Or.inr (by omega)) (by omega) _)
  apply QuadraticAlgebra.ext
  · change rdK _ d = _
    have := mulK_sem (I := I) hM8 (d := d) (a := 13) (b := 15) (by omega) (by omega) (by omega) (by omega)
    rwa [h13_8, h15_8] at this
  · change rdK _ (d + 1) = _
    rw [mulK, sem_blk, rdK_eq (mulKC_frame d 13 15 (Or.inr (by omega)) (by omega) _), hd1_8]; rfl

theorem splitBF64IR_sem (I : Array Word) (s : St) (hM : Inv s.M) {dLo dHi src : ℕ}
    (hLo : 9 ≤ dLo) (hLo' : dLo < regs) (hHi : 9 ≤ dHi) (hHi' : dHi < regs)
    (hneq : dLo ≠ dHi) (hLoW : dLo ≠ shW) (hHiW : dHi ≠ shW)
    (hLoM : dLo ≠ shMask) (hLo32 : dLo ≠ sh32) (hHiM : dHi ≠ shMask) (hHi32 : dHi ≠ sh32)
    (hMask : rd s.M shMask = toWord (2 ^ 32 - 1)) (h32 : rd s.M sh32 = toWord 32) :
    let w := decode (rdK s.M src).toBitVec.toNat
    rdK (semXIR I (splitBF64IR dLo dHi src) s).M dLo = point (w % 2 ^ 32) ∧
    rdK (semXIR I (splitBF64IR dLo dHi src) s).M dHi = point (w / 2 ^ 32) ∧
    Inv (semXIR I (splitBF64IR dLo dHi src) s).M ∧
    (semXIR I (splitBF64IR dLo dHi src) s).o = s.o ∧
    (semXIR I (splitBF64IR dLo dHi src) s).M.size = s.M.size ∧
    ∀ r, 9 ≤ r → r ≠ shW → r ≠ dLo → r ≠ dHi → rd (semXIR I (splitBF64IR dLo dHi src) s).M r = rd s.M r := by
  intro w
  have hs := hM.1
  have hw : WF (splitBF64IR dLo dHi src) :=
    ⟨by simp [WF, Prim.dst, shW], basis_wf shW (by decide) _, by simp [WF, Prim.dst]; omega,
      copyPoint_wf dLo dLo (by omega), copyPoint_wf dHi dHi (by omega)⟩
  have hM1 := inv_sem I hw.1 hM
  have hM2 := inv_sem I hw.2.1 hM1
  have hM3 := inv_sem I hw.2.2.1 hM2
  have hM4 := inv_sem I hw.2.2.2.1 hM3
  have hM5 := inv_sem I hw.2.2.2.2 hM4
  have hOut : (semXIR I (splitBF64IR dLo dHi src) s).o = s.o := by
    refine sem_oF I _ s ?_
    simp [splitBF64IR, copyPoint, hasOutF, basis_hasOutF]
  have hf : ∀ r, 9 ≤ r → r ≠ shW → r ≠ dLo → r ≠ dHi → rd (semXIR I (splitBF64IR dLo dHi src) s).M r = rd s.M r := by
    intro r hr hrW hrLo hrHi
    simp only [splitBF64IR, semXIR_seq]
    rw [copyPoint_frame dHi dHi r (by omega) hHi' (Or.inr hr) hrHi _ _ hM4,
      copyPoint_frame dLo dLo r (by omega) hLo' (Or.inr hr) hrLo _ _ hM3]
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne hrHi.symm, rd_set_ne hrLo.symm,
      basis_frame shW r (by decide) (by decide) (Or.inr hr) hrW _ _ _ hM1]
    simp only [sem_blk, runPrims, List.foldl, Prim.run, rd_set_ne hrW.symm]
  simp only [splitBF64IR, semXIR_seq]
  set s1 := semXIR I (.blk [.op .or shW src src]) s
  have hw1 : rd s1.M shW = rd s.M src := by
    simp only [s1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval, BitVec.or_self]
    exact rd_set_self (by unfold shW regs at *; omega)
  set s2 := semXIR I (basisCode shW gates.reverse) s1
  have hw2 : rd s2.M shW = toWord w := by
    rw [show s2 = semXIR I (basisCode shW gates.reverse) s1 from rfl,
      basis_sem shW (by decide) (by decide) gates.reverse
        (fun g hg => gates_bounded g (List.mem_reverse.1 hg)) I s1 hM1, hw1]
    rfl
  have hMsk2 : rd s2.M shMask = toWord (2 ^ 32 - 1) := by
    rw [show s2 = semXIR I (basisCode shW gates.reverse) s1 from rfl,
      basis_frame shW shMask (by decide) (by decide) (by decide) (by decide) _ _ s1 hM1]
    simp only [s1, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide : shW ≠ shMask), hMask]
  have h32_2 : rd s2.M sh32 = toWord 32 := by
    rw [show s2 = semXIR I (basisCode shW gates.reverse) s1 from rfl,
      basis_frame shW sh32 (by decide) (by decide) (by decide) (by decide) _ _ s1 hM1]
    simp only [s1, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide : shW ≠ sh32), h32]
  have hw_lt : w < 2 ^ 64 := change_bounded (fun g hg => (gates_bounded g (List.mem_reverse.1 hg)).1) (rd s.M src).isLt
  have hz2 : s2.M.size = s.M.size := (size_sem ..).trans (size_sem ..)
  set s3 := semXIR I (.blk [.op .and dLo shW shMask, .op .shr dHi shW sh32]) s2
  have hlo3 : rd s3.M dLo = toWord (w % 2 ^ 32) := by
    simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_ne hneq.symm, rd_set_self (by rw [hz2]; omega), hw2, hMsk2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, toNat_toWord hw_lt, toNat_toWord (by norm_num),
      Nat.and_two_pow_sub_one_eq_mod, toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
  have hhi3 : rd s3.M dHi = toWord (w / 2 ^ 32) := by
    simp only [s3, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by rw [size_set, hz2]; omega), rd_set_ne hLoW, rd_set_ne hLo32, hw2, h32_2]
    exact shr_toWord hw_lt (by norm_num)
  set s4 := semXIR I (copyPoint dLo dLo) s3
  have hlo4 : rd s4.M dLo = toWord (encode (w % 2 ^ 32)) := by
    rw [show s4 = semXIR I (copyPoint dLo dLo) s3 from rfl,
      copyPoint_eq dLo dLo (by omega) hLo' I s3 hM3, hlo3,
      toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
  have hhi4 : rd s4.M dHi = toWord (w / 2 ^ 32) := by
    rw [show s4 = semXIR I (copyPoint dLo dLo) s3 from rfl,
      copyPoint_frame dLo dLo dHi (by omega) hLo' (Or.inr hHi) hneq.symm I s3 hM3, hhi3]
  have hpt : ∀ u : ℕ, wK (toWord (encode u)) = point u := fun _ => rfl
  have hz5 : (semXIR I (splitBF64IR dLo dHi src) s).M.size = s.M.size := by
    rw [splitBF64IR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    exact (size_sem ..).trans ((size_sem ..).trans ((size_sem ..).trans hz2))
  refine ⟨?_, ?_, hM5, hOut, hz5, hf⟩
  · have hcf := copyPoint_frame dHi dHi dLo (by omega) hHi' (Or.inr hLo) hneq I s4 hM4
    change wK (rd _ dLo) = _
    rw [hcf, hlo4]; exact hpt _
  · have hce := copyPoint_eq dHi dHi (by omega) hHi' I s4 hM4
    have hdiv : w / 2 ^ 32 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
    rw [hhi4, toNat_toWord hdiv] at hce
    change wK (rd _ dHi) = _
    rw [hce]; exact hpt _

/-! ### Layer 0.5: Memory-transfer & basis helpers -/

theorem e2LoadConstIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d addr : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (hdP : d ≠ shP) (hd1P : d + 1 ≠ shP)
    (haddr : regs ≤ addr) (haddr64 : addr + 1 < 2 ^ 64) :
    rdE2 (semXIR I (e2LoadConstIR d addr) s).M d = rdE2 s.M addr ∧
    Inv (semXIR I (e2LoadConstIR d addr) s).M ∧
    (semXIR I (e2LoadConstIR d addr) s).o = s.o ∧
    (semXIR I (e2LoadConstIR d addr) s).M.size = s.M.size ∧
    ∀ r, r ≠ shP → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2LoadConstIR d addr) s).M r = rd s.M r := by
  have hs := hM.1
  rw [e2LoadConstIR, semXIR_seq, semXIR_seq, semXIR_seq]
  have hw0 : WF (.blk [.const shP (toWord addr)]) := by simp [WF, Prim.dst, shP]
  have hM0 := inv_sem I hw0 hM
  have hz0 : (semXIR I (.blk [.const shP (toWord addr)]) s).M.size = s.M.size := size_sem ..
  have hp0 : rd (semXIR I (.blk [.const shP (toWord addr)]) s).M shP = toWord addr := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by unfold shP regs at *; omega)
  have hf0 : ∀ r, r ≠ shP → rd (semXIR I (.blk [.const shP (toWord addr)]) s).M r = rd s.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have ho0 : (semXIR I (.blk [.const shP (toWord addr)]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const shP (toWord addr)]) s = s0 at hM0 hz0 hp0 hf0 ho0
  obtain ⟨l1, f1, hM1⟩ := load_sem (d := d) (p := shP) (x := addr) I s0 hM0 (by omega) (by omega) hp0 (by omega)
  have hz1 : (semXIR I (.load d shP) s0).M.size = s.M.size := (size_sem ..).trans hz0
  have ho1 : (semXIR I (.load d shP) s0).o = s.o := ho0
  generalize semXIR I (.load d shP) s0 = s1 at l1 f1 hM1 hz1 ho1
  have hw2 : WF (.blk [.op .add shP shP cOne]) := by simp [WF, Prim.dst, shP]
  have hM2 := inv_sem I hw2 hM1
  have hz2 : (semXIR I (.blk [.op .add shP shP cOne]) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hp2 : rd (semXIR I (.blk [.op .add shP shP cOne]) s1).M shP = toWord (addr + 1) := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by rw [hz1]; unfold shP regs at *; omega), f1 shP hdP.symm, hp0,
      f1 cOne (by unfold cOne; omega), hf0 cOne (by unfold cOne shP; omega),
      show rd s.M cOne = toWord 1 from hM.2 0 (by decide)]
    exact toWord_add addr 1
  have hf2 : ∀ r, r ≠ shP → rd (semXIR I (.blk [.op .add shP shP cOne]) s1).M r = rd s1.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have ho2 : (semXIR I (.blk [.op .add shP shP cOne]) s1).o = s.o := ho1
  generalize semXIR I (.blk [.op .add shP shP cOne]) s1 = s2 at hM2 hz2 hp2 hf2 ho2
  obtain ⟨l3, f3, hM3⟩ := load_sem I s2 hM2 (by omega) hd' hp2 haddr64
  refine ⟨?_, hM3, ho2, (size_sem ..).trans hz2, fun r hrP hrd hrd1 => ?_⟩
  · apply QuadraticAlgebra.ext
    · change wK (rd _ d) = wK (rd s.M addr)
      rw [f3 d (by omega), hf2 d hdP, l1, hf0 addr (by unfold shP regs at *; omega)]
    · change wK (rd _ (d + 1)) = wK (rd s.M (addr + 1))
      rw [l3, hf2 (addr + 1) (by unfold shP regs at *; omega),
        f1 (addr + 1) (by unfold regs at *; omega), hf0 (addr + 1) (by unfold shP regs at *; omega)]
  · rw [f3 r hrd1, hf2 r hrP, f1 r hrd, hf0 r hrP]

theorem e2StoreConstIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {addr a : ℕ}
    (haddr : regs ≤ addr) (haddr64 : addr + 1 < 2 ^ 64) (hsz : addr + 1 < s.M.size)
    (ha : 16 ≤ a) (ha' : a + 1 < regs) (haP : a ≠ shP) (ha1P : a + 1 ≠ shP) :
    rdE2 (semXIR I (e2StoreConstIR addr a) s).M addr = rdE2 s.M a ∧
    Inv (semXIR I (e2StoreConstIR addr a) s).M ∧
    (semXIR I (e2StoreConstIR addr a) s).o = s.o ∧
    (semXIR I (e2StoreConstIR addr a) s).M.size = s.M.size ∧
    ∀ r, r ≠ cTmp → r ≠ shP → r ≠ addr → r ≠ addr + 1 →
      rd (semXIR I (e2StoreConstIR addr a) s).M r = rd s.M r := by
  have hs := hM.1
  rw [e2StoreConstIR, semXIR_seq, semXIR_seq, semXIR_seq]
  have hw0 : WF (.blk [.const shP (toWord addr)]) := by simp [WF, Prim.dst, shP]
  have hM0 := inv_sem I hw0 hM
  have hz0 : (semXIR I (.blk [.const shP (toWord addr)]) s).M.size = s.M.size := size_sem ..
  have hp0 : rd (semXIR I (.blk [.const shP (toWord addr)]) s).M shP = toWord addr := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by unfold shP regs at *; omega)
  have hf0 : ∀ r, r ≠ shP → rd (semXIR I (.blk [.const shP (toWord addr)]) s).M r = rd s.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have ho0 : (semXIR I (.blk [.const shP (toWord addr)]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const shP (toWord addr)]) s = s0 at hM0 hz0 hp0 hf0 ho0
  obtain ⟨st1, f1, hM1⟩ := store_sem (p := shP) (v := a) (x := addr) I s0 hM0 (by decide) (by unfold cTmp; omega) hp0 haddr (by omega) (by omega)
  have hz1 : (semXIR I (.store shP a) s0).M.size = s.M.size := (size_sem ..).trans hz0
  have ho1 : (semXIR I (.store shP a) s0).o = s.o := ho0
  generalize semXIR I (.store shP a) s0 = s1 at st1 f1 hM1 hz1 ho1
  have hw2 : WF (.blk [.op .add shP shP cOne]) := by simp [WF, Prim.dst, shP]
  have hM2 := inv_sem I hw2 hM1
  have hz2 : (semXIR I (.blk [.op .add shP shP cOne]) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hp2 : rd (semXIR I (.blk [.op .add shP shP cOne]) s1).M shP = toWord (addr + 1) := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by rw [hz1]; unfold shP regs at *; omega),
      f1 shP (by unfold shP regs at *; omega) (by decide), hp0,
      f1 cOne (by unfold cOne regs at *; omega) (by decide),
      hf0 cOne (by unfold cOne shP; omega), show rd s.M cOne = toWord 1 from hM.2 0 (by decide)]
    exact toWord_add addr 1
  have hf2 : ∀ r, r ≠ shP → rd (semXIR I (.blk [.op .add shP shP cOne]) s1).M r = rd s1.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have ho2 : (semXIR I (.blk [.op .add shP shP cOne]) s1).o = s.o := ho1
  generalize semXIR I (.blk [.op .add shP shP cOne]) s1 = s2 at hM2 hz2 hp2 hf2 ho2
  obtain ⟨st3, f3, hM3⟩ := store_sem (p := shP) (v := a + 1) (x := addr + 1) I s2 hM2 (by decide) (by unfold cTmp; omega) hp2 (by omega) haddr64 (by omega)
  refine ⟨?_, hM3, ho2, (size_sem ..).trans hz2, fun r hrT hrP hr0 hr1 => ?_⟩
  · apply QuadraticAlgebra.ext
    · change wK (rd _ addr) = wK (rd s.M a)
      rw [f3 addr (by omega) (by unfold cTmp regs at *; omega),
        hf2 addr (by unfold shP regs at *; omega), st1, hf0 a haP]
    · change wK (rd _ (addr + 1)) = wK (rd s.M (a + 1))
      rw [st3, hf2 (a + 1) ha1P, f1 (a + 1) (by unfold regs at *; omega) (by unfold cTmp; omega), hf0 (a + 1) ha1P]
  · rw [f3 r hr1 hrT, hf2 r hrP, f1 r hr0 hrT, hf0 r hrP]

theorem e2LoadRegIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d pReg addr : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) (hdp : d ≠ pReg) (hdT : d ≠ shT3) (hd1T : d + 1 ≠ shT3)
    (hpT : pReg ≠ shT3) (haddr : regs ≤ addr) (haddr64 : addr + 1 < 2 ^ 64)
    (hP : rd s.M pReg = toWord addr) :
    rdE2 (semXIR I (e2LoadRegIR d pReg) s).M d = rdE2 s.M addr ∧
    Inv (semXIR I (e2LoadRegIR d pReg) s).M ∧
    (semXIR I (e2LoadRegIR d pReg) s).o = s.o ∧
    (semXIR I (e2LoadRegIR d pReg) s).M.size = s.M.size ∧
    ∀ r, r ≠ shT3 → r ≠ d → r ≠ d + 1 → rd (semXIR I (e2LoadRegIR d pReg) s).M r = rd s.M r := by
  have hs := hM.1
  rw [e2LoadRegIR, semXIR_seq, semXIR_seq]
  obtain ⟨l1, f1, hM1⟩ := load_sem (d := d) (p := pReg) (x := addr) I s hM (by omega) (by omega) hP (by omega)
  have hz1 : (semXIR I (.load d pReg) s).M.size = s.M.size := size_sem ..
  have ho1 : (semXIR I (.load d pReg) s).o = s.o := rfl
  generalize semXIR I (.load d pReg) s = s1 at l1 f1 hM1 hz1 ho1
  have hw2 : WF (.blk [.op .add shT3 pReg cOne]) := by simp [WF, Prim.dst, shT3]
  have hM2 := inv_sem I hw2 hM1
  have hz2 : (semXIR I (.blk [.op .add shT3 pReg cOne]) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hp2 : rd (semXIR I (.blk [.op .add shT3 pReg cOne]) s1).M shT3 = toWord (addr + 1) := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by rw [hz1]; unfold shT3 regs at *; omega),
      f1 pReg hdp.symm, hP, f1 cOne (by unfold cOne; omega), show rd s.M cOne = toWord 1 from hM.2 0 (by decide)]
    exact toWord_add addr 1
  have hf2 : ∀ r, r ≠ shT3 → rd (semXIR I (.blk [.op .add shT3 pReg cOne]) s1).M r = rd s1.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have ho2 : (semXIR I (.blk [.op .add shT3 pReg cOne]) s1).o = s.o := ho1
  generalize semXIR I (.blk [.op .add shT3 pReg cOne]) s1 = s2 at hM2 hz2 hp2 hf2 ho2
  obtain ⟨l3, f3, hM3⟩ := load_sem I s2 hM2 (by omega) hd' hp2 haddr64
  refine ⟨?_, hM3, ho2, (size_sem ..).trans hz2, fun r hrT hrd hrd1 => ?_⟩
  · apply QuadraticAlgebra.ext
    · change wK (rd _ d) = wK (rd s.M addr)
      rw [f3 d (by omega), hf2 d hdT, l1]
    · change wK (rd _ (d + 1)) = wK (rd s.M (addr + 1))
      rw [l3, hf2 (addr + 1) (by unfold shT3 regs at *; omega), f1 (addr + 1) (by unfold regs at *; omega)]
  · rw [f3 r hrd1, hf2 r hrT, f1 r hrd]

theorem setThetaIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d a : ℕ}
    (hd : 16 ≤ d) (hd' : d + 1 < regs) :
    rdE2 (semXIR I (setThetaIR d a) s).M d = thetaE2 a ∧
    Inv (semXIR I (setThetaIR d a) s).M ∧
    (semXIR I (setThetaIR d a) s).o = s.o ∧
    (semXIR I (setThetaIR d a) s).M.size = s.M.size ∧
    ∀ r, r ≠ d → r ≠ d + 1 → rd (semXIR I (setThetaIR d a) s).M r = rd s.M r := by
  have hs := hM.1
  have aux : ∀ v0 v1 : Word,
      rdE2 (semXIR I (.blk [.const d v0, .const (d + 1) v1]) s).M d = ⟨wK v0, wK v1⟩ ∧
      Inv (semXIR I (.blk [.const d v0, .const (d + 1) v1]) s).M ∧
      (semXIR I (.blk [.const d v0, .const (d + 1) v1]) s).o = s.o ∧
      (semXIR I (.blk [.const d v0, .const (d + 1) v1]) s).M.size = s.M.size ∧
      ∀ r, r ≠ d → r ≠ d + 1 → rd (semXIR I (.blk [.const d v0, .const (d + 1) v1]) s).M r = rd s.M r := by
    intro v0 v1
    refine ⟨?_, inv_sem I (by simp [WF, Prim.dst]; omega) hM, rfl, size_sem .., fun r h1 h2 => ?_⟩
    · apply QuadraticAlgebra.ext
      · simp only [rdE2, rdK, sem_blk, runPrims, List.foldl, Prim.run]
        rw [rd_set_ne (by omega), rd_set_self (by unfold regs at *; omega)]
      · simp only [rdE2, rdK, sem_blk, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by rw [size_set]; unfold regs at *; omega)]
    · simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  match a with
  | 0 => exact aux 1 0
  | 1 => exact aux 2 0
  | 2 => exact aux 0 1
  | _ + 3 => exact aux 0 2

/-! ### Stage 1: `unpackGIR_sem` -/

private theorem wf_blk_of {ps : List Prim}
    (h : ps.all (fun p => decide (4 ≤ p.dst)) = true) :
    WF (.blk ps) := fun p hp => of_decide_eq_true (List.all_eq_true.1 h p hp)

private theorem prim_const_sem (M : Mem) (d : ℕ) (v : Word) (hd : d < M.size) :
    rd (Prim.run M (.const d v)) d = v ∧
    (∀ r, r ≠ d → rd (Prim.run M (.const d v)) r = rd M r) ∧
    (Prim.run M (.const d v)).size = M.size :=
  ⟨rd_set_self hd, fun _ hr => rd_set_ne hr.symm, Array.size_setIfInBounds⟩

private theorem prim_op_sem (M : Mem) (op : XOp) (d a b : ℕ) (hd : d < M.size) :
    rd (Prim.run M (.op op d a b)) d = op.eval (rd M a) (rd M b) ∧
    (∀ r, r ≠ d → rd (Prim.run M (.op op d a b)) r = rd M r) ∧
    (Prim.run M (.op op d a b)).size = M.size :=
  ⟨rd_set_self hd, fun _ hr => rd_set_ne hr.symm, Array.size_setIfInBounds⟩

private theorem runPrims_cons (p : Prim) (ps : List Prim) (M : Mem) :
    runPrims (p :: ps) M = runPrims ps (Prim.run M p) := rfl

private theorem runPrims_nil (M : Mem) : runPrims [] M = M := rfl

private theorem unpackBlk1_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) {q c : ℕ}
    (hBlk : rd s.M shBlk = toWord q) (hJ : rd s.M shJ = toWord c) :
    let blk := XIR.blk [.const shT0 (toWord (XGB.strD 2)), .op .mul shP shBlk shT0,
      .const shT0 (toWord (XGB.colBD 2)), .op .add shP shP shT0, .op .add shP shP shJ]
    rd (semXIR I blk s).M shP = toWord (XGB.colBD 2 + q * XGB.strD 2 + c) ∧
    (∀ r, r ≠ shT0 → r ≠ shP → rd (semXIR I blk s).M r = rd s.M r) := by
  dsimp only; rw [sem_blk]
  generalize s.M = M at hs hBlk hJ ⊢
  rw [runPrims_cons]
  obtain ⟨r1, f1, z1⟩ := prim_const_sem M shT0 (toWord (XGB.strD 2)) (by clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M (.const shT0 (toWord (XGB.strD 2))) = M1 at r1 f1 z1 ⊢
  rw [runPrims_cons]
  obtain ⟨r2, f2, z2⟩ := prim_op_sem M1 .mul shP shBlk shT0 (by rw [z1]; clear * - hs; unfold shP regs at *; omega)
  rw [XOp.eval, f1 shBlk (by decide), hBlk, r1, toWord_mul'] at r2
  generalize Prim.run M1 (.op .mul shP shBlk shT0) = M2 at r2 f2 z2 ⊢
  rw [runPrims_cons]
  obtain ⟨r3, f3, z3⟩ := prim_const_sem M2 shT0 (toWord (XGB.colBD 2)) (by rw [z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M2 (.const shT0 (toWord (XGB.colBD 2))) = M3 at r3 f3 z3 ⊢
  rw [runPrims_cons]
  obtain ⟨r4, f4, z4⟩ := prim_op_sem M3 .add shP shP shT0 (by rw [z3, z2, z1]; clear * - hs; unfold shP regs at *; omega)
  rw [XOp.eval, f3 shP (by decide), r2, r3, toWord_add] at r4
  generalize Prim.run M3 (.op .add shP shP shT0) = M4 at r4 f4 z4 ⊢
  rw [runPrims_cons, runPrims_nil]
  obtain ⟨r5, f5, _⟩ := prim_op_sem M4 .add shP shP shJ (by rw [z4, z3, z2, z1]; clear * - hs; unfold shP regs at *; omega)
  rw [XOp.eval, r4, f4 shJ (by decide), f3 shJ (by decide), f2 shJ (by decide), f1 shJ (by decide), hJ, toWord_add] at r5
  refine ⟨r5.trans (congrArg toWord (by clear * -; ring)), fun r h1 h2 => ?_⟩
  rw [f5 r h2, f4 r h2, f3 r h1, f2 r h2, f1 r h1]

private theorem unpackBlk4_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) {q c : ℕ}
    (hBlk : rd s.M shBlk = toWord q) (hJ : rd s.M shJ = toWord c) :
    let blk := XIR.blk [.const shT0 128, .op .mul shQ shJ shT0,
      .op .add shT1 shBlk shBlk, .op .add shQ shQ shT1,
      .const shT0 (toWord hG), .op .add shQ shQ shT0]
    rd (semXIR I blk s).M shQ = toWord (hG + 128 * c + 2 * q) ∧
    (∀ r, r ≠ shT0 → r ≠ shT1 → r ≠ shQ → rd (semXIR I blk s).M r = rd s.M r) := by
  dsimp only; rw [sem_blk]
  generalize s.M = M at hs hBlk hJ ⊢
  rw [runPrims_cons]
  obtain ⟨r1, f1, z1⟩ := prim_const_sem M shT0 128 (by clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M (.const shT0 128) = M1 at r1 f1 z1 ⊢
  rw [runPrims_cons]
  obtain ⟨r2, f2, z2⟩ := prim_op_sem M1 .mul shQ shJ shT0 (by rw [z1]; clear * - hs; unfold shQ regs at *; omega)
  rw [XOp.eval, f1 shJ (by decide), hJ, r1, show (128 : Word) = toWord 128 from rfl, toWord_mul'] at r2
  generalize Prim.run M1 (.op .mul shQ shJ shT0) = M2 at r2 f2 z2 ⊢
  rw [runPrims_cons]
  obtain ⟨r3, f3, z3⟩ := prim_op_sem M2 .add shT1 shBlk shBlk (by rw [z2, z1]; clear * - hs; unfold shT1 regs at *; omega)
  rw [XOp.eval, f2 shBlk (by decide), f1 shBlk (by decide), hBlk, toWord_add] at r3
  generalize Prim.run M2 (.op .add shT1 shBlk shBlk) = M3 at r3 f3 z3 ⊢
  rw [runPrims_cons]
  obtain ⟨r4, f4, z4⟩ := prim_op_sem M3 .add shQ shQ shT1 (by rw [z3, z2, z1]; clear * - hs; unfold shQ regs at *; omega)
  rw [XOp.eval, f3 shQ (by decide), r2, r3, toWord_add] at r4
  generalize Prim.run M3 (.op .add shQ shQ shT1) = M4 at r4 f4 z4 ⊢
  rw [runPrims_cons]
  obtain ⟨r5, f5, z5⟩ := prim_const_sem M4 shT0 (toWord hG) (by rw [z4, z3, z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M4 (.const shT0 (toWord hG)) = M5 at r5 f5 z5 ⊢
  rw [runPrims_cons, runPrims_nil]
  obtain ⟨r6, f6, _⟩ := prim_op_sem M5 .add shQ shQ shT0 (by rw [z5, z4, z3, z2, z1]; clear * - hs; unfold shQ regs at *; omega)
  rw [XOp.eval, f5 shQ (by decide), r4, r5, toWord_add] at r6
  refine ⟨r6.trans (congrArg toWord (by clear * -; ring)), fun r h1 h2 h3 => ?_⟩
  rw [f6 r h3, f5 r h1, f4 r h3, f3 r h2, f2 r h3, f1 r h1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem unpackInnerBody_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {q c : ℕ} (hq : q < 64) (hc : c < 546)
    (hsz : hG + 2 ^ 25 ≤ s.M.size)
    (hBlk : rd s.M shBlk = toWord q) (hJ : rd s.M shJ = toWord c)
    (hMask : rd s.M shMask = toWord (2 ^ 32 - 1)) (h32 : rd s.M sh32 = toWord 32) :
    rdK (semXIR I unpackInnerBody s).M (hG + 128 * c + 2 * q) =
      point (decode (rdK s.M (XGB.colBD 2 + q * XGB.strD 2 + c)).toBitVec.toNat % 2 ^ 32) ∧
    rdK (semXIR I unpackInnerBody s).M (hG + 128 * c + 2 * q + 1) =
      point (decode (rdK s.M (XGB.colBD 2 + q * XGB.strD 2 + c)).toBitVec.toNat / 2 ^ 32) ∧
    rd (semXIR I unpackInnerBody s).M shBlk = toWord q ∧
    rd (semXIR I unpackInnerBody s).M shJ = toWord (c + 1) ∧
    rd (semXIR I unpackInnerBody s).M shMask = toWord (2 ^ 32 - 1) ∧
    rd (semXIR I unpackInnerBody s).M sh32 = toWord 32 ∧
    Inv (semXIR I unpackInnerBody s).M ∧
    (semXIR I unpackInnerBody s).M.size = s.M.size ∧
    (∀ x, regs ≤ x → x ≠ hG + 128 * c + 2 * q → x ≠ hG + 128 * c + 2 * q + 1 →
      rd (semXIR I unpackInnerBody s).M x = rd s.M x) := by
  have hs := hM.1
  have hsrc : regs ≤ XGB.colBD 2 + q * XGB.strD 2 + c ∧ XGB.colBD 2 + q * XGB.strD 2 + c < 2 ^ 64 := by
    have h2 : XGB.colBD 2 = 8100000000 := rfl
    have h3 : XGB.strD 2 = 4194304 := rfl
    rw [h2, h3]; unfold regs; omega
  have hdst : regs ≤ hG + 128 * c + 2 * q ∧ hG + 128 * c + 2 * q + 1 < hG + 2 ^ 25 ∧
      hG + 128 * c + 2 * q + 1 < 2 ^ 64 := by
    unfold regs hG; omega
  rw [unpackInnerBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- Step 1: source pointer `shP = colBD 2 + q * strD 2 + c`
  let blk1 := XIR.blk [.const shT0 (toWord (XGB.strD 2)), .op .mul shP shBlk shT0,
    .const shT0 (toWord (XGB.colBD 2)), .op .add shP shP shT0, .op .add shP shP shJ]
  have hM1 := inv_sem (P := blk1) I (wf_blk_of (by decide)) hM
  have hz1 : (semXIR I blk1 s).M.size = s.M.size := size_sem ..
  obtain ⟨hp1, hf1⟩ := unpackBlk1_sem I s hs hBlk hJ
  generalize semXIR I blk1 s = s1 at hM1 hz1 hp1 hf1 ⊢
  -- Step 2: load `shW := M[shP]`
  obtain ⟨l2, f2, hM2⟩ := load_sem (d := shW) (p := shP) (x := XGB.colBD 2 + q * XGB.strD 2 + c) I s1 hM1 (by decide) (by decide) hp1 hsrc.2
  have hz2 : (semXIR I (.load shW shP) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hw2_val : rdK (semXIR I (.load shW shP) s1).M shW = rdK s.M (XGB.colBD 2 + q * XGB.strD 2 + c) :=
    rdK_eq (l2.trans (hf1 _ (by clear * - hsrc; unfold shT0 regs at *; omega) (by clear * - hsrc; unfold shP regs at *; omega)))
  have hMask2 : rd (semXIR I (.load shW shP) s1).M shMask = toWord (2 ^ 32 - 1) := by
    rw [f2 shMask (by decide), hf1 shMask (by decide) (by decide), hMask]
  have h32_2 : rd (semXIR I (.load shW shP) s1).M sh32 = toWord 32 := by
    rw [f2 sh32 (by decide), hf1 sh32 (by decide) (by decide), h32]
  generalize semXIR I (.load shW shP) s1 = s2 at l2 f2 hM2 hz2 hw2_val hMask2 h32_2 ⊢
  -- Step 3: `splitBF64IR shV0 shV1 shW`
  obtain ⟨spLo, spHi, hM3, _, hz3, f3⟩ := splitBF64IR_sem (dLo := shV0) (dHi := shV1) (src := shW) I s2 hM2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hMask2 h32_2
  rw [hw2_val] at spLo spHi
  have hz3' : (semXIR I (splitBF64IR shV0 shV1 shW) s2).M.size = s.M.size := hz3.trans hz2
  generalize semXIR I (splitBF64IR shV0 shV1 shW) s2 = s3 at spLo spHi hM3 hz3' f3 ⊢
  have fr3 : ∀ r, 9 ≤ r → r ≠ shT0 → r ≠ shP → r ≠ shW → r ≠ shV0 → r ≠ shV1 → rd s3.M r = rd s.M r :=
    fun r hr h1 h2 h3 h4 h5 => (f3 r hr h3 h4 h5).trans ((f2 r h3).trans (hf1 r h1 h2))
  -- Step 4: destination pointer `shQ = hG + 128 * c + 2 * q`
  let blk4 := XIR.blk [.const shT0 128, .op .mul shQ shJ shT0,
    .op .add shT1 shBlk shBlk, .op .add shQ shQ shT1,
    .const shT0 (toWord hG), .op .add shQ shQ shT0]
  have hM4 := inv_sem (P := blk4) I (wf_blk_of (by decide)) hM3
  have hz4 : (semXIR I blk4 s3).M.size = s.M.size := (size_sem ..).trans hz3'
  have hBlk3 : rd s3.M shBlk = toWord q :=
    (fr3 shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlk
  have hJ3 : rd s3.M shJ = toWord c :=
    (fr3 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ
  obtain ⟨hq4, hf4⟩ := unpackBlk4_sem I s3 hM3.1 hBlk3 hJ3
  generalize semXIR I blk4 s3 = s4 at hM4 hz4 hq4 hf4 ⊢
  -- Step 5: store `M[shQ] := shV0`
  obtain ⟨st5, f5, hM5⟩ := store_sem (p := shQ) (v := shV0) (x := hG + 128 * c + 2 * q) I s4 hM4 (by decide) (by decide) hq4 hdst.1 (by clear * - hdst; omega) (by rw [hz4]; clear * - hdst hsz; omega)
  have hz5 : (semXIR I (.store shQ shV0) s4).M.size = s.M.size := (size_sem ..).trans hz4
  generalize semXIR I (.store shQ shV0) s4 = s5 at st5 f5 hM5 hz5 ⊢
  -- Step 6: `shQ := shQ + 1`
  have hM6 := inv_sem (P := (.blk [.op .add shQ shQ cOne])) I (wf_blk_of (by decide)) hM5
  have hz6 : (semXIR I (.blk [.op .add shQ shQ cOne]) s5).M.size = s.M.size := (size_sem ..).trans hz5
  have hq6 : rd (semXIR I (.blk [.op .add shQ shQ cOne]) s5).M shQ = toWord (hG + 128 * c + 2 * q + 1) := by
    have hs5 := hM5.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs5; unfold shQ regs at *; omega),
      f5 shQ (by clear * -; unfold shQ hG; omega) (by decide), hq4,
      show rd s5.M cOne = toWord 1 from hM5.2 0 (by decide)]
    exact toWord_add _ 1
  have hf6 : ∀ r, r ≠ shQ → rd (semXIR I (.blk [.op .add shQ shQ cOne]) s5).M r = rd s5.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .add shQ shQ cOne]) s5 = s6 at hM6 hz6 hq6 hf6 ⊢
  -- Step 7: store `M[shQ] := shV1`
  obtain ⟨st7, f7, hM7⟩ := store_sem (p := shQ) (v := shV1) (x := hG + 128 * c + 2 * q + 1) I s6 hM6 (by decide) (by decide) hq6 (by clear * - hdst; omega) hdst.2.2 (by rw [hz6]; clear * - hdst hsz; omega)
  have hz7 : (semXIR I (.store shQ shV1) s6).M.size = s.M.size := (size_sem ..).trans hz6
  generalize semXIR I (.store shQ shV1) s6 = s7 at st7 f7 hM7 hz7 ⊢
  -- Step 8: `shJ := shJ + 1`
  have hM8 := inv_sem (P := (.blk [.op .add shJ shJ cOne])) I (wf_blk_of (by decide)) hM7
  have hz8 : (semXIR I (.blk [.op .add shJ shJ cOne]) s7).M.size = s.M.size := (size_sem ..).trans hz7
  have hf8 : ∀ r, r ≠ shJ → rd (semXIR I (.blk [.op .add shJ shJ cOne]) s7).M r = rd s7.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have frAll : ∀ r, 9 ≤ r → r ≠ shT0 → r ≠ shT1 → r ≠ shP → r ≠ shQ → r ≠ shW → r ≠ shV0 → r ≠ shV1 →
      r ≠ shJ → r ≠ hG + 128 * c + 2 * q → r ≠ hG + 128 * c + 2 * q + 1 →
      rd (semXIR I (.blk [.op .add shJ shJ cOne]) s7).M r = rd s.M r :=
    fun r hr h1 h2 h3 h4 h5 h6 h7 h8 hx0 hx1 => by
      rw [hf8 r h8, f7 r hx1 (by clear * - hr; unfold cTmp; omega), hf6 r h4, f5 r hx0 (by clear * - hr; unfold cTmp; omega),
        hf4 r h1 h2 h4, fr3 r hr h1 h3 h5 h6 h7]
  have hJ8 : rd (semXIR I (.blk [.op .add shJ shJ cOne]) s7).M shJ = toWord (c + 1) := by
    have hs7 := hM7.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs7; unfold shJ regs at *; omega),
      f7 shJ (by clear * -; unfold shJ hG; omega) (by decide),
      hf6 shJ (by decide), f5 shJ (by clear * -; unfold shJ hG; omega) (by decide),
      hf4 shJ (by decide) (by decide) (by decide), hJ3,
      show rd s7.M cOne = toWord 1 from hM7.2 0 (by decide)]
    exact toWord_add c 1
  generalize semXIR I (.blk [.op .add shJ shJ cOne]) s7 = s8 at hM8 hz8 hf8 frAll hJ8 ⊢
  refine ⟨?_, ?_, ?_, hJ8, ?_, ?_, hM8, hz8, ?_⟩
  · refine (rdK_eq ?_).trans spLo
    rw [hf8 _ (by clear * -; unfold shJ hG; omega),
      f7 _ (by clear * -; omega) (by clear * -; unfold cTmp hG; omega),
      hf6 _ (by clear * -; unfold shQ hG; omega), st5,
      hf4 shV0 (by decide) (by decide) (by decide)]
  · refine (rdK_eq ?_).trans spHi
    rw [hf8 _ (by clear * -; unfold shJ hG; omega), st7,
      hf6 shV1 (by decide), f5 shV1 (by clear * -; unfold shV1 hG; omega) (by decide),
      hf4 shV1 (by decide) (by decide) (by decide)]
  · exact (frAll shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by clear * -; unfold shBlk hG; omega) (by clear * -; unfold shBlk hG; omega)).trans hBlk
  · exact (frAll shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by clear * -; unfold shMask hG; omega) (by clear * -; unfold shMask hG; omega)).trans hMask
  · exact (frAll sh32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by clear * -; unfold sh32 hG; omega) (by clear * -; unfold sh32 hG; omega)).trans h32
  · intro x hx hx0 hx1
    exact frAll x (by clear * - hx; unfold regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega)
      (by clear * - hx; unfold shT1 regs at *; omega) (by clear * - hx; unfold shP regs at *; omega)
      (by clear * - hx; unfold shQ regs at *; omega) (by clear * - hx; unfold shW regs at *; omega)
      (by clear * - hx; unfold shV0 regs at *; omega) (by clear * - hx; unfold shV1 regs at *; omega)
      (by clear * - hx; unfold shJ regs at *; omega) hx0 hx1

theorem unpackGIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (Gcols : ℕ → ℕ → BF64)
    (hsz : hG + 2 ^ 25 ≤ s.M.size)
    (hGcols : ∀ q < 64, ∀ c < 546, rdK s.M (XGB.colBD 2 + q * XGB.strD 2 + c) = Gcols q c) :
    (∀ p < 2 ^ 25, rdK (semXIR I unpackGIR s).M (hG + p) = encN point (unpackGVec Gcols) p) ∧
    (∀ v < 26, ∀ i < 26, rdK (semXIR I unpackGIR s).M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0) ∧
    Inv (semXIR I unpackGIR s).M ∧
    (semXIR I unpackGIR s).o = s.o ∧
    (semXIR I unpackGIR s).M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hTb ∨ hTb + 26 * 26 ≤ x) → (x < hG ∨ hG + 2 ^ 25 ≤ x) →
      rd (semXIR I unpackGIR s).M x = rd s.M x := by
  have hTbSz : hTb + 26 * 26 ≤ s.M.size := by unfold hTb hG at *; omega
  have hColDisj : ∀ q < 64, ∀ c < 546,
      XGB.colBD 2 + q * XGB.strD 2 + c < hTb ∧ XGB.colBD 2 + q * XGB.strD 2 + c < hG := fun q hq c hc => by
    have h2 : XGB.colBD 2 = 8100000000 := rfl
    have h3 : XGB.strD 2 = 4194304 := rfl
    rw [h2, h3]; unfold hTb hG; omega
  suffices hmain :
      (∀ p < 2 ^ 25, rdK (semXIR I unpackGIR s).M (hG + p) = encN point (unpackGVec Gcols) p) ∧
      (∀ v < 26, ∀ i < 26, rdK (semXIR I unpackGIR s).M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0) ∧
      Inv (semXIR I unpackGIR s).M ∧
      (semXIR I unpackGIR s).M.size = s.M.size ∧
      ∀ x, regs ≤ x → (x < hTb ∨ hTb + 26 * 26 ≤ x) → (x < hG ∨ hG + 2 ^ 25 ≤ x) →
        rd (semXIR I unpackGIR s).M x = rd s.M x by
    have ho_all : (semXIR I unpackGIR s).o = s.o := sem_oF I _ s (by
      have h0 := stepHGlueIR_wf_fixed_out.2.2.2.2.2.2
      simp only [stepHGlueIR, hasOutF, Bool.or_eq_false_iff] at h0
      exact h0.1)
    exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, ho_all, hmain.2.2.2.1, hmain.2.2.2.2⟩
  rw [unpackGIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- 1. `wtabNIR 26 hTb`
  obtain ⟨w1, wf1, hM1, hz1⟩ := NTT.wtabNIR_sem (N := 26) (tb := hTb) I s hM (by norm_num) (by norm_num)
    (by decide) (by decide) hTbSz
  generalize semXIR I (NTT.wtabNIR 26 hTb) s = s1 at w1 wf1 hM1 hz1
  -- 2. `zeroIR (2 ^ 25) hG`
  obtain ⟨z2, zf2, hM2⟩ := zeroIR_sem (n := 2 ^ 25) (dst := hG) I s1 hM1 (by norm_num)
    (by decide) (by decide) (by rw [hz1]; exact hsz)
  have hz2 : (semXIR I (zeroIR (2 ^ 25) hG) s1).M.size = s.M.size := (size_sem ..).trans hz1
  generalize semXIR I (zeroIR (2 ^ 25) hG) s1 = s2 at z2 zf2 hM2 hz2
  -- 3. init `shMask, sh32, shBlk, shBlkN`
  let blk3 := XIR.blk [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32,
    .const shBlk 0, .const shBlkN 64]
  have hw3 : WF blk3 := by simp [blk3, WF, Prim.dst, shMask, sh32, shBlk, shBlkN]
  have hM3 := inv_sem I hw3 hM2
  have hz3 : (semXIR I blk3 s2).M.size = s.M.size := (size_sem ..).trans hz2
  have hr3 : rd (semXIR I blk3 s2).M shMask = toWord (2 ^ 32 - 1) ∧
      rd (semXIR I blk3 s2).M sh32 = toWord 32 ∧
      rd (semXIR I blk3 s2).M shBlk = toWord 0 ∧
      rd (semXIR I blk3 s2).M shBlkN = toWord 64 := by
    simp only [blk3, sem_blk, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide),
        rd_set_self (by rw [hz2]; unfold shMask regs at *; have := hM.1; omega)]
    · rw [rd_set_ne (by decide), rd_set_ne (by decide),
        rd_set_self (by simp only [size_set]; rw [hz2]; unfold sh32 regs at *; have := hM.1; omega)]; rfl
    · rw [rd_set_ne (by decide),
        rd_set_self (by simp only [size_set]; rw [hz2]; unfold shBlk regs at *; have := hM.1; omega)]; rfl
    · rw [rd_set_self (by simp only [size_set]; rw [hz2]; unfold shBlkN regs at *; have := hM.1; omega)]; rfl
  have hf3 : ∀ x, regs ≤ x → rd (semXIR I blk3 s2).M x = rd s2.M x := fun x hx => by
    simp only [blk3, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by unfold shBlkN regs at *; omega), rd_set_ne (by unfold shBlk regs at *; omega),
      rd_set_ne (by unfold sh32 regs at *; omega), rd_set_ne (by unfold shMask regs at *; omega)]
  generalize semXIR I blk3 s2 = s3 at hM3 hz3 hr3 hf3
  -- 4. Outer loop `64` times (`q = 0..63`)
  let Pout : ℕ → St → Prop := fun q st =>
    Inv st.M ∧ st.M.size = s.M.size ∧
    rd st.M shBlk = toWord q ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧ rd st.M sh32 = toWord 32 ∧
    (∀ k < 2 ^ 25, rdK st.M (hG + k) =
      if hk : k < 69888 then (if (k % 128) / 2 < q then unpackGVec Gcols ⟨k, hk⟩ else 0) else 0) ∧
    (∀ x, regs ≤ x → (x < hG ∨ hG + 2 ^ 25 ≤ x) → rd st.M x = rd s2.M x)
  have hPout0 : Pout 0 ⟨entryK shBlkC shBlkN (toWord 64) s3.M, s3.o⟩ := by
    refine ⟨inv_entryK hM3 (by decide), (size_entryK ..).trans hz3, ?_, ?_, ?_, ?_, ?_⟩
    · exact (entryK_frame _ (by decide) (by decide)).trans hr3.2.2.1
    · exact (entryK_frame _ (by decide) (by decide)).trans hr3.1
    · exact (entryK_frame _ (by decide) (by decide)).trans hr3.2.1
    · intro k hk
      have h0 : rdK (entryK shBlkC shBlkN (toWord 64) s3.M) (hG + k) = 0 := by
        rw [rdK, entryK_frame _ (by clear * -; unfold shBlkC hG; omega) (by clear * -; unfold cTmp hG; omega),
          hf3 _ (by clear * -; unfold regs hG; omega), z2 k hk]
        exact show wK 0 = 0 from rfl
      rw [h0]; split_ifs with hk' hlt
      · omega
      · rfl
      · rfl
    · intro x hx hGout
      exact (entryK_frame _ (by unfold shBlkC regs at *; omega) (by unfold cTmp regs at *; omega)).trans (hf3 x hx)
  have hStepOut : ∀ q st, q < 64 → Pout q st → Pout (q + 1) (decS shBlkC (semXIR I unpackOuterBody st)) := by
    intro q st hq ⟨hMi, hzi, hBlki, hMaski, h32i, hGi, hFi⟩
    rw [unpackOuterBody, semXIR_seq, semXIR_seq]
    have hwa : WF (.blk [.const shJ 0, .const shN1 546]) := by simp [WF, Prim.dst, shJ, shN1]
    have hMa := inv_sem I hwa hMi
    have hza : (semXIR I (.blk [.const shJ 0, .const shN1 546]) st).M.size = s.M.size := (size_sem ..).trans hzi
    have hra : rd (semXIR I (.blk [.const shJ 0, .const shN1 546]) st).M shJ = toWord 0 ∧
        rd (semXIR I (.blk [.const shJ 0, .const shN1 546]) st).M shN1 = toWord 546 := by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_⟩
      · rw [rd_set_ne (by decide), rd_set_self (by rw [hzi]; unfold shJ regs at *; have := hM.1; omega)]; rfl
      · rw [rd_set_self (by simp only [size_set]; rw [hzi]; unfold shN1 regs at *; have := hM.1; omega)]; rfl
    have hfa : ∀ r, r ≠ shJ → r ≠ shN1 → rd (semXIR I (.blk [.const shJ 0, .const shN1 546]) st).M r = rd st.M r :=
      fun r h1 h2 => by simp only [sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I (.blk [.const shJ 0, .const shN1 546]) st = sa at hMa hza hra hfa
    let Pin : ℕ → St → Prop := fun c st' =>
      Inv st'.M ∧ st'.M.size = s.M.size ∧
      rd st'.M shBlk = toWord q ∧ rd st'.M shJ = toWord c ∧
      rd st'.M shMask = toWord (2 ^ 32 - 1) ∧ rd st'.M sh32 = toWord 32 ∧
      (∀ k < 2 ^ 25, rdK st'.M (hG + k) =
        if hk : k < 69888 then
          (if (k % 128) / 2 < q ∨ ((k % 128) / 2 = q ∧ k / 128 < c) then unpackGVec Gcols ⟨k, hk⟩ else 0)
        else 0) ∧
      (∀ x, regs ≤ x → (x < hG ∨ hG + 2 ^ 25 ≤ x) → rd st'.M x = rd s2.M x)
    have hPin0 : Pin 0 ⟨entryK shC1 shN1 (toWord 546) sa.M, sa.o⟩ := by
      refine ⟨inv_entryK hMa (by decide), (size_entryK ..).trans hza, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (entryK_frame _ (by decide) (by decide)).trans ((hfa _ (by decide) (by decide)).trans hBlki)
      · exact (entryK_frame _ (by decide) (by decide)).trans hra.1
      · exact (entryK_frame _ (by decide) (by decide)).trans ((hfa _ (by decide) (by decide)).trans hMaski)
      · exact (entryK_frame _ (by decide) (by decide)).trans ((hfa _ (by decide) (by decide)).trans h32i)
      · intro k hk
        rw [rdK_eq ((entryK_frame _ (by unfold shC1 hG; omega) (by unfold cTmp hG; omega)).trans
          (hfa _ (by unfold shJ hG; omega) (by unfold shN1 hG; omega))), hGi k hk]
        split_ifs with hk' h1 h2 <;> try rfl
        · omega
        · omega
      · intro x hx hGout
        exact (entryK_frame _ (by unfold shC1 regs at *; omega) (by unfold cTmp regs at *; omega)).trans
          ((hfa _ (by unfold shJ regs at *; omega) (by unfold shN1 regs at *; omega)).trans (hFi x hx hGout))
    have hStepIn : ∀ c st', c < 546 → Pin c st' → Pin (c + 1) (decS shC1 (semXIR I unpackInnerBody st')) := by
      intro c st' hc ⟨hMj, hzj, hBlkj, hJj, hMaskj, h32j, hGj, hFj⟩
      obtain ⟨uLo, uHi, uBlk, uJ, uMsk, u32, hMj', hzj', uHeap⟩ :=
        unpackInnerBody_sem I st' hMj hq hc (by rw [hzj]; exact hsz) hBlkj hJj hMaskj h32j
      have hsrcEq : rdK st'.M (XGB.colBD 2 + q * XGB.strD 2 + c) = Gcols q c := by
        have hd := hColDisj q hq c hc
        have hreg : regs ≤ XGB.colBD 2 + q * XGB.strD 2 + c := by
          have h2 : XGB.colBD 2 = 8100000000 := rfl; clear * - h2; rw [h2]; unfold regs; omega
        rw [rdK, hFj _ hreg (Or.inl hd.2), zf2 _ hreg (Or.inl hd.2), wf1 _ hreg (Or.inl hd.1)]
        exact hGcols q hq c hc
      rw [hsrcEq] at uLo uHi
      generalize semXIR I unpackInnerBody st' = st'' at uLo uHi uBlk uJ uMsk u32 hMj' hzj' uHeap ⊢
      refine ⟨inv_decS (c := shC1) (s := st'') hMj' (by decide), (size_decS ..).trans (hzj'.trans hzj),
        (rd_decS (by decide) _).trans uBlk, (rd_decS (by decide) _).trans uJ,
        (rd_decS (by decide) _).trans uMsk, (rd_decS (by decide) _).trans u32, ?_, ?_⟩
      · intro k hk
        rw [rdK_eq (rd_decS (by unfold shC1 hG; omega) _)]
        by_cases h0 : k = 128 * c + 2 * q
        · subst h0
          rw [show hG + (128 * c + 2 * q) = hG + 128 * c + 2 * q by omega, uLo,
            dite_eq_left (by omega), ite_eq_left (Or.inr ⟨by omega, by omega⟩)]
          simp only [unpackGVec, show (128 * c + 2 * q) / 128 = c by omega,
            show (128 * c + 2 * q) % 128 = 2 * q by omega, show (2 * q) / 2 = q by omega,
            show (2 * q) % 2 = 0 by omega, ↓reduceIte]
        · by_cases h1 : k = 128 * c + 2 * q + 1
          · subst h1
            rw [show hG + (128 * c + 2 * q + 1) = hG + 128 * c + 2 * q + 1 by omega, uHi,
              dite_eq_left (by omega), ite_eq_left (Or.inr ⟨by omega, by omega⟩)]
            simp only [unpackGVec, show (128 * c + 2 * q + 1) / 128 = c by omega,
              show (128 * c + 2 * q + 1) % 128 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega,
              show (2 * q + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          · rw [rdK_eq (uHeap (hG + k) (by clear * -; unfold regs hG; omega) (by clear * - h0; omega) (by clear * - h1; omega)), hGj k hk]
            by_cases hk' : k < 69888
            · rw [dite_eq_left hk', dite_eq_left hk']
              have hiff : (k % 128 / 2 < q ∨ k % 128 / 2 = q ∧ k / 128 < c) ↔
                  (k % 128 / 2 < q ∨ k % 128 / 2 = q ∧ k / 128 < c + 1) := by
                constructor
                · rintro (h | ⟨heq, hlt⟩)
                  · exact Or.inl h
                  · exact Or.inr ⟨heq, by omega⟩
                · rintro (h | ⟨heq, hlt⟩)
                  · exact Or.inl h
                  · by_cases hkc : k / 128 < c
                    · exact Or.inr ⟨heq, hkc⟩
                    · exfalso
                      have hcEq : k / 128 = c := by omega
                      have hrEq : k % 128 = 2 * q ∨ k % 128 = 2 * q + 1 := by omega
                      rcases hrEq with h2 | h2 <;> omega
              simp only [hiff]
            · rw [dite_eq_right hk', dite_eq_right hk']
      · intro x hx hGout
        rw [rd_decS (by unfold shC1 regs at *; omega),
          uHeap x hx (by unfold hG at *; omega) (by unfold hG at *; omega), hFj x hx hGout]
    have hIn := loopK_run (K := 546) I unpackInnerBody Pin sa hMa (by decide) (by decide) (by decide) hra.2
      (by norm_num) hPin0 hStepIn
    have hL560 : (546 : Word) = toWord 546 := rfl
    rw [hL560]
    change Pout (q + 1) (decS shBlkC (semXIR I (.blk [.op .add shBlk shBlk cOne])
      (semXIR I (.loopK shC1 shN1 (toWord 546) unpackInnerBody) sa)))
    generalize semXIR I (.loopK shC1 shN1 (toWord 546) unpackInnerBody) sa = sb at hIn ⊢
    obtain ⟨hMb, hzb, hBlkb, _, hMaskb, h32b, hGb, hFb⟩ := hIn
    have hwb : WF (.blk [.op .add shBlk shBlk cOne]) := by simp [WF, Prim.dst, shBlk]
    have hMc := inv_sem I hwb hMb
    have hzc : (semXIR I (.blk [.op .add shBlk shBlk cOne]) sb).M.size = s.M.size := (size_sem ..).trans hzb
    have hfc : ∀ r, r ≠ shBlk → rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) sb).M r = rd sb.M r :=
      fun r hr => by simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    have hBlkC : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) sb).M shBlk = toWord (q + 1) := by
      simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by rw [hzb]; unfold shBlk regs at *; have := hM.1; omega), hBlkb,
        show rd sb.M cOne = toWord 1 from hMb.2 0 (by decide)]
      exact toWord_add q 1
    generalize semXIR I (.blk [.op .add shBlk shBlk cOne]) sb = sc at hMc hzc hfc hBlkC ⊢
    refine ⟨inv_decS (c := shBlkC) (s := sc) hMc (by decide), (size_decS ..).trans hzc, ?_, ?_, ?_, ?_, ?_⟩
    · exact (rd_decS (by decide) _).trans hBlkC
    · exact (rd_decS (by decide) _).trans ((hfc _ (by decide)).trans hMaskb)
    · exact (rd_decS (by decide) _).trans ((hfc _ (by decide)).trans h32b)
    · intro k hk
      rw [rdK_eq ((rd_decS (by unfold shBlkC hG; omega) _).trans (hfc _ (by unfold shBlk hG; omega))), hGb k hk]
      split_ifs with hk' h1 h2 <;> try rfl
      · omega
      · omega
    · intro x hx hGout
      exact (rd_decS (by unfold shBlkC regs at *; omega) _).trans
        ((hfc _ (by unfold shBlk regs at *; omega)).trans (hFb x hx hGout))
  have hOut := loopK_run (K := 64) I unpackOuterBody Pout s3 hM3 (by decide) (by decide) (by decide) hr3.2.2.2
    (by norm_num) hPout0 hStepOut
  have hL64 : (64 : Word) = toWord 64 := rfl
  rw [hL64]
  generalize semXIR I (.loopK shBlkC shBlkN (toWord 64) unpackOuterBody) s3 = s4 at hOut ⊢
  obtain ⟨hM4, hz4, _, _, _, hG4, hF4⟩ := hOut
  -- 5. Set `rA0 = hG` and run `fwd2NIR 26 25 hTb`
  have hw5 : WF (.blk [.const rA0 (toWord hG)]) := by simp [WF, Prim.dst, rA0]
  have hM5 := inv_sem I hw5 hM4
  have hz5 : (semXIR I (.blk [.const rA0 (toWord hG)]) s4).M.size = s.M.size := (size_sem ..).trans hz4
  have hr5 : rd (semXIR I (.blk [.const rA0 (toWord hG)]) s4).M rA0 = toWord hG := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by rw [hz4]; have := hM.1; clear * - this; unfold rA0 regs at *; omega)
  have hf5 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rA0 (toWord hG)]) s4).M x = rd s4.M x := fun x hx => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_ne (by clear * - hx; unfold rA0 regs at *; omega)
  generalize semXIR I (.blk [.const rA0 (toWord hG)]) s4 = s5 at hM5 hz5 hr5 hf5 ⊢
  have hW5 : ∀ v < 26, ∀ i < 26, rdK s5.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0 := fun v hv i hi => by
    have hreg : regs ≤ hTb + 26 * v + i := by clear * -; unfold regs hTb; omega
    have hGlt : hTb + 26 * v + i < hG := by clear * - hv hi; unfold hTb hG; omega
    rw [rdK, hf5 _ hreg, hF4 _ hreg (Or.inl hGlt), zf2 _ hreg (Or.inl hGlt)]
    exact w1 v hv i hi
  let Y : ℕ → BF64 := fun k => if hk : k < 69888 then unpackGVec Gcols ⟨k, hk⟩ else 0
  have hY5 : ∀ k < 2 ^ 25, rdK s5.M (hG + k) = Y k := fun k hk => by
    rw [rdK_eq (hf5 _ (by clear * -; unfold regs hG; omega)), hG4 k hk]
    dsimp only [Y]; split_ifs with hk' hq
    · rfl
    · omega
    · rfl
  obtain ⟨f6, ff6, hM6⟩ := NTT.fwd2NIR_sem (N := 26) (A := hG) (tb := hTb) (ℓ := 25) (Y := Y)
    I s5 hM5 (by norm_num) (by norm_num) (by decide) (by decide) (by rw [hz5]; exact hsz)
    (by decide) (by decide) (Or.inl (by decide)) hr5 hW5 hY5
  refine ⟨fun p hp => ?_, fun v hv i hi => ?_, hM6, (size_sem ..).trans hz5, fun x hx hTbOut hGOut => ?_⟩
  · rw [f6 p hp]
    have e1 : fwdRun point 26 25 Y p = encN point (fun x : Fin (2 ^ 25) => Y x) p :=
      fwdRun_enc point_xor (point_injOn_N (by norm_num)) le_rfl (by norm_num) (fun x : Fin (2 ^ 25) => Y x) Y
        (fun x => by dsimp only [Y]; split_ifs <;> first | rfl | omega) hp
    have e2 : encN point (fun x : Fin (2 ^ 25) => Y x) p = encN point (fun x : Fin 69888 => Y x) p := by
      simp only [encN]
      rw [Fin.sum_univ_eq_sum_range (fun x => Y x * algebraMap BF64 BF64 ((novelX point x).eval (point p))) (2 ^ 25),
        Fin.sum_univ_eq_sum_range (fun x => Y x * algebraMap BF64 BF64 ((novelX point x).eval (point p))) 69888,
        ← Finset.sum_range_add_sum_Ico _ (by norm_num : 69888 ≤ 2 ^ 25),
        Finset.sum_eq_zero (s := Finset.Ico 69888 (2 ^ 25)) (fun x hx => by
          have hx' : ¬ x < 69888 := by have := (Finset.mem_Ico.1 hx).1; omega
          simp [Y, hx']), add_zero]
    rw [e1, e2]
    exact congrArg (fun c : Fin 69888 → BF64 => encN point c p) (funext fun x => dite_eq_left x.2)
  · have hreg : regs ≤ hTb + 26 * v + i := by clear * -; unfold regs hTb; omega
    have hGlt : hTb + 26 * v + i < hG := by clear * - hv hi; unfold hTb hG; omega
    rw [rdK_eq (ff6 _ hreg (Or.inl hGlt)), hW5 v hv i hi]
  · rw [ff6 x hx hGOut, hf5 x hx, hF4 x hx hGOut, zf2 x hx hGOut, wf1 x hx hTbOut]

/-! ### Stage 2: `prepProjIR_sem` -/

/-- Frobenius orbit `z_k = Fr^k(ζ)` (`k = 0..3`). -/
def frobOrb (ζ : E2) (k : ℕ) : E2 := frobE2^[k] ζ

/-- Lagrange denominator `d_k = (∏_{j<4, j≠k} (z_k + z_j))⁻¹`. -/
def lagDenom (ζ : E2) (k : ℕ) : E2 :=
  (∏ j ∈ Finset.range 4, if j = k then (1 : E2) else frobOrb ζ k + frobOrb ζ j)⁻¹

/-- Lagrange weight `w_{a,k} = Fr^k(θ_a) * d_k`. -/
def lagWeight (ζ : E2) (a k : ℕ) : E2 :=
  frobE2^[k] (thetaE2 a) * lagDenom ζ k

/-- Mask coefficient `mask[a][l] = τ(Z_l * θ_a) ∈ B32 ⊂ BF64`. -/
def maskCoeff (Z : ℕ → E2) (a l : ℕ) : BF64 :=
  tauE2 (Z l * thetaE2 a)

private theorem storeThetasIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hsz : hZ + 136 ≤ s.M.size) :
    (∀ a < 4, rdE2 (semXIR I storeThetasIR s).M (hZ + 128 + 2 * a) = thetaE2 a) ∧
    Inv (semXIR I storeThetasIR s).M ∧ (semXIR I storeThetasIR s).M.size = s.M.size ∧
    ∀ x, (regs ≤ x ∨ x = shMask) → (x < hZ + 128 ∨ hZ + 136 ≤ x) →
      rd (semXIR I storeThetasIR s).M x = rd s.M x := by
  have step : ∀ (a : ℕ) (st : St) (hMt : Inv st.M) (hszt : hZ + 136 ≤ st.M.size) (ha : a < 4),
      let st' := semXIR I (e2StoreConstIR (hZ + 128 + 2 * a) shA0) (semXIR I (setThetaIR shA0 a) st)
      rdE2 st'.M (hZ + 128 + 2 * a) = thetaE2 a ∧ Inv st'.M ∧ st'.M.size = st.M.size ∧
      ∀ x, (regs ≤ x ∨ x = shMask) → x ≠ hZ + 128 + 2 * a → x ≠ hZ + 128 + 2 * a + 1 → rd st'.M x = rd st.M x := by
    intro a st hMt hszt ha
    obtain ⟨t1, t2, _, t4, t5⟩ := setThetaIR_sem (d := shA0) (a := a) I st hMt (by decide) (by decide)
    generalize semXIR I (setThetaIR shA0 a) st = sb at t1 t2 t4 t5
    obtain ⟨u1, u2, _, u4, u5⟩ := e2StoreConstIR_sem (addr := hZ + 128 + 2 * a) (a := shA0) I sb t2
      (by clear * -; unfold regs hZ; omega) (by clear * - ha; unfold hZ; omega)
      (by rw [t4]; clear * - hszt ha; omega) (by decide) (by decide) (by decide) (by decide)
    refine ⟨u1.trans t1, u2, u4.trans t4, fun x hx h0 h1 => ?_⟩
    exact (u5 x (by clear * - hx; unfold cTmp regs shMask at *; omega)
      (by clear * - hx; unfold shP regs shMask at *; omega) h0 h1).trans
      (t5 x (by clear * - hx; unfold shA0 regs shMask at *; omega) (by clear * - hx; unfold shA0 regs shMask at *; omega))
  rw [storeThetasIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  obtain ⟨a0, m0, z0, f0⟩ := step 0 s hM hsz (by decide)
  generalize semXIR I (e2StoreConstIR (hZ + 128) shA0) (semXIR I (setThetaIR shA0 0) s) = s0 at a0 m0 z0 f0 ⊢
  obtain ⟨a1, m1, z1, f1⟩ := step 1 s0 m0 (by rw [z0]; exact hsz) (by decide)
  generalize semXIR I (e2StoreConstIR (hZ + 130) shA0) (semXIR I (setThetaIR shA0 1) s0) = s1 at a1 m1 z1 f1 ⊢
  obtain ⟨a2, m2, z2, f2⟩ := step 2 s1 m1 (by rw [z1, z0]; exact hsz) (by decide)
  generalize semXIR I (e2StoreConstIR (hZ + 132) shA0) (semXIR I (setThetaIR shA0 2) s1) = s2 at a2 m2 z2 f2 ⊢
  obtain ⟨a3, m3, z3, f3⟩ := step 3 s2 m2 (by rw [z2, z1, z0]; exact hsz) (by decide)
  refine ⟨fun a ha => ?_, m3, z3.trans (z2.trans (z1.trans z0)), fun x hx hOut => ?_⟩
  · have hfr : ∀ addr, hZ + 128 ≤ addr → addr + 1 < hZ + 136 →
        ∀ (M₁ M₂ : Mem), (∀ x, regs ≤ x → x = addr ∨ x = addr + 1 → rd M₁ x = rd M₂ x) →
        rdE2 M₁ addr = rdE2 M₂ addr := fun addr hlo _ M₁ M₂ h => by
      apply QuadraticAlgebra.ext
      · exact rdK_eq (h addr (by clear * - hlo; unfold regs hZ at *; omega) (Or.inl rfl))
      · exact rdK_eq (h (addr + 1) (by clear * - hlo; unfold regs hZ at *; omega) (Or.inr rfl))
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha' with rfl | rfl | rfl | rfl
    · refine (hfr (hZ + 128) (by omega) (by omega) _ s0.M fun x hx h => ?_).trans a0
      rw [f3 x (Or.inl hx) (by omega) (by omega), f2 x (Or.inl hx) (by omega) (by omega), f1 x (Or.inl hx) (by omega) (by omega)]
    · refine (hfr (hZ + 130) (by omega) (by omega) _ s1.M fun x hx h => ?_).trans a1
      rw [f3 x (Or.inl hx) (by omega) (by omega), f2 x (Or.inl hx) (by omega) (by omega)]
    · refine (hfr (hZ + 132) (by omega) (by omega) _ s2.M fun x hx h => ?_).trans a2
      rw [f3 x (Or.inl hx) (by omega) (by omega)]
    · exact a3
  · rw [f3 x hx (by omega) (by omega), f2 x hx (by omega) (by omega),
      f1 x hx (by omega) (by omega), f0 x hx (by omega) (by omega)]


private theorem rdE2_eq_of_rd {M₁ M₂ : Mem} {a₁ a₂ : ℕ}
    (h0 : rd M₁ a₁ = rd M₂ a₂) (h1 : rd M₁ (a₁ + 1) = rd M₂ (a₂ + 1)) :
    rdE2 M₁ a₁ = rdE2 M₂ a₂ := QuadraticAlgebra.ext (rdK_eq h0) (rdK_eq h1)

set_option maxHeartbeats 300000 in
set_option maxRecDepth 16000 in
private theorem prepZLoop_sem (I : Array Word) (s2b : St) (hM2b : Inv s2b.M) (ζ : E2)
    (hsz : hZ + 136 ≤ s2b.M.size) (hA2b : rdE2 s2b.M shA0 = ζ) (sz0 : rdE2 s2b.M hZ = ζ)
    (hMask2b : rd s2b.M shMask = toWord (2 ^ 32 - 1)) :
    let st := semXIR I (.loopK shBlkC shBlkN 3 prepZBody)
      (semXIR I (.blk [.const shBlk 1, .const shBlkN 3]) s2b)
    Inv st.M ∧ st.M.size = s2b.M.size ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ k ≤ 3, rdE2 st.M (hZ + 2 * k) = frobOrb ζ k) ∧
    (∀ x, regs ≤ x → (x < hZ ∨ hZ + 8 ≤ x) → rd st.M x = rd s2b.M x) := by
  dsimp only
  have hE2Eq := @rdE2_eq_of_rd
  -- Loop `prepZBody` 3 times (`k = 1, 2, 3`)
  let blkZ := XIR.blk [.const shBlk 1, .const shBlkN 3]
  have hM2c := inv_sem (P := blkZ) I (wf_blk_of (by decide)) hM2b
  have hz2c : (semXIR I blkZ s2b).M.size = s2b.M.size := size_sem ..
  have hr2c : rd (semXIR I blkZ s2b).M shBlk = toWord 1 ∧ rd (semXIR I blkZ s2b).M shBlkN = toWord 3 := by
    have hs := hM2b.1; simp only [blkZ, sem_blk, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shBlk regs at *; omega)]; rfl
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shBlkN regs at *; omega)]; rfl
  have hf2c : ∀ r, r ≠ shBlk → r ≠ shBlkN → rd (semXIR I blkZ s2b).M r = rd s2b.M r := fun r h1 h2 => by
    simp only [blkZ, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I blkZ s2b = s2c at hM2c hz2c hr2c hf2c ⊢
  let PZ : ℕ → St → Prop := fun j st =>
    Inv st.M ∧ st.M.size = s2b.M.size ∧ rd st.M shBlk = toWord (j + 1) ∧
    rdE2 st.M shA0 = frobOrb ζ j ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ k ≤ j, rdE2 st.M (hZ + 2 * k) = frobOrb ζ k) ∧
    (∀ x, regs ≤ x → (x < hZ ∨ hZ + 8 ≤ x) → rd st.M x = rd s2b.M x)
  have hPZ0 : PZ 0 ⟨entryK shBlkC shBlkN (toWord 3) s2c.M, s2c.o⟩ := by
    refine ⟨inv_entryK hM2c (by decide), (size_entryK ..).trans hz2c,
      (entryK_frame _ (by decide) (by decide)).trans hr2c.1, ?_,
      (entryK_frame _ (by decide) (by decide)).trans ((hf2c shMask (by decide) (by decide)).trans hMask2b),
      fun k hk => ?_, fun x hx _ => (entryK_frame _ (by clear * - hx; unfold shBlkC regs at *; omega)
        (by clear * - hx; unfold cTmp regs at *; omega)).trans
        (hf2c x (by clear * - hx; unfold shBlk regs at *; omega) (by clear * - hx; unfold shBlkN regs at *; omega))⟩
    · refine (hE2Eq ?_ ?_).trans hA2b
      · exact (entryK_frame _ (by decide) (by decide)).trans (hf2c shA0 (by decide) (by decide))
      · exact (entryK_frame _ (by decide) (by decide)).trans (hf2c (shA0 + 1) (by decide) (by decide))
    · obtain rfl : k = 0 := by omega
      refine (hE2Eq ?_ ?_).trans sz0
      · exact (entryK_frame _ (by decide) (by decide)).trans (hf2c hZ (by decide) (by decide))
      · exact (entryK_frame _ (by decide) (by decide)).trans (hf2c (hZ + 1) (by decide) (by decide))
  have hStepZ : ∀ j st, j < 3 → PZ j st → PZ (j + 1) (decS shBlkC (semXIR I prepZBody st)) := by
    intro j st hj ⟨hMj, hzj, hBlkj, hAj, hMskj, hZj, hFj⟩
    rw [prepZBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    obtain ⟨f1, hMa, _, hza, hfa⟩ := e2FrobIR_sem (d := shA0) (a := shA0) I st hMj (by decide) (by decide) (by decide) (by decide)
    rw [hAj] at f1
    have hza' : (semXIR I (e2FrobIR shA0 shA0) st).M.size = s2b.M.size := hza.trans hzj
    generalize semXIR I (e2FrobIR shA0 shA0) st = sa at f1 hMa hza' hfa ⊢
    let blkp := XIR.blk [.op .add shP shBlk shBlk, .const shT0 (toWord hZ), .op .add shP shP shT0]
    have hMb := inv_sem (P := blkp) I (wf_blk_of (by decide)) hMa
    have hzb : (semXIR I blkp sa).M.size = s2b.M.size := (size_sem ..).trans hza'
    have hpb : rd (semXIR I blkp sa).M shP = toWord (hZ + 2 * (j + 1)) := by
      have hs := hMa.1
      have hB : rd sa.M shBlk = toWord (j + 1) := (hfa shBlk (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlkj
      simp only [blkp, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
        rd_set_ne (by decide : shT0 ≠ shP),
        rd_set_self (by clear * - hs; unfold shP regs at *; omega), hB,
        rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
        toWord_add, toWord_add]
      exact congrArg toWord (by clear * -; ring)
    have hfb : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I blkp sa).M r = rd sa.M r := fun r h1 h2 => by
      simp only [blkp, sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I blkp sa = sb at hMb hzb hpb hfb ⊢
    obtain ⟨st1, fc, hMc⟩ := store_sem (p := shP) (v := shA0) (x := hZ + 2 * (j + 1)) I sb hMb (by decide) (by decide) hpb
      (by clear * -; unfold regs hZ; omega) (by clear * - hj; unfold hZ; omega) (by rw [hzb]; clear * - hsz hj; omega)
    have hzc : (semXIR I (.store shP shA0) sb).M.size = s2b.M.size := (size_sem ..).trans hzb
    generalize semXIR I (.store shP shA0) sb = sc at st1 fc hMc hzc ⊢
    have hMd := inv_sem (P := (.blk [.op .add shP shP cOne])) I (wf_blk_of (by decide)) hMc
    have hzd : (semXIR I (.blk [.op .add shP shP cOne]) sc).M.size = s2b.M.size := (size_sem ..).trans hzc
    have hpd : rd (semXIR I (.blk [.op .add shP shP cOne]) sc).M shP = toWord (hZ + 2 * (j + 1) + 1) := by
      have hs := hMc.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs; unfold shP regs at *; omega),
        fc shP (by clear * -; unfold shP hZ; omega) (by decide), hpb,
        show rd sc.M cOne = toWord 1 from hMc.2 0 (by decide)]
      exact toWord_add _ 1
    have hfd : ∀ r, r ≠ shP → rd (semXIR I (.blk [.op .add shP shP cOne]) sc).M r = rd sc.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    generalize semXIR I (.blk [.op .add shP shP cOne]) sc = sd at hMd hzd hpd hfd ⊢
    obtain ⟨st2, fe, hMe⟩ := store_sem (p := shP) (v := shA0 + 1) (x := hZ + 2 * (j + 1) + 1) I sd hMd (by decide) (by decide) hpd
      (by clear * -; unfold regs hZ; omega) (by clear * - hj; unfold hZ; omega) (by rw [hzd]; clear * - hsz hj; omega)
    have hze : (semXIR I (.store shP (shA0 + 1)) sd).M.size = s2b.M.size := (size_sem ..).trans hzd
    generalize semXIR I (.store shP (shA0 + 1)) sd = se at st2 fe hMe hze ⊢
    have hMf := inv_sem (P := (.blk [.op .add shBlk shBlk cOne])) I (wf_blk_of (by decide)) hMe
    have hzf : (semXIR I (.blk [.op .add shBlk shBlk cOne]) se).M.size = s2b.M.size := (size_sem ..).trans hze
    have hff : ∀ r, r ≠ shBlk → rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) se).M r = rd se.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    have hBlkf : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) se).M shBlk = toWord (j + 2) := by
      have hs := hMe.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs; unfold shBlk regs at *; omega),
        fe shBlk (by clear * -; unfold shBlk hZ; omega) (by decide), hfd shBlk (by decide),
        fc shBlk (by clear * -; unfold shBlk hZ; omega) (by decide), hfb shBlk (by decide) (by decide),
        hfa shBlk (by decide) (by decide) (by decide) (by decide) (by decide), hBlkj,
        show rd se.M cOne = toWord 1 from hMe.2 0 (by decide), toWord_add]
    generalize semXIR I (.blk [.op .add shBlk shBlk cOne]) se = sf at hMf hzf hff hBlkf ⊢
    have frCell : ∀ x, 16 ≤ x → x ≠ shC1 → x ≠ shN1 → x ≠ shA0 → x ≠ shA0 + 1 →
        x ≠ shP → x ≠ shT0 → x ≠ shBlk → x ≠ shBlkC →
        x ≠ hZ + 2 * (j + 1) → x ≠ hZ + 2 * (j + 1) + 1 →
        rd (decS shBlkC sf).M x = rd st.M x := fun x hx h1 h2 h3 h4 h5 h6 h7 h8 hx0 hx1 => by
      rw [rd_decS h8.symm, hff x h7, fe x hx1 (by clear * - hx; unfold cTmp; omega), hfd x h5,
        fc x hx0 (by clear * - hx; unfold cTmp; omega), hfb x h5 h6, hfa x hx h1 h2 h3 h4]
    refine ⟨inv_decS (c := shBlkC) (s := sf) hMf (by decide), (size_decS ..).trans hzf,
      (rd_decS (by decide) _).trans hBlkf, ?_, ?_, fun k hk => ?_, fun x hx hOut => ?_⟩
    · refine (hE2Eq ?_ ?_).trans (f1.trans (Function.iterate_succ_apply' frobE2 j ζ).symm)
      · rw [rd_decS (by decide), hff shA0 (by decide), fe shA0 (by clear * -; unfold shA0 hZ; omega) (by decide),
          hfd shA0 (by decide), fc shA0 (by clear * -; unfold shA0 hZ; omega) (by decide), hfb shA0 (by decide) (by decide)]
      · rw [rd_decS (by decide), hff (shA0 + 1) (by decide), fe (shA0 + 1) (by clear * -; unfold shA0 hZ; omega) (by decide),
          hfd (shA0 + 1) (by decide), fc (shA0 + 1) (by clear * -; unfold shA0 hZ; omega) (by decide),
          hfb (shA0 + 1) (by decide) (by decide)]
    · exact (frCell shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by clear * -; unfold shMask hZ; omega)
        (by clear * -; unfold shMask hZ; omega)).trans hMskj
    · by_cases hkj : k = j + 1
      · subst hkj
        refine (hE2Eq ?_ ?_).trans (f1.trans (Function.iterate_succ_apply' frobE2 j ζ).symm)
        · rw [rd_decS (by clear * -; unfold shBlkC hZ; omega), hff _ (by clear * -; unfold shBlk hZ; omega),
            fe _ (by omega) (by clear * -; unfold cTmp hZ; omega), hfd _ (by clear * -; unfold shP hZ; omega),
            st1, hfb shA0 (by decide) (by decide)]
        · rw [rd_decS (by clear * -; unfold shBlkC hZ; omega), hff _ (by clear * -; unfold shBlk hZ; omega),
            st2, hfd (shA0 + 1) (by decide), fc (shA0 + 1) (by clear * -; unfold shA0 hZ; omega) (by decide),
            hfb (shA0 + 1) (by decide) (by decide)]
      · refine (hE2Eq ?_ ?_).trans (hZj k (by omega))
        · exact frCell _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shC1 hZ; omega)
            (by clear * -; unfold shN1 hZ; omega) (by clear * -; unfold shA0 hZ; omega)
            (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shP hZ; omega)
            (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shBlk hZ; omega)
            (by clear * -; unfold shBlkC hZ; omega) (by omega) (by omega)
        · exact frCell _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shC1 hZ; omega)
            (by clear * -; unfold shN1 hZ; omega) (by clear * -; unfold shA0 hZ; omega)
            (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shP hZ; omega)
            (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shBlk hZ; omega)
            (by clear * -; unfold shBlkC hZ; omega) (by omega) (by omega)
    · exact (frCell x (by clear * - hx; unfold regs at *; omega) (by clear * - hx; unfold shC1 regs at *; omega)
        (by clear * - hx; unfold shN1 regs at *; omega) (by clear * - hx; unfold shA0 regs at *; omega)
        (by clear * - hx; unfold shA0 regs at *; omega) (by clear * - hx; unfold shP regs at *; omega)
        (by clear * - hx; unfold shT0 regs at *; omega) (by clear * - hx; unfold shBlk regs at *; omega)
        (by clear * - hx; unfold shBlkC regs at *; omega) (by clear * - hOut hj; omega)
        (by clear * - hOut hj; omega)).trans (hFj x hx hOut)
  have hZfin := loopK_run (K := 3) I prepZBody PZ s2c hM2c (by decide) (by decide) (by decide) hr2c.2
    (by norm_num) hPZ0 hStepZ
  have hL3 : (3 : Word) = toWord 3 := rfl
  rw [hL3] at *
  generalize semXIR I (.loopK shBlkC shBlkN (toWord 3) prepZBody) s2c = s3 at hZfin ⊢
  obtain ⟨hM3, hz3, _, _, hMask3, hZ3, hF3⟩ := hZfin
  exact ⟨hM3, hz3, hMask3, hZ3, hF3⟩

set_option maxHeartbeats 300000 in
set_option maxRecDepth 16000 in
private theorem prepDenomLoop_sem (I : Array Word) (s3 : St) (hM3 : Inv s3.M) (ζ : E2)
    (hsz : hZ + 136 ≤ s3.M.size) (hMask3 : rd s3.M shMask = toWord (2 ^ 32 - 1))
    (hZ3 : ∀ k < 4, rdE2 s3.M (hZ + 2 * k) = frobOrb ζ k) :
    let st := semXIR I (.loopK shBlkC shBlkN 4 prepDenomOuterBody)
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s3)
    Inv st.M ∧ st.M.size = s3.M.size ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ k < 4, rdE2 st.M (hZ + 8 + 2 * k) = lagDenom ζ k) ∧
    (∀ x, regs ≤ x → (x < hZ + 8 ∨ hZ + 16 ≤ x) → rd st.M x = rd s3.M x) := by
  dsimp only
  have hE2Eq := @rdE2_eq_of_rd
  -- 3. `prepDenomOuterBody` (`k = 0..3`, writes `[hZ + 8, hZ + 16)`)
  let blkD := XIR.blk [.const shBlk 0, .const shBlkN 4]
  have hM3a := inv_sem (P := blkD) I (wf_blk_of (by decide)) hM3
  have hz3a : (semXIR I blkD s3).M.size = s3.M.size := size_sem ..
  have hr3a : rd (semXIR I blkD s3).M shBlk = toWord 0 ∧ rd (semXIR I blkD s3).M shBlkN = toWord 4 := by
    have hs := hM3.1; simp only [blkD, sem_blk, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shBlk regs at *; omega)]; rfl
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shBlkN regs at *; omega)]; rfl
  have hf3a : ∀ r, r ≠ shBlk → r ≠ shBlkN → rd (semXIR I blkD s3).M r = rd s3.M r := fun r h1 h2 => by
    simp only [blkD, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I blkD s3 = s3a at hM3a hz3a hr3a hf3a ⊢
  let PD : ℕ → St → Prop := fun k st =>
    Inv st.M ∧ st.M.size = s3.M.size ∧ rd st.M shBlk = toWord k ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ j < k, rdE2 st.M (hZ + 8 + 2 * j) = lagDenom ζ j) ∧
    (∀ x, regs ≤ x → (x < hZ + 8 ∨ hZ + 16 ≤ x) → rd st.M x = rd s3.M x)
  have hPD0 : PD 0 ⟨entryK shBlkC shBlkN (toWord 4) s3a.M, s3a.o⟩ := by
    refine ⟨inv_entryK hM3a (by decide), (size_entryK ..).trans hz3a,
      (entryK_frame _ (by decide) (by decide)).trans hr3a.1,
      (entryK_frame _ (by decide) (by decide)).trans ((hf3a shMask (by decide) (by decide)).trans hMask3),
      fun _ hj => absurd hj (by omega),
      fun x hx _ => (entryK_frame _ (by clear * - hx; unfold shBlkC regs at *; omega)
        (by clear * - hx; unfold cTmp regs at *; omega)).trans
        (hf3a x (by clear * - hx; unfold shBlk regs at *; omega) (by clear * - hx; unfold shBlkN regs at *; omega))⟩
  have hStepD : ∀ k st, k < 4 → PD k st → PD (k + 1) (decS shBlkC (semXIR I prepDenomOuterBody st)) := by
    intro k st hk ⟨hMk, hzk, hBlkk, hMskk, hDk, hFk⟩
    rw [prepDenomOuterBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
      semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    have hZk : ∀ j < 4, rdE2 st.M (hZ + 2 * j) = frobOrb ζ j := fun j hj => by
      refine (hE2Eq ?_ ?_).trans (hZ3 j hj)
      · exact hFk _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))
      · exact hFk _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))
    let b1 := XIR.blk [.op .add shP shBlk shBlk, .const shT0 (toWord hZ), .op .add shP shP shT0]
    have hMa := inv_sem (P := b1) I (wf_blk_of (by decide)) hMk
    have hza : (semXIR I b1 st).M.size = s3.M.size := (size_sem ..).trans hzk
    have hpa : rd (semXIR I b1 st).M shP = toWord (hZ + 2 * k) := by
      have hs := hMk.1; simp only [b1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
        rd_set_ne (by decide : shT0 ≠ shP),
        rd_set_self (by clear * - hs; unfold shP regs at *; omega), hBlkk,
        rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
        toWord_add, toWord_add]
      exact congrArg toWord (by clear * -; ring)
    have hfa : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I b1 st).M r = rd st.M r := fun r h1 h2 => by
      simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I b1 st = sa at hMa hza hpa hfa ⊢
    obtain ⟨la, hMb, _, hzb, hfb⟩ := e2LoadRegIR_sem (d := shA0) (pReg := shP) (addr := hZ + 2 * k) I sa hMa
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by clear * -; unfold regs hZ; omega) (by clear * - hk; unfold hZ; omega) hpa
    have hAa : rdE2 sa.M (hZ + 2 * k) = frobOrb ζ k := by
      refine (hE2Eq ?_ ?_).trans (hZk k hk)
      · exact hfa _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega)
      · exact hfa _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega)
    rw [hAa] at la
    have hzb' : (semXIR I (e2LoadRegIR shA0 shP) sa).M.size = s3.M.size := hzb.trans hza
    generalize semXIR I (e2LoadRegIR shA0 shP) sa = sb at la hMb hzb' hfb ⊢
    let b2 := XIR.blk [.const shD0 1, .const (shD0 + 1) 0, .const shJ 0, .const shN1 4]
    have hMc := inv_sem (P := b2) I (wf_blk_of (by decide)) hMb
    have hzc : (semXIR I b2 sb).M.size = s3.M.size := (size_sem ..).trans hzb'
    have hrc : rdE2 (semXIR I b2 sb).M shD0 = 1 ∧ rd (semXIR I b2 sb).M shJ = toWord 0 ∧
        rd (semXIR I b2 sb).M shN1 = toWord 4 := by
      have hs := hMb.1; simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_, ?_⟩
      · apply QuadraticAlgebra.ext
        · change wK (rd _ shD0) = 1
          rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide),
            rd_set_self (by clear * - hs; unfold shD0 regs at *; omega)]; rfl
        · change wK (rd _ (shD0 + 1)) = 0
          rw [rd_set_ne (by decide), rd_set_ne (by decide),
            rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shD0 regs at *; omega)]; rfl
      · rw [rd_set_ne (by decide),
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shJ regs at *; omega)]; rfl
      · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shN1 regs at *; omega)]; rfl
    have hfc : ∀ r, r ≠ shD0 → r ≠ shD0 + 1 → r ≠ shJ → r ≠ shN1 → rd (semXIR I b2 sb).M r = rd sb.M r :=
      fun r h1 h2 h3 h4 => by
        simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
        rw [rd_set_ne h4.symm, rd_set_ne h3.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I b2 sb = sc at hMc hzc hrc hfc ⊢
    -- Inner loop `prepDenomInnerBody` 4 times (`j = 0..3`)
    let PDin : ℕ → St → Prop := fun j si =>
      Inv si.M ∧ si.M.size = s3.M.size ∧ rd si.M shBlk = toWord k ∧ rd si.M shJ = toWord j ∧
      rdE2 si.M shA0 = frobOrb ζ k ∧
      rdE2 si.M shD0 = (∏ i ∈ Finset.range j, if i = k then (1 : E2) else frobOrb ζ k + frobOrb ζ i) ∧
      rd si.M shMask = toWord (2 ^ 32 - 1) ∧
      ∀ x, regs ≤ x → rd si.M x = rd st.M x
    have frToC : ∀ r, r ≠ shP → r ≠ shT0 → r ≠ shT3 → r ≠ shA0 → r ≠ shA0 + 1 →
        r ≠ shD0 → r ≠ shD0 + 1 → r ≠ shJ → r ≠ shN1 → rd sc.M r = rd st.M r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        (hfc r h6 h7 h8 h9).trans ((hfb r h3 h4 h5).trans (hfa r h1 h2))
    have hPDin0 : PDin 0 ⟨entryK shC1 shN1 (toWord 4) sc.M, sc.o⟩ := by
      refine ⟨inv_entryK hMc (by decide), (size_entryK ..).trans hzc,
        (entryK_frame _ (by decide) (by decide)).trans
          ((frToC shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hBlkk),
        (entryK_frame _ (by decide) (by decide)).trans hrc.2.1, ?_, ?_,
        (entryK_frame _ (by decide) (by decide)).trans
          ((frToC shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hMskk),
        fun x hx => (entryK_frame _ (by clear * - hx; unfold shC1 regs at *; omega)
          (by clear * - hx; unfold cTmp regs at *; omega)).trans
          (frToC x (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega)
            (by clear * - hx; unfold shT3 regs at *; omega) (by clear * - hx; unfold shA0 regs at *; omega)
            (by clear * - hx; unfold shA0 regs at *; omega) (by clear * - hx; unfold shD0 regs at *; omega)
            (by clear * - hx; unfold shD0 regs at *; omega) (by clear * - hx; unfold shJ regs at *; omega)
            (by clear * - hx; unfold shN1 regs at *; omega))⟩
      · refine (hE2Eq ?_ ?_).trans la
        · exact (entryK_frame _ (by decide) (by decide)).trans (hfc shA0 (by decide) (by decide) (by decide) (by decide))
        · exact (entryK_frame _ (by decide) (by decide)).trans (hfc (shA0 + 1) (by decide) (by decide) (by decide) (by decide))
      · simp only [Finset.prod_range_zero]
        refine (hE2Eq ?_ ?_).trans hrc.1
        · exact entryK_frame _ (by decide) (by decide)
        · exact entryK_frame _ (by decide) (by decide)
    have hStepDin : ∀ j si, j < 4 → PDin j si → PDin (j + 1) (decS shC1 (semXIR I prepDenomInnerBody si)) := by
      intro j si hj ⟨hMj, hzj, hBlkj, hJj, hAj, hDj, hMskj, hFj⟩
      rw [prepDenomInnerBody, semXIR_seq, semXIR_seq]
      have hMx := inv_sem (P := (.blk [.op .xor shT0 shBlk shJ])) I (wf_blk_of (by decide)) hMj
      have hzx : (semXIR I (.blk [.op .xor shT0 shBlk shJ]) si).M.size = s3.M.size := (size_sem ..).trans hzj
      have htx : rd (semXIR I (.blk [.op .xor shT0 shBlk shJ]) si).M shT0 = toWord k ^^^ toWord j := by
        have hs := hMj.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by clear * - hs; unfold shT0 regs at *; omega), hBlkj, hJj]
      have hfx : ∀ r, r ≠ shT0 → rd (semXIR I (.blk [.op .xor shT0 shBlk shJ]) si).M r = rd si.M r := fun r hr => by
        simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
      generalize semXIR I (.blk [.op .xor shT0 shBlk shJ]) si = sx at hMx hzx htx hfx ⊢
      have hxor0 : (toWord k ^^^ toWord j = 0) ↔ j = k := by
        clear * - hk hj; interval_cases k <;> interval_cases j <;> decide
      -- Evaluate the `.ite` branch
      let iteIR := XIR.ite shT0
        (.seq (.blk [.op .add shP shJ shJ, .const shT1 (toWord hZ), .op .add shP shP shT1])
        (.seq (e2LoadRegIR shB0 shP)
        (.seq (e2AddIR shE0 shA0 shB0)
              (e2MulIR shD0 shD0 shE0)))) (.blk [])
      have hIte : Inv (semXIR I iteIR sx).M ∧ (semXIR I iteIR sx).M.size = s3.M.size ∧
          rd (semXIR I iteIR sx).M shBlk = toWord k ∧ rd (semXIR I iteIR sx).M shJ = toWord j ∧
          rdE2 (semXIR I iteIR sx).M shA0 = frobOrb ζ k ∧
          rdE2 (semXIR I iteIR sx).M shD0 =
            (∏ i ∈ Finset.range (j + 1), if i = k then (1 : E2) else frobOrb ζ k + frobOrb ζ i) ∧
          rd (semXIR I iteIR sx).M shMask = toWord (2 ^ 32 - 1) ∧
          ∀ x, regs ≤ x → rd (semXIR I iteIR sx).M x = rd st.M x := by
        rw [Finset.prod_range_succ]
        have hite_eq : semXIR I iteIR sx =
            if rd sx.M shT0 = 0 then semXIR I (.blk []) sx
            else semXIR I
              (.seq (.blk [.op .add shP shJ shJ, .const shT1 (toWord hZ), .op .add shP shP shT1])
              (.seq (e2LoadRegIR shB0 shP)
              (.seq (e2AddIR shE0 shA0 shB0)
                    (e2MulIR shD0 shD0 shE0)))) sx := rfl
        rw [hite_eq, htx]
        by_cases hjk : j = k
        · rw [ite_eq_left (hxor0.2 hjk), ite_eq_left hjk, mul_one]
          have hnil : semXIR I (.blk []) sx = sx := rfl
          rw [hnil]
          refine ⟨hMx, hzx, (hfx shBlk (by decide)).trans hBlkj, (hfx shJ (by decide)).trans hJj,
            (hE2Eq (hfx shA0 (by decide)) (hfx (shA0 + 1) (by decide))).trans hAj,
            (hE2Eq (hfx shD0 (by decide)) (hfx (shD0 + 1) (by decide))).trans hDj,
            (hfx shMask (by decide)).trans hMskj,
            fun x hx => (hfx x (by clear * - hx; unfold shT0 regs at *; omega)).trans (hFj x hx)⟩
        · rw [ite_eq_right (mt hxor0.1 hjk), ite_eq_right hjk, semXIR_seq, semXIR_seq, semXIR_seq]
          let bp := XIR.blk [.op .add shP shJ shJ, .const shT1 (toWord hZ), .op .add shP shP shT1]
          have hMp := inv_sem (P := bp) I (wf_blk_of (by decide)) hMx
          have hzp : (semXIR I bp sx).M.size = s3.M.size := (size_sem ..).trans hzx
          have hpp : rd (semXIR I bp sx).M shP = toWord (hZ + 2 * j) := by
            have hs := hMx.1
            have hJx : rd sx.M shJ = toWord j := (hfx shJ (by decide)).trans hJj
            simp only [bp, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
            rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
              rd_set_ne (by decide : shT1 ≠ shP),
              rd_set_self (by clear * - hs; unfold shP regs at *; omega), hJx,
              rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT1 regs at *; omega),
              toWord_add, toWord_add]
            exact congrArg toWord (by clear * -; ring)
          have hfp : ∀ r, r ≠ shP → r ≠ shT1 → rd (semXIR I bp sx).M r = rd sx.M r := fun r h1 h2 => by
            simp only [bp, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
          generalize semXIR I bp sx = sp at hMp hzp hpp hfp ⊢
          obtain ⟨lb, hMq, _, hzq, hfq⟩ := e2LoadRegIR_sem (d := shB0) (pReg := shP) (addr := hZ + 2 * j) I sp hMp
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by clear * -; unfold regs hZ; omega) (by clear * - hj; unfold hZ; omega) hpp
          have hZj_eq : rdE2 sp.M (hZ + 2 * j) = frobOrb ζ j := by
            refine (hE2Eq ?_ ?_).trans (hZk j hj)
            · rw [hfp _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT1 hZ; omega),
                hfx _ (by clear * -; unfold shT0 hZ; omega), hFj _ (by clear * -; unfold regs hZ; omega)]
            · rw [hfp _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT1 hZ; omega),
                hfx _ (by clear * -; unfold shT0 hZ; omega), hFj _ (by clear * -; unfold regs hZ; omega)]
          rw [hZj_eq] at lb
          have hzq' : (semXIR I (e2LoadRegIR shB0 shP) sp).M.size = s3.M.size := hzq.trans hzp
          generalize semXIR I (e2LoadRegIR shB0 shP) sp = sq at lb hMq hzq' hfq ⊢
          obtain ⟨ea, hMr, _, hzr, hfr⟩ := e2AddIR_sem (d := shE0) (a := shA0) (b := shB0) I sq hMq
            (by decide) (by decide) (by decide) (by decide)
          have hAq : rdE2 sq.M shA0 = frobOrb ζ k := by
            refine (hE2Eq ?_ ?_).trans hAj
            · rw [hfq shA0 (by decide) (by decide) (by decide), hfp shA0 (by decide) (by decide), hfx shA0 (by decide)]
            · rw [hfq (shA0 + 1) (by decide) (by decide) (by decide), hfp (shA0 + 1) (by decide) (by decide), hfx (shA0 + 1) (by decide)]
          rw [hAq, lb] at ea
          have hzr' : (semXIR I (e2AddIR shE0 shA0 shB0) sq).M.size = s3.M.size := hzr.trans hzq'
          generalize semXIR I (e2AddIR shE0 shA0 shB0) sq = sr at ea hMr hzr' hfr ⊢
          obtain ⟨em, hMs, _, hzs, hfs⟩ := e2MulIR_sem (d := shD0) (a := shD0) (b := shE0) I sr hMr
            (by decide) (by decide) (by decide) (by decide)
          have hDr : rdE2 sr.M shD0 = (∏ i ∈ Finset.range j, if i = k then (1 : E2) else frobOrb ζ k + frobOrb ζ i) := by
            refine (hE2Eq ?_ ?_).trans hDj
            · rw [hfr shD0 (by decide) (by decide), hfq shD0 (by decide) (by decide) (by decide),
                hfp shD0 (by decide) (by decide), hfx shD0 (by decide)]
            · rw [hfr (shD0 + 1) (by decide) (by decide), hfq (shD0 + 1) (by decide) (by decide) (by decide),
                hfp (shD0 + 1) (by decide) (by decide), hfx (shD0 + 1) (by decide)]
          rw [hDr, ea] at em
          have hzs' : (semXIR I (e2MulIR shD0 shD0 shE0) sr).M.size = s3.M.size := hzs.trans hzr'
          have frSub : ∀ r, 16 ≤ r → r ≠ shT0 → r ≠ shP → r ≠ shT1 → r ≠ shT3 →
              r ≠ shB0 → r ≠ shB0 + 1 → r ≠ shE0 → r ≠ shE0 + 1 → r ≠ shD0 → r ≠ shD0 + 1 →
              rd (semXIR I (e2MulIR shD0 shD0 shE0) sr).M r = rd si.M r :=
            fun r hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
              rw [hfs r hr h9 h10, hfr r h7 h8, hfq r h4 h5 h6, hfp r h2 h3, hfx r h1]
          generalize semXIR I (e2MulIR shD0 shD0 shE0) sr = sm at em hMs hzs' frSub ⊢
          refine ⟨hMs, hzs',
            (frSub shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlkj,
            (frSub shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJj,
            (hE2Eq
              (frSub shA0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide))
              (frSub (shA0 + 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide))).trans hAj,
            em,
            (frSub shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMskj,
            fun x hx => (frSub x (by clear * - hx; unfold regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega)
              (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shT1 regs at *; omega)
              (by clear * - hx; unfold shT3 regs at *; omega) (by clear * - hx; unfold shB0 regs at *; omega)
              (by clear * - hx; unfold shB0 regs at *; omega) (by clear * - hx; unfold shE0 regs at *; omega)
              (by clear * - hx; unfold shE0 regs at *; omega) (by clear * - hx; unfold shD0 regs at *; omega)
              (by clear * - hx; unfold shD0 regs at *; omega)).trans (hFj x hx)⟩
      change PDin (j + 1) (decS shC1 (semXIR I (.blk [.op .add shJ shJ cOne]) (semXIR I iteIR sx)))
      generalize semXIR I iteIR sx = sy at hIte ⊢
      obtain ⟨hMy, hzy, hBlky, hJy, hAy, hDy, hMsky, hFy⟩ := hIte
      have hMz := inv_sem (P := (.blk [.op .add shJ shJ cOne])) I (wf_blk_of (by decide)) hMy
      have hzz : (semXIR I (.blk [.op .add shJ shJ cOne]) sy).M.size = s3.M.size := (size_sem ..).trans hzy
      have hJz : rd (semXIR I (.blk [.op .add shJ shJ cOne]) sy).M shJ = toWord (j + 1) := by
        have hs := hMy.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by clear * - hs; unfold shJ regs at *; omega), hJy,
          show rd sy.M cOne = toWord 1 from hMy.2 0 (by decide)]
        exact toWord_add j 1
      have hfz : ∀ r, r ≠ shJ → rd (semXIR I (.blk [.op .add shJ shJ cOne]) sy).M r = rd sy.M r := fun r hr => by
        simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
      generalize semXIR I (.blk [.op .add shJ shJ cOne]) sy = sz at hMz hzz hJz hfz ⊢
      refine ⟨inv_decS (c := shC1) (s := sz) hMz (by decide), (size_decS ..).trans hzz,
        (rd_decS (by decide) _).trans ((hfz shBlk (by decide)).trans hBlky),
        (rd_decS (by decide) _).trans hJz,
        (hE2Eq ((rd_decS (by decide) _).trans (hfz shA0 (by decide)))
          ((rd_decS (by decide) _).trans (hfz (shA0 + 1) (by decide)))).trans hAy,
        (hE2Eq ((rd_decS (by decide) _).trans (hfz shD0 (by decide)))
          ((rd_decS (by decide) _).trans (hfz (shD0 + 1) (by decide)))).trans hDy,
        (rd_decS (by decide) _).trans ((hfz shMask (by decide)).trans hMsky),
        fun x hx => (rd_decS (by clear * - hx; unfold shC1 regs at *; omega) _).trans
          ((hfz x (by clear * - hx; unfold shJ regs at *; omega)).trans (hFy x hx))⟩
    have hDin := loopK_run (K := 4) I prepDenomInnerBody PDin sc hMc (by decide) (by decide) (by decide) hrc.2.2
      (by norm_num) hPDin0 hStepDin
    have hL4 : (4 : Word) = toWord 4 := rfl
    rw [hL4] at *
    generalize semXIR I (.loopK shC1 shN1 (toWord 4) prepDenomInnerBody) sc = sd at hDin ⊢
    obtain ⟨hMd, hzd, hBlkd, _, _, hDd, hMskd, hFd⟩ := hDin
    -- Invert `shD0`, store at `hZ + 8 + 2 * k`, `shBlk += 1`
    obtain ⟨ei, hMe, _, hze, hfe⟩ := e2InvIR_sem (d := shD0) (a := shD0) I sd hMd (by decide) (by decide) (by decide)
    rw [hDd] at ei
    have hze' : (semXIR I (e2InvIR shD0 shD0) sd).M.size = s3.M.size := hze.trans hzd
    generalize semXIR I (e2InvIR shD0 shD0) sd = se at ei hMe hze' hfe ⊢
    let b3 := XIR.blk [.op .add shP shBlk shBlk, .const shT0 (toWord (hZ + 8)), .op .add shP shP shT0]
    have hMf := inv_sem (P := b3) I (wf_blk_of (by decide)) hMe
    have hzf : (semXIR I b3 se).M.size = s3.M.size := (size_sem ..).trans hze'
    have hpf : rd (semXIR I b3 se).M shP = toWord (hZ + 8 + 2 * k) := by
      have hs := hMe.1
      have hBe : rd se.M shBlk = toWord k := (hfe shBlk (by decide) (by decide) (by decide)).trans hBlkd
      simp only [b3, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
        rd_set_ne (by decide : shT0 ≠ shP),
        rd_set_self (by clear * - hs; unfold shP regs at *; omega), hBe,
        rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
        toWord_add, toWord_add]
      exact congrArg toWord (by clear * -; ring)
    have hff : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I b3 se).M r = rd se.M r := fun r h1 h2 => by
      simp only [b3, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I b3 se = sf at hMf hzf hpf hff ⊢
    obtain ⟨st1, fg, hMg⟩ := store_sem (p := shP) (v := shD0) (x := hZ + 8 + 2 * k) I sf hMf (by decide) (by decide) hpf
      (by clear * -; unfold regs hZ; omega) (by clear * - hk; unfold hZ; omega) (by rw [hzf]; clear * - hsz hk; omega)
    have hzg : (semXIR I (.store shP shD0) sf).M.size = s3.M.size := (size_sem ..).trans hzf
    generalize semXIR I (.store shP shD0) sf = sg at st1 fg hMg hzg ⊢
    have hMh := inv_sem (P := (.blk [.op .add shP shP cOne])) I (wf_blk_of (by decide)) hMg
    have hzh : (semXIR I (.blk [.op .add shP shP cOne]) sg).M.size = s3.M.size := (size_sem ..).trans hzg
    have hph : rd (semXIR I (.blk [.op .add shP shP cOne]) sg).M shP = toWord (hZ + 8 + 2 * k + 1) := by
      have hs := hMg.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs; unfold shP regs at *; omega),
        fg shP (by clear * -; unfold shP hZ; omega) (by decide), hpf,
        show rd sg.M cOne = toWord 1 from hMg.2 0 (by decide)]
      exact toWord_add _ 1
    have hfh : ∀ r, r ≠ shP → rd (semXIR I (.blk [.op .add shP shP cOne]) sg).M r = rd sg.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    generalize semXIR I (.blk [.op .add shP shP cOne]) sg = sh at hMh hzh hph hfh ⊢
    obtain ⟨st2, fi, hMi⟩ := store_sem (p := shP) (v := shD0 + 1) (x := hZ + 8 + 2 * k + 1) I sh hMh (by decide) (by decide) hph
      (by clear * -; unfold regs hZ; omega) (by clear * - hk; unfold hZ; omega) (by rw [hzh]; clear * - hsz hk; omega)
    have hzi : (semXIR I (.store shP (shD0 + 1)) sh).M.size = s3.M.size := (size_sem ..).trans hzh
    generalize semXIR I (.store shP (shD0 + 1)) sh = si at st2 fi hMi hzi ⊢
    have hMj := inv_sem (P := (.blk [.op .add shBlk shBlk cOne])) I (wf_blk_of (by decide)) hMi
    have hzj : (semXIR I (.blk [.op .add shBlk shBlk cOne]) si).M.size = s3.M.size := (size_sem ..).trans hzi
    have hfj : ∀ r, r ≠ shBlk → rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) si).M r = rd si.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    have hBlkj : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) si).M shBlk = toWord (k + 1) := by
      have hs := hMi.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs; unfold shBlk regs at *; omega),
        fi shBlk (by clear * -; unfold shBlk hZ; omega) (by decide), hfh shBlk (by decide),
        fg shBlk (by clear * -; unfold shBlk hZ; omega) (by decide), hff shBlk (by decide) (by decide),
        hfe shBlk (by decide) (by decide) (by decide), hBlkd,
        show rd si.M cOne = toWord 1 from hMi.2 0 (by decide)]
      exact toWord_add k 1
    generalize semXIR I (.blk [.op .add shBlk shBlk cOne]) si = sj at hMj hzj hfj hBlkj ⊢
    have frCell : ∀ x, regs ≤ x → x ≠ hZ + 8 + 2 * k → x ≠ hZ + 8 + 2 * k + 1 →
        rd (decS shBlkC sj).M x = rd st.M x := fun x hx hx0 hx1 => by
      rw [rd_decS (by clear * - hx; unfold shBlkC regs at *; omega), hfj x (by clear * - hx; unfold shBlk regs at *; omega),
        fi x hx1 (by clear * - hx; unfold cTmp regs at *; omega), hfh x (by clear * - hx; unfold shP regs at *; omega),
        fg x hx0 (by clear * - hx; unfold cTmp regs at *; omega),
        hff x (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega),
        hfe x (by clear * - hx; unfold regs at *; omega) (by clear * - hx; unfold shD0 regs at *; omega)
          (by clear * - hx; unfold shD0 regs at *; omega), hFd x hx]
    refine ⟨inv_decS (c := shBlkC) (s := sj) hMj (by decide), (size_decS ..).trans hzj,
      (rd_decS (by decide) _).trans hBlkj,
      (rd_decS (by decide) _).trans ((hfj shMask (by decide)).trans
        ((fi shMask (by clear * -; unfold shMask hZ; omega) (by decide)).trans
          ((hfh shMask (by decide)).trans ((fg shMask (by clear * -; unfold shMask hZ; omega) (by decide)).trans
            ((hff shMask (by decide) (by decide)).trans ((hfe shMask (by decide) (by decide) (by decide)).trans hMskd)))))),
      fun j hj => ?_, fun x hx hOut => (frCell x hx (by clear * - hOut hk; omega) (by clear * - hOut hk; omega)).trans (hFk x hx hOut)⟩
    by_cases hjk : j = k
    · subst hjk
      refine (hE2Eq ?_ ?_).trans ei
      · rw [rd_decS (by clear * -; unfold shBlkC hZ; omega), hfj _ (by clear * -; unfold shBlk hZ; omega),
          fi _ (by omega) (by clear * -; unfold cTmp hZ; omega), hfh _ (by clear * -; unfold shP hZ; omega),
          st1, hff shD0 (by decide) (by decide)]
      · rw [rd_decS (by clear * -; unfold shBlkC hZ; omega), hfj _ (by clear * -; unfold shBlk hZ; omega),
          st2, hfh (shD0 + 1) (by decide), fg (shD0 + 1) (by clear * -; unfold shD0 hZ; omega) (by decide),
          hff (shD0 + 1) (by decide) (by decide)]
    · refine (hE2Eq ?_ ?_).trans (hDk j (by omega))
      · exact frCell _ (by clear * -; unfold regs hZ; omega) (by omega) (by omega)
      · exact frCell _ (by clear * -; unfold regs hZ; omega) (by omega) (by omega)
  have hDfin := loopK_run (K := 4) I prepDenomOuterBody PD s3a hM3a (by decide) (by decide) (by decide) hr3a.2
    (by norm_num) hPD0 hStepD
  have hL4 : (4 : Word) = toWord 4 := rfl
  rw [hL4] at *
  generalize semXIR I (.loopK shBlkC shBlkN (toWord 4) prepDenomOuterBody) s3a = s4 at hDfin ⊢
  obtain ⟨hM4, hz4, _, hMask4, hD4, hF4⟩ := hDfin
  exact ⟨hM4, hz4, hMask4, hD4, hF4⟩

set_option maxHeartbeats 300000 in
set_option maxRecDepth 16000 in
private theorem prepWeightsLoop_sem (I : Array Word) (s4 : St) (hM4 : Inv s4.M) (ζ : E2)
    (hsz : hZ + 136 ≤ s4.M.size) (hMask4 : rd s4.M shMask = toWord (2 ^ 32 - 1))
    (hTh4 : ∀ a < 4, rdE2 s4.M (hZ + 128 + 2 * a) = thetaE2 a)
    (hD4 : ∀ k < 4, rdE2 s4.M (hZ + 8 + 2 * k) = lagDenom ζ k) :
    let st := semXIR I (.loopK shBlkC shBlkN 4 prepWeightsOuterBody)
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s4)
    Inv st.M ∧ st.M.size = s4.M.size ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ a < 4, ∀ k < 4, rdE2 st.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k) ∧
    (∀ x, regs ≤ x → (x < hZ + 16 ∨ hZ + 48 ≤ x) → rd st.M x = rd s4.M x) := by
  dsimp only
  have hE2Eq := @rdE2_eq_of_rd
  have hL4 : (4 : Word) = toWord 4 := rfl
  -- 4. `prepWeightsOuterBody` (`a = 0..3, k = 0..3`, writes `[hZ + 16, hZ + 48)`)
  let blkW := XIR.blk [.const shBlk 0, .const shBlkN 4]
  have hM4a := inv_sem (P := blkW) I (wf_blk_of (by decide)) hM4
  have hz4a : (semXIR I blkW s4).M.size = s4.M.size := size_sem ..
  have hr4a : rd (semXIR I blkW s4).M shBlk = toWord 0 ∧ rd (semXIR I blkW s4).M shBlkN = toWord 4 := by
    have hs := hM4.1; simp only [blkW, sem_blk, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shBlk regs at *; omega)]; rfl
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shBlkN regs at *; omega)]; rfl
  have hf4a : ∀ r, r ≠ shBlk → r ≠ shBlkN → rd (semXIR I blkW s4).M r = rd s4.M r := fun r h1 h2 => by
    simp only [blkW, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I blkW s4 = s4a at hM4a hz4a hr4a hf4a ⊢
  let PW : ℕ → St → Prop := fun a st =>
    Inv st.M ∧ st.M.size = s4.M.size ∧ rd st.M shBlk = toWord a ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ a' < a, ∀ k < 4, rdE2 st.M (hZ + 16 + 8 * a' + 2 * k) = lagWeight ζ a' k) ∧
    (∀ x, regs ≤ x → (x < hZ + 16 ∨ hZ + 48 ≤ x) → rd st.M x = rd s4.M x)
  have hPW0 : PW 0 ⟨entryK shBlkC shBlkN (toWord 4) s4a.M, s4a.o⟩ := by
    refine ⟨inv_entryK hM4a (by decide), (size_entryK ..).trans hz4a,
      (entryK_frame _ (by decide) (by decide)).trans hr4a.1,
      (entryK_frame _ (by decide) (by decide)).trans ((hf4a shMask (by decide) (by decide)).trans hMask4),
      fun _ ha => absurd ha (by omega),
      fun x hx _ => (entryK_frame _ (by clear * - hx; unfold shBlkC regs at *; omega)
        (by clear * - hx; unfold cTmp regs at *; omega)).trans
        (hf4a x (by clear * - hx; unfold shBlk regs at *; omega) (by clear * - hx; unfold shBlkN regs at *; omega))⟩
  have hStepW : ∀ a st, a < 4 → PW a st → PW (a + 1) (decS shBlkC (semXIR I prepWeightsOuterBody st)) := by
    intro a st ha ⟨hMa0, hza0, hBlka0, hMska0, hWa0, hFa0⟩
    rw [prepWeightsOuterBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    let bw1 := XIR.blk [.op .add shP shBlk shBlk, .const shT0 (toWord (hZ + 128)), .op .add shP shP shT0]
    have hMa := inv_sem (P := bw1) I (wf_blk_of (by decide)) hMa0
    have hza : (semXIR I bw1 st).M.size = s4.M.size := (size_sem ..).trans hza0
    have hpa : rd (semXIR I bw1 st).M shP = toWord (hZ + 128 + 2 * a) := by
      have hs := hMa0.1; simp only [bw1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
        rd_set_ne (by decide : shT0 ≠ shP),
        rd_set_self (by clear * - hs; unfold shP regs at *; omega), hBlka0,
        rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
        toWord_add, toWord_add]
      exact congrArg toWord (by clear * -; ring)
    have hfa : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I bw1 st).M r = rd st.M r := fun r h1 h2 => by
      simp only [bw1, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I bw1 st = sa at hMa hza hpa hfa ⊢
    obtain ⟨la, hMb, _, hzb, hfb⟩ := e2LoadRegIR_sem (d := shA0) (pReg := shP) (addr := hZ + 128 + 2 * a) I sa hMa
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by clear * -; unfold regs hZ; omega) (by clear * - ha; unfold hZ; omega) hpa
    have hTha : rdE2 sa.M (hZ + 128 + 2 * a) = thetaE2 a := by
      refine (hE2Eq ?_ ?_).trans (hTh4 a ha)
      · rw [hfa _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega),
          hFa0 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
      · rw [hfa _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega),
          hFa0 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
    rw [hTha] at la
    have hzb' : (semXIR I (e2LoadRegIR shA0 shP) sa).M.size = s4.M.size := hzb.trans hza
    generalize semXIR I (e2LoadRegIR shA0 shP) sa = sb at la hMb hzb' hfb ⊢
    let bw2 := XIR.blk [.const shJ 0, .const shU1 4]
    have hMc := inv_sem (P := bw2) I (wf_blk_of (by decide)) hMb
    have hzc : (semXIR I bw2 sb).M.size = s4.M.size := (size_sem ..).trans hzb'
    have hrc : rd (semXIR I bw2 sb).M shJ = toWord 0 ∧ rd (semXIR I bw2 sb).M shU1 = toWord 4 := by
      have hs := hMb.1; simp only [bw2, sem_blk, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_⟩
      · rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shJ regs at *; omega)]; rfl
      · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shU1 regs at *; omega)]; rfl
    have hfc : ∀ r, r ≠ shJ → r ≠ shU1 → rd (semXIR I bw2 sb).M r = rd sb.M r := fun r h1 h2 => by
      simp only [bw2, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I bw2 sb = sc at hMc hzc hrc hfc ⊢
    let PWin : ℕ → St → Prop := fun k si =>
      Inv si.M ∧ si.M.size = s4.M.size ∧ rd si.M shBlk = toWord a ∧ rd si.M shJ = toWord k ∧
      rdE2 si.M shA0 = frobE2^[k] (thetaE2 a) ∧ rd si.M shMask = toWord (2 ^ 32 - 1) ∧
      (∀ k' < k, rdE2 si.M (hZ + 16 + 8 * a + 2 * k') = lagWeight ζ a k') ∧
      ∀ x, regs ≤ x → (x < hZ + 16 + 8 * a ∨ hZ + 16 + 8 * a + 8 ≤ x) → rd si.M x = rd st.M x
    have frC : ∀ r, r ≠ shP → r ≠ shT0 → r ≠ shT3 → r ≠ shA0 → r ≠ shA0 + 1 → r ≠ shJ → r ≠ shU1 →
        rd sc.M r = rd st.M r := fun r h1 h2 h3 h4 h5 h6 h7 => (hfc r h6 h7).trans ((hfb r h3 h4 h5).trans (hfa r h1 h2))
    have hPWin0 : PWin 0 ⟨entryK shU0 shU1 (toWord 4) sc.M, sc.o⟩ := by
      refine ⟨inv_entryK hMc (by decide), (size_entryK ..).trans hzc,
        (entryK_frame _ (by decide) (by decide)).trans
          ((frC shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlka0),
        (entryK_frame _ (by decide) (by decide)).trans hrc.1, ?_,
        (entryK_frame _ (by decide) (by decide)).trans
          ((frC shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMska0),
        fun _ hk => absurd hk (by omega),
        fun x hx _ => (entryK_frame _ (by clear * - hx; unfold shU0 regs at *; omega)
          (by clear * - hx; unfold cTmp regs at *; omega)).trans
          (frC x (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega)
            (by clear * - hx; unfold shT3 regs at *; omega) (by clear * - hx; unfold shA0 regs at *; omega)
            (by clear * - hx; unfold shA0 regs at *; omega) (by clear * - hx; unfold shJ regs at *; omega)
            (by clear * - hx; unfold shU1 regs at *; omega))⟩
      · refine (hE2Eq ?_ ?_).trans la
        · exact (entryK_frame _ (by decide) (by decide)).trans (hfc shA0 (by decide) (by decide))
        · exact (entryK_frame _ (by decide) (by decide)).trans (hfc (shA0 + 1) (by decide) (by decide))
    have hStepWin : ∀ k si, k < 4 → PWin k si → PWin (k + 1) (decS shU0 (semXIR I prepWeightsInnerBody si)) := by
      intro k si hk ⟨hMk, hzk, hBlkk, hJk, hAk, hMskk, hWk, hFk⟩
      rw [prepWeightsInnerBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
        semXIR_seq, semXIR_seq, semXIR_seq]
      let b1 := XIR.blk [.op .add shP shJ shJ, .const shT0 (toWord (hZ + 8)), .op .add shP shP shT0]
      have hM1' := inv_sem (P := b1) I (wf_blk_of (by decide)) hMk
      have hz1' : (semXIR I b1 si).M.size = s4.M.size := (size_sem ..).trans hzk
      have hp1' : rd (semXIR I b1 si).M shP = toWord (hZ + 8 + 2 * k) := by
        have hs := hMk.1; simp only [b1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
          rd_set_ne (by decide : shT0 ≠ shP),
          rd_set_self (by clear * - hs; unfold shP regs at *; omega), hJk,
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
          toWord_add, toWord_add]
        exact congrArg toWord (by clear * -; ring)
      have hf1' : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I b1 si).M r = rd si.M r := fun r h1 h2 => by
        simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
      generalize semXIR I b1 si = s1' at hM1' hz1' hp1' hf1' ⊢
      obtain ⟨lb, hM2', _, hz2', hf2'⟩ := e2LoadRegIR_sem (d := shB0) (pReg := shP) (addr := hZ + 8 + 2 * k) I s1' hM1'
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by clear * -; unfold regs hZ; omega) (by clear * - hk; unfold hZ; omega) hp1'
      have hDk_eq : rdE2 s1'.M (hZ + 8 + 2 * k) = lagDenom ζ k := by
        refine (hE2Eq ?_ ?_).trans (hD4 k hk)
        · rw [hf1' _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega),
            hFk _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
            hFa0 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
        · rw [hf1' _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega),
            hFk _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
            hFa0 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
      rw [hDk_eq] at lb
      have hz2'' : (semXIR I (e2LoadRegIR shB0 shP) s1').M.size = s4.M.size := hz2'.trans hz1'
      generalize semXIR I (e2LoadRegIR shB0 shP) s1' = s2' at lb hM2' hz2'' hf2' ⊢
      obtain ⟨em, hM3', _, hz3', hf3'⟩ := e2MulIR_sem (d := shD0) (a := shA0) (b := shB0) I s2' hM2'
        (by decide) (by decide) (by decide) (by decide)
      have hAs2 : rdE2 s2'.M shA0 = frobE2^[k] (thetaE2 a) := by
        refine (hE2Eq ?_ ?_).trans hAk
        · rw [hf2' shA0 (by decide) (by decide) (by decide), hf1' shA0 (by decide) (by decide)]
        · rw [hf2' (shA0 + 1) (by decide) (by decide) (by decide), hf1' (shA0 + 1) (by decide) (by decide)]
      rw [hAs2, lb] at em
      have hz3'' : (semXIR I (e2MulIR shD0 shA0 shB0) s2').M.size = s4.M.size := hz3'.trans hz2''
      generalize semXIR I (e2MulIR shD0 shA0 shB0) s2' = s3' at em hM3' hz3'' hf3' ⊢
      let b4 := XIR.blk [.const shT0 8, .op .mul shQ shBlk shT0, .op .add shT1 shJ shJ, .op .add shQ shQ shT1,
        .const shT0 (toWord (hZ + 16)), .op .add shQ shQ shT0]
      have hM4' := inv_sem (P := b4) I (wf_blk_of (by decide)) hM3'
      have hz4' : (semXIR I b4 s3').M.size = s4.M.size := (size_sem ..).trans hz3''
      have hq4' : rd (semXIR I b4 s3').M shQ = toWord (hZ + 16 + 8 * a + 2 * k) := by
        have hs := hM3'.1
        have hB3 : rd s3'.M shBlk = toWord a := by
          rw [hf3' shBlk (by decide) (by decide) (by decide), hf2' shBlk (by decide) (by decide) (by decide),
            hf1' shBlk (by decide) (by decide), hBlkk]
        have hJ3 : rd s3'.M shJ = toWord k := by
          rw [hf3' shJ (by decide) (by decide) (by decide), hf2' shJ (by decide) (by decide) (by decide),
            hf1' shJ (by decide) (by decide), hJk]
        have hMa_1 : rd (s3'.M.setIfInBounds shT0 8) shT0 = 8 := rd_set_self (by clear * - hs; unfold shT0 regs at *; omega)
        have hMa_b : rd (s3'.M.setIfInBounds shT0 8) shBlk = toWord a := by rw [rd_set_ne (by decide), hB3]
        have hMa_j : rd (s3'.M.setIfInBounds shT0 8) shJ = toWord k := by rw [rd_set_ne (by decide), hJ3]
        simp only [b4, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shQ regs at *; omega),
          rd_set_ne (by decide : shT0 ≠ shQ),
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shQ regs at *; omega),
          rd_set_ne (by decide : shT1 ≠ shQ),
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shQ regs at *; omega),
          hMa_b, hMa_1,
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT1 regs at *; omega),
          rd_set_ne (by decide : shQ ≠ shJ), hMa_j,
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
          show (8 : Word) = toWord 8 from rfl, toWord_mul', toWord_add, toWord_add, toWord_add]
        exact congrArg toWord (by clear * -; ring)
      have hf4' : ∀ r, r ≠ shT0 → r ≠ shT1 → r ≠ shQ → rd (semXIR I b4 s3').M r = rd s3'.M r := fun r h1 h2 h3 => by
        simp only [b4, sem_blk, runPrims, List.foldl, Prim.run]
        rw [rd_set_ne h3.symm, rd_set_ne h1.symm, rd_set_ne h3.symm, rd_set_ne h2.symm, rd_set_ne h3.symm, rd_set_ne h1.symm]
      generalize semXIR I b4 s3' = s4' at hM4' hz4' hq4' hf4' ⊢
      obtain ⟨st1, f5', hM5'⟩ := store_sem (p := shQ) (v := shD0) (x := hZ + 16 + 8 * a + 2 * k) I s4' hM4' (by decide) (by decide) hq4'
        (by clear * -; unfold regs hZ; omega) (by clear * - ha hk; unfold hZ; omega) (by rw [hz4']; clear * - hsz ha hk; omega)
      have hz5' : (semXIR I (.store shQ shD0) s4').M.size = s4.M.size := (size_sem ..).trans hz4'
      generalize semXIR I (.store shQ shD0) s4' = s5' at st1 f5' hM5' hz5' ⊢
      have hM6' := inv_sem (P := (.blk [.op .add shQ shQ cOne])) I (wf_blk_of (by decide)) hM5'
      have hz6' : (semXIR I (.blk [.op .add shQ shQ cOne]) s5').M.size = s4.M.size := (size_sem ..).trans hz5'
      have hq6' : rd (semXIR I (.blk [.op .add shQ shQ cOne]) s5').M shQ = toWord (hZ + 16 + 8 * a + 2 * k + 1) := by
        have hs := hM5'.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by clear * - hs; unfold shQ regs at *; omega),
          f5' shQ (by clear * -; unfold shQ hZ; omega) (by decide), hq4',
          show rd s5'.M cOne = toWord 1 from hM5'.2 0 (by decide)]
        exact toWord_add _ 1
      have hf6' : ∀ r, r ≠ shQ → rd (semXIR I (.blk [.op .add shQ shQ cOne]) s5').M r = rd s5'.M r := fun r hr => by
        simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
      generalize semXIR I (.blk [.op .add shQ shQ cOne]) s5' = s6' at hM6' hz6' hq6' hf6' ⊢
      obtain ⟨st2, f7', hM7'⟩ := store_sem (p := shQ) (v := shD0 + 1) (x := hZ + 16 + 8 * a + 2 * k + 1) I s6' hM6' (by decide) (by decide) hq6'
        (by clear * -; unfold regs hZ; omega) (by clear * - ha hk; unfold hZ; omega) (by rw [hz6']; clear * - hsz ha hk; omega)
      have hz7' : (semXIR I (.store shQ (shD0 + 1)) s6').M.size = s4.M.size := (size_sem ..).trans hz6'
      generalize semXIR I (.store shQ (shD0 + 1)) s6' = s7' at st2 f7' hM7' hz7' ⊢
      obtain ⟨ef, hM8', _, hz8', hf8'⟩ := e2FrobIR_sem (d := shA0) (a := shA0) I s7' hM7' (by decide) (by decide) (by decide) (by decide)
      have hAs7 : rdE2 s7'.M shA0 = frobE2^[k] (thetaE2 a) := by
        refine (hE2Eq ?_ ?_).trans hAs2
        · rw [f7' shA0 (by clear * -; unfold shA0 hZ; omega) (by decide), hf6' shA0 (by decide),
            f5' shA0 (by clear * -; unfold shA0 hZ; omega) (by decide), hf4' shA0 (by decide) (by decide) (by decide),
            hf3' shA0 (by decide) (by decide) (by decide)]
        · rw [f7' (shA0 + 1) (by clear * -; unfold shA0 hZ; omega) (by decide), hf6' (shA0 + 1) (by decide),
            f5' (shA0 + 1) (by clear * -; unfold shA0 hZ; omega) (by decide), hf4' (shA0 + 1) (by decide) (by decide) (by decide),
            hf3' (shA0 + 1) (by decide) (by decide) (by decide)]
      rw [hAs7] at ef
      have hz8'' : (semXIR I (e2FrobIR shA0 shA0) s7').M.size = s4.M.size := hz8'.trans hz7'
      generalize semXIR I (e2FrobIR shA0 shA0) s7' = s8' at ef hM8' hz8'' hf8' ⊢
      have hM9' := inv_sem (P := (.blk [.op .add shJ shJ cOne])) I (wf_blk_of (by decide)) hM8'
      have hz9' : (semXIR I (.blk [.op .add shJ shJ cOne]) s8').M.size = s4.M.size := (size_sem ..).trans hz8''
      have hf9' : ∀ r, r ≠ shJ → rd (semXIR I (.blk [.op .add shJ shJ cOne]) s8').M r = rd s8'.M r := fun r hr => by
        simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
      have frWin : ∀ r, 16 ≤ r → r ≠ shP → r ≠ shT0 → r ≠ shT1 → r ≠ shT3 → r ≠ shQ →
          r ≠ shB0 → r ≠ shB0 + 1 → r ≠ shD0 → r ≠ shD0 + 1 → r ≠ shC1 → r ≠ shN1 →
          r ≠ shA0 → r ≠ shA0 + 1 → r ≠ shJ → r ≠ shU0 →
          r ≠ hZ + 16 + 8 * a + 2 * k → r ≠ hZ + 16 + 8 * a + 2 * k + 1 →
          rd (decS shU0 (semXIR I (.blk [.op .add shJ shJ cOne]) s8')).M r = rd si.M r :=
        fun r hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hx0 hx1 => by
          rw [rd_decS h15.symm, hf9' r h14, hf8' r hr h10 h11 h12 h13,
            f7' r hx1 (by clear * - hr; unfold cTmp; omega), hf6' r h5,
            f5' r hx0 (by clear * - hr; unfold cTmp; omega), hf4' r h2 h3 h5,
            hf3' r hr h8 h9, hf2' r h4 h6 h7, hf1' r h1 h2]
      have hJ9' : rd (semXIR I (.blk [.op .add shJ shJ cOne]) s8').M shJ = toWord (k + 1) := by
        have hs := hM8'.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by clear * - hs; unfold shJ regs at *; omega),
          hf8' shJ (by decide) (by decide) (by decide) (by decide) (by decide),
          f7' shJ (by clear * -; unfold shJ hZ; omega) (by decide), hf6' shJ (by decide),
          f5' shJ (by clear * -; unfold shJ hZ; omega) (by decide), hf4' shJ (by decide) (by decide) (by decide),
          hf3' shJ (by decide) (by decide) (by decide), hf2' shJ (by decide) (by decide) (by decide),
          hf1' shJ (by decide) (by decide), hJk, show rd s8'.M cOne = toWord 1 from hM8'.2 0 (by decide)]
        exact toWord_add k 1
      generalize semXIR I (.blk [.op .add shJ shJ cOne]) s8' = s9' at hM9' hz9' hf9' frWin hJ9' ⊢
      refine ⟨inv_decS (c := shU0) (s := s9') hM9' (by decide), (size_decS ..).trans hz9',
        (frWin shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by clear * -; unfold shBlk hZ; omega)
          (by clear * -; unfold shBlk hZ; omega)).trans hBlkk,
        (rd_decS (by decide) _).trans hJ9',
        (hE2Eq ((rd_decS (by decide) _).trans (hf9' shA0 (by decide)))
          ((rd_decS (by decide) _).trans (hf9' (shA0 + 1) (by decide)))).trans
          (ef.trans (Function.iterate_succ_apply' frobE2 k (thetaE2 a)).symm),
        (frWin shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by clear * -; unfold shMask hZ; omega)
          (by clear * -; unfold shMask hZ; omega)).trans hMskk,
        fun k' hk' => ?_, fun x hx hOut => ?_⟩
      · by_cases hkk : k' = k
        · subst hkk
          refine (hE2Eq ?_ ?_).trans em
          · rw [rd_decS (by clear * -; unfold shU0 hZ; omega), hf9' _ (by clear * -; unfold shJ hZ; omega),
              hf8' _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shC1 hZ; omega)
                (by clear * -; unfold shN1 hZ; omega) (by clear * -; unfold shA0 hZ; omega)
                (by clear * -; unfold shA0 hZ; omega),
              f7' _ (by omega) (by clear * -; unfold cTmp hZ; omega), hf6' _ (by clear * -; unfold shQ hZ; omega),
              st1, hf4' shD0 (by decide) (by decide) (by decide)]
          · rw [rd_decS (by clear * -; unfold shU0 hZ; omega), hf9' _ (by clear * -; unfold shJ hZ; omega),
              hf8' _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shC1 hZ; omega)
                (by clear * -; unfold shN1 hZ; omega) (by clear * -; unfold shA0 hZ; omega)
                (by clear * -; unfold shA0 hZ; omega),
              st2, hf6' (shD0 + 1) (by decide), f5' (shD0 + 1) (by clear * -; unfold shD0 hZ; omega) (by decide),
              hf4' (shD0 + 1) (by decide) (by decide) (by decide)]
        · refine (hE2Eq ?_ ?_).trans (hWk k' (by omega))
          · exact frWin _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shP hZ; omega)
              (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shT1 hZ; omega)
              (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shQ hZ; omega)
              (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega)
              (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega)
              (by clear * -; unfold shC1 hZ; omega) (by clear * -; unfold shN1 hZ; omega)
              (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)
              (by clear * -; unfold shJ hZ; omega) (by clear * -; unfold shU0 hZ; omega) (by omega) (by omega)
          · exact frWin _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shP hZ; omega)
              (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shT1 hZ; omega)
              (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shQ hZ; omega)
              (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega)
              (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega)
              (by clear * -; unfold shC1 hZ; omega) (by clear * -; unfold shN1 hZ; omega)
              (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)
              (by clear * -; unfold shJ hZ; omega) (by clear * -; unfold shU0 hZ; omega) (by omega) (by omega)
      · exact (frWin x (by clear * - hx; unfold regs at *; omega) (by clear * - hx; unfold shP regs at *; omega)
          (by clear * - hx; unfold shT0 regs at *; omega) (by clear * - hx; unfold shT1 regs at *; omega)
          (by clear * - hx; unfold shT3 regs at *; omega) (by clear * - hx; unfold shQ regs at *; omega)
          (by clear * - hx; unfold shB0 regs at *; omega) (by clear * - hx; unfold shB0 regs at *; omega)
          (by clear * - hx; unfold shD0 regs at *; omega) (by clear * - hx; unfold shD0 regs at *; omega)
          (by clear * - hx; unfold shC1 regs at *; omega) (by clear * - hx; unfold shN1 regs at *; omega)
          (by clear * - hx; unfold shA0 regs at *; omega) (by clear * - hx; unfold shA0 regs at *; omega)
          (by clear * - hx; unfold shJ regs at *; omega) (by clear * - hx; unfold shU0 regs at *; omega)
          (by clear * - hOut hk; omega) (by clear * - hOut hk; omega)).trans (hFk x hx hOut)
    have hWin := loopK_run (K := 4) I prepWeightsInnerBody PWin sc hMc (by decide) (by decide) (by decide) hrc.2
      (by norm_num) hPWin0 hStepWin
    rw [hL4] at *
    generalize semXIR I (.loopK shU0 shU1 (toWord 4) prepWeightsInnerBody) sc = sd at hWin ⊢
    obtain ⟨hMd, hzd, hBlkd, _, _, hMskd, hWd, hFd⟩ := hWin
    have hMe := inv_sem (P := (.blk [.op .add shBlk shBlk cOne])) I (wf_blk_of (by decide)) hMd
    have hze : (semXIR I (.blk [.op .add shBlk shBlk cOne]) sd).M.size = s4.M.size := (size_sem ..).trans hzd
    have hfe : ∀ r, r ≠ shBlk → rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) sd).M r = rd sd.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    have hBlke : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) sd).M shBlk = toWord (a + 1) := by
      have hs := hMd.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs; unfold shBlk regs at *; omega), hBlkd,
        show rd sd.M cOne = toWord 1 from hMd.2 0 (by decide)]
      exact toWord_add a 1
    generalize semXIR I (.blk [.op .add shBlk shBlk cOne]) sd = se at hMe hze hfe hBlke ⊢
    refine ⟨inv_decS (c := shBlkC) (s := se) hMe (by decide), (size_decS ..).trans hze,
      (rd_decS (by decide) _).trans hBlke, (rd_decS (by decide) _).trans ((hfe shMask (by decide)).trans hMskd),
      fun a' ha' k hk => ?_, fun x hx hOut => (rd_decS (by clear * - hx; unfold shBlkC regs at *; omega) _).trans
        ((hfe x (by clear * - hx; unfold shBlk regs at *; omega)).trans
          ((hFd x hx (by clear * - hOut ha; omega)).trans (hFa0 x hx hOut)))⟩
    by_cases haa : a' = a
    · subst haa
      refine (hE2Eq ?_ ?_).trans (hWd k hk)
      · exact (rd_decS (by clear * -; unfold shBlkC hZ; omega) _).trans (hfe _ (by clear * -; unfold shBlk hZ; omega))
      · exact (rd_decS (by clear * -; unfold shBlkC hZ; omega) _).trans (hfe _ (by clear * -; unfold shBlk hZ; omega))
    · refine (hE2Eq ?_ ?_).trans (hWa0 a' (by omega) k hk)
      · exact (rd_decS (by clear * -; unfold shBlkC hZ; omega) _).trans
          ((hfe _ (by clear * -; unfold shBlk hZ; omega)).trans (hFd _ (by clear * -; unfold regs hZ; omega) (by omega)))
      · exact (rd_decS (by clear * -; unfold shBlkC hZ; omega) _).trans
          ((hfe _ (by clear * -; unfold shBlk hZ; omega)).trans (hFd _ (by clear * -; unfold regs hZ; omega) (by omega)))
  have hWfin := loopK_run (K := 4) I prepWeightsOuterBody PW s4a hM4a (by decide) (by decide) (by decide) hr4a.2
    (by norm_num) hPW0 hStepW
  rw [hL4] at *
  generalize semXIR I (.loopK shBlkC shBlkN (toWord 4) prepWeightsOuterBody) s4a = s5 at hWfin ⊢
  obtain ⟨hM5, hz5, _, hMask5, hW5, hF5⟩ := hWfin
  exact ⟨hM5, hz5, hMask5, hW5, hF5⟩

private theorem prepMaskBlk7_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) {a l : ℕ}
    (hB : rd s.M shBlk = toWord a) (hJ : rd s.M shJ = toWord l) :
    let blk := XIR.blk [.const shT0 19, .op .mul shQ shBlk shT0, .op .add shQ shQ shJ,
      .const shT0 (toWord (hZ + 48)), .op .add shQ shQ shT0]
    rd (semXIR I blk s).M shQ = toWord (hZ + 48 + 19 * a + l) ∧
    (∀ r, r ≠ shT0 → r ≠ shQ → rd (semXIR I blk s).M r = rd s.M r) := by
  dsimp only; rw [sem_blk]
  generalize s.M = M at hs hB hJ ⊢
  rw [runPrims_cons]
  obtain ⟨r1, f1, z1⟩ := prim_const_sem M shT0 19 (by clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M (.const shT0 19) = M1 at r1 f1 z1 ⊢
  rw [runPrims_cons]
  obtain ⟨r2, f2, z2⟩ := prim_op_sem M1 .mul shQ shBlk shT0 (by rw [z1]; clear * - hs; unfold shQ regs at *; omega)
  rw [XOp.eval, f1 shBlk (by decide), hB, r1, show (19 : Word) = toWord 19 from rfl, toWord_mul'] at r2
  generalize Prim.run M1 (.op .mul shQ shBlk shT0) = M2 at r2 f2 z2 ⊢
  rw [runPrims_cons]
  obtain ⟨r3, f3, z3⟩ := prim_op_sem M2 .add shQ shQ shJ (by rw [z2, z1]; clear * - hs; unfold shQ regs at *; omega)
  rw [XOp.eval, r2, f2 shJ (by decide), f1 shJ (by decide), hJ, toWord_add] at r3
  generalize Prim.run M2 (.op .add shQ shQ shJ) = M3 at r3 f3 z3 ⊢
  rw [runPrims_cons]
  obtain ⟨r4, f4, z4⟩ := prim_const_sem M3 shT0 (toWord (hZ + 48)) (by rw [z3, z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M3 (.const shT0 (toWord (hZ + 48))) = M4 at r4 f4 z4 ⊢
  rw [runPrims_cons, runPrims_nil]
  obtain ⟨r5, f5, _⟩ := prim_op_sem M4 .add shQ shQ shT0 (by rw [z4, z3, z2, z1]; clear * - hs; unfold shQ regs at *; omega)
  rw [XOp.eval, f4 shQ (by decide), r3, r4, toWord_add] at r5
  exact ⟨r5.trans (congrArg toWord (by clear * -; ring)), fun r h1 h2 => by rw [f5 r h2, f4 r h1, f3 r h2, f2 r h2, f1 r h1]⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 16000 in
private theorem prepMaskLoop_sem (I : Array Word) (s5 : St) (hM5 : Inv s5.M) {zAddr : ℕ} (Z : ℕ → E2)
    (hsz : hZ + 136 ≤ s5.M.size)
    (hzA : regs ≤ zAddr ∧ zAddr + 38 < 2 ^ 64 ∧ (zAddr + 38 ≤ hZ ∨ hZ + 136 ≤ zAddr))
    (hMask5 : rd s5.M shMask = toWord (2 ^ 32 - 1))
    (hTh5 : ∀ a < 4, rdE2 s5.M (hZ + 128 + 2 * a) = thetaE2 a)
    (hZ5 : ∀ l < 19, rdE2 s5.M (zAddr + 2 * l) = Z l) :
    let st := semXIR I (.loopK shBlkC shBlkN 4 (prepMaskOuterBody zAddr))
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5)
    Inv st.M ∧ st.M.size = s5.M.size ∧
    (∀ a < 4, ∀ l < 19, rdK st.M (hZ + 48 + 19 * a + l) = maskCoeff Z a l) ∧
    (∀ x, regs ≤ x → (x < hZ + 48 ∨ hZ + 124 ≤ x) → rd st.M x = rd s5.M x) := by
  dsimp only
  have hE2Eq := @rdE2_eq_of_rd
  have hL4 : (4 : Word) = toWord 4 := rfl
  -- 5. `prepMaskOuterBody zAddr` (`a = 0..3, l = 0..14`, writes `[hZ + 48, hZ + 124)`)
  let blkM := XIR.blk [.const shBlk 0, .const shBlkN 4]
  have hM5a := inv_sem (P := blkM) I (wf_blk_of (by decide)) hM5
  have hz5a : (semXIR I blkM s5).M.size = s5.M.size := size_sem ..
  have hr5a : rd (semXIR I blkM s5).M shBlk = toWord 0 ∧ rd (semXIR I blkM s5).M shBlkN = toWord 4 := by
    have hs := hM5.1; simp only [blkM, sem_blk, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shBlk regs at *; omega)]; rfl
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shBlkN regs at *; omega)]; rfl
  have hf5a : ∀ r, r ≠ shBlk → r ≠ shBlkN → rd (semXIR I blkM s5).M r = rd s5.M r := fun r h1 h2 => by
    simp only [blkM, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I blkM s5 = s5a at hM5a hz5a hr5a hf5a ⊢
  let PM : ℕ → St → Prop := fun a st =>
    Inv st.M ∧ st.M.size = s5.M.size ∧ rd st.M shBlk = toWord a ∧ rd st.M shMask = toWord (2 ^ 32 - 1) ∧
    (∀ a' < a, ∀ l < 19, rdK st.M (hZ + 48 + 19 * a' + l) = maskCoeff Z a' l) ∧
    (∀ x, regs ≤ x → (x < hZ + 48 ∨ hZ + 124 ≤ x) → rd st.M x = rd s5.M x)
  have hPM0 : PM 0 ⟨entryK shBlkC shBlkN (toWord 4) s5a.M, s5a.o⟩ := by
    refine ⟨inv_entryK hM5a (by decide), (size_entryK ..).trans hz5a,
      (entryK_frame _ (by decide) (by decide)).trans hr5a.1,
      (entryK_frame _ (by decide) (by decide)).trans ((hf5a shMask (by decide) (by decide)).trans hMask5),
      fun _ ha => absurd ha (by omega),
      fun x hx _ => (entryK_frame _ (by clear * - hx; unfold shBlkC regs at *; omega)
        (by clear * - hx; unfold cTmp regs at *; omega)).trans
        (hf5a x (by clear * - hx; unfold shBlk regs at *; omega) (by clear * - hx; unfold shBlkN regs at *; omega))⟩
  have hStepM : ∀ a st, a < 4 → PM a st → PM (a + 1) (decS shBlkC (semXIR I (prepMaskOuterBody zAddr) st)) := by
    intro a st ha ⟨hMa0, hza0, hBlka0, hMska0, hMa_mask, hFa0⟩
    rw [prepMaskOuterBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    let bm1 := XIR.blk [.op .add shP shBlk shBlk, .const shT0 (toWord (hZ + 128)), .op .add shP shP shT0]
    have hMa := inv_sem (P := bm1) I (wf_blk_of (by decide)) hMa0
    have hza : (semXIR I bm1 st).M.size = s5.M.size := (size_sem ..).trans hza0
    have hpa : rd (semXIR I bm1 st).M shP = toWord (hZ + 128 + 2 * a) := by
      have hs := hMa0.1; simp only [bm1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
        rd_set_ne (by decide : shT0 ≠ shP),
        rd_set_self (by clear * - hs; unfold shP regs at *; omega), hBlka0,
        rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
        toWord_add, toWord_add]
      exact congrArg toWord (by clear * -; ring)
    have hfa : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I bm1 st).M r = rd st.M r := fun r h1 h2 => by
      simp only [bm1, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I bm1 st = sa at hMa hza hpa hfa ⊢
    obtain ⟨lb, hMb, _, hzb, hfb⟩ := e2LoadRegIR_sem (d := shB0) (pReg := shP) (addr := hZ + 128 + 2 * a) I sa hMa
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by clear * -; unfold regs hZ; omega) (by clear * - ha; unfold hZ; omega) hpa
    have hTha : rdE2 sa.M (hZ + 128 + 2 * a) = thetaE2 a := by
      refine (hE2Eq ?_ ?_).trans (hTh5 a ha)
      · rw [hfa _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega),
          hFa0 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
      · rw [hfa _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega),
          hFa0 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
    rw [hTha] at lb
    have hzb' : (semXIR I (e2LoadRegIR shB0 shP) sa).M.size = s5.M.size := hzb.trans hza
    generalize semXIR I (e2LoadRegIR shB0 shP) sa = sb at lb hMb hzb' hfb ⊢
    let bm2 := XIR.blk [.const shJ 0, .const shN1 19]
    have hMc := inv_sem (P := bm2) I (wf_blk_of (by decide)) hMb
    have hzc : (semXIR I bm2 sb).M.size = s5.M.size := (size_sem ..).trans hzb'
    have hrc : rd (semXIR I bm2 sb).M shJ = toWord 0 ∧ rd (semXIR I bm2 sb).M shN1 = toWord 19 := by
      have hs := hMb.1; simp only [bm2, sem_blk, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_⟩
      · rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shJ regs at *; omega)]; rfl
      · rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shN1 regs at *; omega)]; rfl
    have hfc : ∀ r, r ≠ shJ → r ≠ shN1 → rd (semXIR I bm2 sb).M r = rd sb.M r := fun r h1 h2 => by
      simp only [bm2, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
    generalize semXIR I bm2 sb = sc at hMc hzc hrc hfc ⊢
    let PMin : ℕ → St → Prop := fun l si =>
      Inv si.M ∧ si.M.size = s5.M.size ∧ rd si.M shBlk = toWord a ∧ rd si.M shJ = toWord l ∧
      rdE2 si.M shB0 = thetaE2 a ∧ rd si.M shMask = toWord (2 ^ 32 - 1) ∧
      (∀ l' < l, rdK si.M (hZ + 48 + 19 * a + l') = maskCoeff Z a l') ∧
      ∀ x, regs ≤ x → (x < hZ + 48 + 19 * a ∨ hZ + 48 + 19 * a + 19 ≤ x) → rd si.M x = rd st.M x
    have frC : ∀ r, r ≠ shP → r ≠ shT0 → r ≠ shT3 → r ≠ shB0 → r ≠ shB0 + 1 → r ≠ shJ → r ≠ shN1 →
        rd sc.M r = rd st.M r := fun r h1 h2 h3 h4 h5 h6 h7 => (hfc r h6 h7).trans ((hfb r h3 h4 h5).trans (hfa r h1 h2))
    have hPMin0 : PMin 0 ⟨entryK shC1 shN1 (toWord 19) sc.M, sc.o⟩ := by
      refine ⟨inv_entryK hMc (by decide), (size_entryK ..).trans hzc,
        (entryK_frame _ (by decide) (by decide)).trans
          ((frC shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlka0),
        (entryK_frame _ (by decide) (by decide)).trans hrc.1, ?_,
        (entryK_frame _ (by decide) (by decide)).trans
          ((frC shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMska0),
        fun _ hl => absurd hl (by omega),
        fun x hx _ => (entryK_frame _ (by clear * - hx; unfold shC1 regs at *; omega)
          (by clear * - hx; unfold cTmp regs at *; omega)).trans
          (frC x (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega)
            (by clear * - hx; unfold shT3 regs at *; omega) (by clear * - hx; unfold shB0 regs at *; omega)
            (by clear * - hx; unfold shB0 regs at *; omega) (by clear * - hx; unfold shJ regs at *; omega)
            (by clear * - hx; unfold shN1 regs at *; omega))⟩
      · refine (hE2Eq ?_ ?_).trans lb
        · exact (entryK_frame _ (by decide) (by decide)).trans (hfc shB0 (by decide) (by decide))
        · exact (entryK_frame _ (by decide) (by decide)).trans (hfc (shB0 + 1) (by decide) (by decide))
    have hStepMin : ∀ l si, l < 19 → PMin l si → PMin (l + 1) (decS shC1 (semXIR I (prepMaskInnerBody zAddr) si)) := by
      intro l si hl ⟨hMl, hzl, hBlkl, hJl, hBl, hMskl, hMl_v, hFl⟩
      rw [prepMaskInnerBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
        semXIR_seq, semXIR_seq, semXIR_seq]
      let b1 := XIR.blk [.op .add shP shJ shJ, .const shT0 (toWord zAddr), .op .add shP shP shT0]
      have hM1' := inv_sem (P := b1) I (wf_blk_of (by simp [Prim.dst, shP, shT0])) hMl
      have hz1' : (semXIR I b1 si).M.size = s5.M.size := (size_sem ..).trans hzl
      have hp1' : rd (semXIR I b1 si).M shP = toWord (zAddr + 2 * l) := by
        have hs := hMl.1; simp only [b1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
          rd_set_ne (by decide : shT0 ≠ shP),
          rd_set_self (by clear * - hs; unfold shP regs at *; omega), hJl,
          rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shT0 regs at *; omega),
          toWord_add, toWord_add]
        exact congrArg toWord (by clear * -; ring)
      have hf1' : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I b1 si).M r = rd si.M r := fun r h1 h2 => by
        simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h1.symm, rd_set_ne h2.symm, rd_set_ne h1.symm]
      generalize semXIR I b1 si = s1' at hM1' hz1' hp1' hf1' ⊢
      obtain ⟨la, hM2', _, hz2', hf2'⟩ := e2LoadRegIR_sem (d := shA0) (pReg := shP) (addr := zAddr + 2 * l) I s1' hM1'
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) hp1'
      have hZl_eq : rdE2 s1'.M (zAddr + 2 * l) = Z l := by
        refine (hE2Eq ?_ ?_).trans (hZ5 l hl)
        · rw [hf1' _ (by clear * - hzA; unfold shP regs at *; omega) (by clear * - hzA; unfold shT0 regs at *; omega),
            hFl _ (by clear * - hzA; omega) (by clear * - hzA ha hl; omega),
            hFa0 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega)]
        · rw [hf1' _ (by clear * - hzA; unfold shP regs at *; omega) (by clear * - hzA; unfold shT0 regs at *; omega),
            hFl _ (by clear * - hzA; omega) (by clear * - hzA ha hl; omega),
            hFa0 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega)]
      rw [hZl_eq] at la
      have hz2'' : (semXIR I (e2LoadRegIR shA0 shP) s1').M.size = s5.M.size := hz2'.trans hz1'
      generalize semXIR I (e2LoadRegIR shA0 shP) s1' = s2' at la hM2' hz2'' hf2' ⊢
      obtain ⟨em, hM3', _, hz3', hf3'⟩ := e2MulIR_sem (d := shD0) (a := shA0) (b := shB0) I s2' hM2'
        (by decide) (by decide) (by decide) (by decide)
      have hBs2 : rdE2 s2'.M shB0 = thetaE2 a := by
        refine (hE2Eq ?_ ?_).trans hBl
        · rw [hf2' shB0 (by decide) (by decide) (by decide), hf1' shB0 (by decide) (by decide)]
        · rw [hf2' (shB0 + 1) (by decide) (by decide) (by decide), hf1' (shB0 + 1) (by decide) (by decide)]
      rw [la, hBs2] at em
      have hz3'' : (semXIR I (e2MulIR shD0 shA0 shB0) s2').M.size = s5.M.size := hz3'.trans hz2''
      generalize semXIR I (e2MulIR shD0 shA0 shB0) s2' = s3' at em hM3' hz3'' hf3' ⊢
      have hM4' := inv_sem I (basis_wf shD0 (by decide) gates.reverse) hM3'
      have hz4' : (semXIR I (basisCode shD0 gates.reverse) s3').M.size = s5.M.size := (size_sem ..).trans hz3''
      have hb4' : rd (semXIR I (basisCode shD0 gates.reverse) s3').M shD0 =
          toWord (decode (Z l * thetaE2 a).re.toBitVec.toNat) := by
        have hre : rdK s3'.M shD0 = (Z l * thetaE2 a).re := congrArg QuadraticAlgebra.re em
        rw [basis_sem shD0 (by decide) (by decide) gates.reverse
            (fun g hg => gates_bounded g (List.mem_reverse.1 hg)) I s3' hM3']
        have hw : (rd s3'.M shD0).toNat = (Z l * thetaE2 a).re.toBitVec.toNat := by
          rw [← hre]; rfl
        rw [hw]; rfl
      have hf4' : ∀ r, 9 ≤ r → r ≠ shD0 → rd (semXIR I (basisCode shD0 gates.reverse) s3').M r = rd s3'.M r :=
        fun r hr hne => basis_frame shD0 r (by decide) (by decide) (Or.inr hr) hne _ _ s3' hM3'
      generalize semXIR I (basisCode shD0 gates.reverse) s3' = s4' at hM4' hz4' hb4' hf4' ⊢
      have hM5' := inv_sem (P := (.blk [.op .and shD0 shD0 shMask])) I (wf_blk_of (by decide)) hM4'
      have hz5' : (semXIR I (.blk [.op .and shD0 shD0 shMask]) s4').M.size = s5.M.size := (size_sem ..).trans hz4'
      have hd5' : rd (semXIR I (.blk [.op .and shD0 shD0 shMask]) s4').M shD0 =
          toWord (decode (Z l * thetaE2 a).re.toBitVec.toNat % 2 ^ 32) := by
        have hs := hM4'.1
        have hMsk4 : rd s4'.M shMask = toWord (2 ^ 32 - 1) := by
          rw [hf4' shMask (by decide) (by decide), hf3' shMask (by decide) (by decide) (by decide),
            hf2' shMask (by decide) (by decide) (by decide), hf1' shMask (by decide) (by decide), hMskl]
        have hwlt : decode (Z l * thetaE2 a).re.toBitVec.toNat < 2 ^ 64 :=
          change_bounded (fun g hg => (gates_bounded g (List.mem_reverse.1 hg)).1) (Z l * thetaE2 a).re.toBitVec.isLt
        simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by clear * - hs; unfold shD0 regs at *; omega), hb4', hMsk4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, toNat_toWord hwlt, toNat_toWord (by norm_num),
          Nat.and_two_pow_sub_one_eq_mod, toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
      have hf5' : ∀ r, r ≠ shD0 → rd (semXIR I (.blk [.op .and shD0 shD0 shMask]) s4').M r = rd s4'.M r := fun r hr => by
        simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
      generalize semXIR I (.blk [.op .and shD0 shD0 shMask]) s4' = s5' at hM5' hz5' hd5' hf5' ⊢
      have hM6' := inv_sem I (copyPoint_wf shD0 shD0 (by decide)) hM5'
      have hz6' : (semXIR I (copyPoint shD0 shD0) s5').M.size = s5.M.size := (size_sem ..).trans hz5'
      have hd6' : rdK (semXIR I (copyPoint shD0 shD0) s5').M shD0 = maskCoeff Z a l := by
        have hce := copyPoint_eq shD0 shD0 (by decide) (by decide) I s5' hM5'
        rw [hd5', toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))] at hce
        change wK (rd _ shD0) = _
        rw [hce]; exact show wK (toWord (encode _)) = point _ from rfl
      have hf6' : ∀ r, 9 ≤ r → r ≠ shD0 → rd (semXIR I (copyPoint shD0 shD0) s5').M r = rd s5'.M r :=
        fun r hr hne => copyPoint_frame shD0 shD0 r (by decide) (by decide) (Or.inr hr) hne I s5' hM5'
      generalize semXIR I (copyPoint shD0 shD0) s5' = s6' at hM6' hz6' hd6' hf6' ⊢
      let b7 := XIR.blk [.const shT0 19, .op .mul shQ shBlk shT0, .op .add shQ shQ shJ,
        .const shT0 (toWord (hZ + 48)), .op .add shQ shQ shT0]
      have hM7' := inv_sem (P := b7) I (wf_blk_of (by decide)) hM6'
      have hz7' : (semXIR I b7 s6').M.size = s5.M.size := (size_sem ..).trans hz6'
      have hB6 : rd s6'.M shBlk = toWord a := by
        rw [hf6' shBlk (by decide) (by decide), hf5' shBlk (by decide), hf4' shBlk (by decide) (by decide),
          hf3' shBlk (by decide) (by decide) (by decide), hf2' shBlk (by decide) (by decide) (by decide),
          hf1' shBlk (by decide) (by decide), hBlkl]
      have hJ6 : rd s6'.M shJ = toWord l := by
        rw [hf6' shJ (by decide) (by decide), hf5' shJ (by decide), hf4' shJ (by decide) (by decide),
          hf3' shJ (by decide) (by decide) (by decide), hf2' shJ (by decide) (by decide) (by decide),
          hf1' shJ (by decide) (by decide), hJl]
      obtain ⟨hq7', hf7'⟩ := prepMaskBlk7_sem I s6' hM6'.1 hB6 hJ6
      generalize semXIR I b7 s6' = s7' at hM7' hz7' hq7' hf7' ⊢
      obtain ⟨st8, f8', hM8'⟩ := store_sem (p := shQ) (v := shD0) (x := hZ + 48 + 19 * a + l) I s7' hM7' (by decide) (by decide) hq7'
        (by clear * -; unfold regs hZ; omega) (by clear * - ha hl; unfold hZ; omega) (by rw [hz7']; clear * - hsz ha hl; omega)
      have hz8' : (semXIR I (.store shQ shD0) s7').M.size = s5.M.size := (size_sem ..).trans hz7'
      generalize semXIR I (.store shQ shD0) s7' = s8' at st8 f8' hM8' hz8' ⊢
      have hM9' := inv_sem (P := (.blk [.op .add shJ shJ cOne])) I (wf_blk_of (by decide)) hM8'
      have hz9' : (semXIR I (.blk [.op .add shJ shJ cOne]) s8').M.size = s5.M.size := (size_sem ..).trans hz8'
      have hf9' : ∀ r, r ≠ shJ → rd (semXIR I (.blk [.op .add shJ shJ cOne]) s8').M r = rd s8'.M r := fun r hr => by
        simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
      have frMin : ∀ r, 16 ≤ r → r ≠ shP → r ≠ shT0 → r ≠ shT3 → r ≠ shQ →
          r ≠ shA0 → r ≠ shA0 + 1 → r ≠ shD0 → r ≠ shD0 + 1 → r ≠ shJ → r ≠ shC1 →
          r ≠ hZ + 48 + 19 * a + l →
          rd (decS shC1 (semXIR I (.blk [.op .add shJ shJ cOne]) s8')).M r = rd si.M r :=
        fun r hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hx0 => by
          rw [rd_decS h10.symm, hf9' r h9, f8' r hx0 (by clear * - hr; unfold cTmp; omega),
            hf7' r h2 h4, hf6' r (by omega) h7, hf5' r h7, hf4' r (by omega) h7,
            hf3' r hr h7 h8, hf2' r h3 h5 h6, hf1' r h1 h2]
      have hJ9' : rd (semXIR I (.blk [.op .add shJ shJ cOne]) s8').M shJ = toWord (l + 1) := by
        have hs := hM8'.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
        rw [rd_set_self (by clear * - hs; unfold shJ regs at *; omega),
          f8' shJ (by clear * -; unfold shJ hZ; omega) (by decide), hf7' shJ (by decide) (by decide),
          hf6' shJ (by decide) (by decide), hf5' shJ (by decide), hf4' shJ (by decide) (by decide),
          hf3' shJ (by decide) (by decide) (by decide), hf2' shJ (by decide) (by decide) (by decide),
          hf1' shJ (by decide) (by decide), hJl, show rd s8'.M cOne = toWord 1 from hM8'.2 0 (by decide)]
        exact toWord_add l 1
      generalize semXIR I (.blk [.op .add shJ shJ cOne]) s8' = s9' at hM9' hz9' hf9' frMin hJ9' ⊢
      refine ⟨inv_decS (c := shC1) (s := s9') hM9' (by decide), (size_decS ..).trans hz9',
        (frMin shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by clear * -; unfold shBlk hZ; omega)).trans hBlkl,
        (rd_decS (by decide) _).trans hJ9',
        (hE2Eq
          (frMin shB0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by clear * -; unfold shB0 hZ; omega))
          (frMin (shB0 + 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by clear * -; unfold shB0 hZ; omega))).trans hBl,
        (frMin shMask (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by clear * -; unfold shMask hZ; omega)).trans hMskl,
        fun l' hl' => ?_, fun x hx hOut => ?_⟩
      · by_cases hll : l' = l
        · subst hll
          rw [rdK_eq ((rd_decS (by clear * -; unfold shC1 hZ; omega) _).trans
            ((hf9' _ (by clear * -; unfold shJ hZ; omega)).trans (st8.trans (hf7' shD0 (by decide) (by decide)))))]
          exact hd6'
        · rw [rdK_eq (frMin _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shP hZ; omega)
            (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shT3 hZ; omega)
            (by clear * -; unfold shQ hZ; omega) (by clear * -; unfold shA0 hZ; omega)
            (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shD0 hZ; omega)
            (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shJ hZ; omega)
            (by clear * -; unfold shC1 hZ; omega) (by omega))]
          exact hMl_v l' (by omega)
      · exact (frMin x (by clear * - hx; unfold regs at *; omega) (by clear * - hx; unfold shP regs at *; omega)
          (by clear * - hx; unfold shT0 regs at *; omega) (by clear * - hx; unfold shT3 regs at *; omega)
          (by clear * - hx; unfold shQ regs at *; omega) (by clear * - hx; unfold shA0 regs at *; omega)
          (by clear * - hx; unfold shA0 regs at *; omega) (by clear * - hx; unfold shD0 regs at *; omega)
          (by clear * - hx; unfold shD0 regs at *; omega) (by clear * - hx; unfold shJ regs at *; omega)
          (by clear * - hx; unfold shC1 regs at *; omega) (by clear * - hOut ha hl; omega)).trans (hFl x hx hOut)
    have hMin := loopK_run (K := 19) I (prepMaskInnerBody zAddr) PMin sc hMc (by decide) (by decide) (by decide) hrc.2
      (by norm_num) hPMin0 hStepMin
    have hL15 : (19 : Word) = toWord 19 := rfl
    rw [hL15] at *
    generalize semXIR I (.loopK shC1 shN1 (toWord 19) (prepMaskInnerBody zAddr)) sc = sd at hMin ⊢
    obtain ⟨hMd, hzd, hBlkd, _, _, hMskd, hMd_v, hFd⟩ := hMin
    have hMe := inv_sem (P := (.blk [.op .add shBlk shBlk cOne])) I (wf_blk_of (by decide)) hMd
    have hze : (semXIR I (.blk [.op .add shBlk shBlk cOne]) sd).M.size = s5.M.size := (size_sem ..).trans hzd
    have hfe : ∀ r, r ≠ shBlk → rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) sd).M r = rd sd.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    have hBlke : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) sd).M shBlk = toWord (a + 1) := by
      have hs := hMd.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs; unfold shBlk regs at *; omega), hBlkd,
        show rd sd.M cOne = toWord 1 from hMd.2 0 (by decide)]
      exact toWord_add a 1
    generalize semXIR I (.blk [.op .add shBlk shBlk cOne]) sd = se at hMe hze hfe hBlke ⊢
    refine ⟨inv_decS (c := shBlkC) (s := se) hMe (by decide), (size_decS ..).trans hze,
      (rd_decS (by decide) _).trans hBlke, (rd_decS (by decide) _).trans ((hfe shMask (by decide)).trans hMskd),
      fun a' ha' l hl => ?_, fun x hx hOut => (rd_decS (by clear * - hx; unfold shBlkC regs at *; omega) _).trans
        ((hfe x (by clear * - hx; unfold shBlk regs at *; omega)).trans
          ((hFd x hx (by clear * - hOut ha; omega)).trans (hFa0 x hx hOut)))⟩
    by_cases haa : a' = a
    · subst haa
      rw [rdK_eq ((rd_decS (by clear * -; unfold shBlkC hZ; omega) _).trans (hfe _ (by clear * -; unfold shBlk hZ; omega)))]
      exact hMd_v l hl
    · rw [rdK_eq ((rd_decS (by clear * -; unfold shBlkC hZ; omega) _).trans
        ((hfe _ (by clear * -; unfold shBlk hZ; omega)).trans (hFd _ (by clear * -; unfold regs hZ; omega) (by omega))))]
      exact hMa_mask a' (by omega) l hl
  have hMfin := loopK_run (K := 4) I (prepMaskOuterBody zAddr) PM s5a hM5a (by decide) (by decide) (by decide) hr5a.2
    (by norm_num) hPM0 hStepM
  rw [hL4] at *
  generalize semXIR I (.loopK shBlkC shBlkN (toWord 4) (prepMaskOuterBody zAddr)) s5a = s6 at hMfin ⊢
  obtain ⟨hM6, hz6, _, _, hMask6, hF6⟩ := hMfin
  exact ⟨hM6, hz6, hMask6, hF6⟩

set_option maxHeartbeats 600000 in
private theorem prepProjIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {zetaAddr zAddr : ℕ} (ζ : E2) (Z : ℕ → E2)
    (hsz : hZ + 136 ≤ s.M.size)
    (hzeta : regs ≤ zetaAddr ∧ zetaAddr + 1 < 2 ^ 64 ∧ (zetaAddr + 1 < hZ ∨ hZ + 136 ≤ zetaAddr))
    (hzA : regs ≤ zAddr ∧ zAddr + 38 < 2 ^ 64 ∧ (zAddr + 38 ≤ hZ ∨ hZ + 136 ≤ zAddr))
    (hZetaVal : rdE2 s.M zetaAddr = ζ)
    (hZVals : ∀ l < 19, rdE2 s.M (zAddr + 2 * l) = Z l) :
    (∀ k < 4, rdE2 (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 2 * k) = frobOrb ζ k) ∧
    (∀ k < 4, rdE2 (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 8 + 2 * k) = lagDenom ζ k) ∧
    (∀ a < 4, ∀ k < 4, rdE2 (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k) ∧
    (∀ a < 4, ∀ l < 19, rdK (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 48 + 19 * a + l) = maskCoeff Z a l) ∧
    Inv (semXIR I (prepProjIR zetaAddr zAddr) s).M ∧
    (semXIR I (prepProjIR zetaAddr zAddr) s).o = s.o ∧
    (semXIR I (prepProjIR zetaAddr zAddr) s).M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hZ ∨ hZ + 136 ≤ x) →
      rd (semXIR I (prepProjIR zetaAddr zAddr) s).M x = rd s.M x := by
  have hE2Eq : ∀ {M₁ M₂ : Mem} {a₁ a₂ : ℕ}, rd M₁ a₁ = rd M₂ a₂ → rd M₁ (a₁ + 1) = rd M₂ (a₂ + 1) →
      rdE2 M₁ a₁ = rdE2 M₂ a₂ := fun h0 h1 => QuadraticAlgebra.ext (rdK_eq h0) (rdK_eq h1)
  suffices hmain :
      (∀ k < 4, rdE2 (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 2 * k) = frobOrb ζ k) ∧
      (∀ k < 4, rdE2 (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 8 + 2 * k) = lagDenom ζ k) ∧
      (∀ a < 4, ∀ k < 4, rdE2 (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k) ∧
      (∀ a < 4, ∀ l < 19, rdK (semXIR I (prepProjIR zetaAddr zAddr) s).M (hZ + 48 + 19 * a + l) = maskCoeff Z a l) ∧
      Inv (semXIR I (prepProjIR zetaAddr zAddr) s).M ∧
      (semXIR I (prepProjIR zetaAddr zAddr) s).M.size = s.M.size ∧
      ∀ x, regs ≤ x → (x < hZ ∨ hZ + 136 ≤ x) →
        rd (semXIR I (prepProjIR zetaAddr zAddr) s).M x = rd s.M x by
    have ho : (semXIR I (prepProjIR zetaAddr zAddr) s).o = s.o := sem_oF I _ s (by
      have h1 : hasOutF (prepProjIR zetaAddr zAddr) = hasOutF (prepProjIR 0 0) := rfl
      rw [h1]; decide)
    exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, ho, hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2⟩
  rw [prepProjIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
    semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- 0. `shMask := 2^32 - 1, sh32 := 32`
  let blk0 := XIR.blk [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32]
  have hM0 := inv_sem I ((wellFormed_iff blk0).1 (by decide)) hM
  have hz0 : (semXIR I blk0 s).M.size = s.M.size := size_sem ..
  have hMask0 : rd (semXIR I blk0 s).M shMask = toWord (2 ^ 32 - 1) := by
    have hs := hM.1; simp only [blk0, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by clear * - hs; unfold shMask regs at *; omega)]
  have hf0 : ∀ x, regs ≤ x → rd (semXIR I blk0 s).M x = rd s.M x := fun x hx => by
    simp only [blk0, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by clear * - hx; unfold sh32 regs at *; omega),
      rd_set_ne (by clear * - hx; unfold shMask regs at *; omega)]
  generalize semXIR I blk0 s = s0 at hM0 hz0 hMask0 hf0 ⊢
  -- 1. `storeThetasIR`
  obtain ⟨th1, hM1, hz1, hf1⟩ := storeThetasIR_sem I s0 hM0 (by rw [hz0]; exact hsz)
  have hMask1 : rd (semXIR I storeThetasIR s0).M shMask = toWord (2 ^ 32 - 1) :=
    (hf1 shMask (Or.inr rfl) (Or.inl (by decide))).trans hMask0
  have hz1' : (semXIR I storeThetasIR s0).M.size = s.M.size := hz1.trans hz0
  generalize semXIR I storeThetasIR s0 = s1 at th1 hM1 hz1' hf1 hMask1 ⊢
  -- 2. load `ζ`, store `hZ + 0`, compute `z_1, z_2, z_3`
  obtain ⟨lz1, hM2a, _, hz2a, hf2a⟩ := e2LoadConstIR_sem (d := shA0) (addr := zetaAddr) I s1 hM1
    (by decide) (by decide) (by decide) (by decide) hzeta.1 hzeta.2.1
  have hZeta1 : rdE2 s1.M zetaAddr = ζ := by
    refine (hE2Eq ?_ ?_).trans hZetaVal
    · rw [hf1 zetaAddr (Or.inl hzeta.1) (by clear * - hzeta; omega), hf0 zetaAddr hzeta.1]
    · rw [hf1 (zetaAddr + 1) (Or.inl (by clear * - hzeta; omega)) (by clear * - hzeta; omega), hf0 (zetaAddr + 1) (by clear * - hzeta; omega)]
  rw [hZeta1] at lz1
  have hz2a' : (semXIR I (e2LoadConstIR shA0 zetaAddr) s1).M.size = s.M.size := hz2a.trans hz1'
  generalize semXIR I (e2LoadConstIR shA0 zetaAddr) s1 = s2a at lz1 hM2a hz2a' hf2a ⊢
  obtain ⟨sz0, hM2b, _, hz2b, hf2b⟩ := e2StoreConstIR_sem (addr := hZ) (a := shA0) I s2a hM2a
    (by decide) (by decide) (by rw [hz2a']; clear * - hsz; omega) (by decide) (by decide) (by decide) (by decide)
  rw [lz1] at sz0
  have hA2b : rdE2 (semXIR I (e2StoreConstIR hZ shA0) s2a).M shA0 = ζ := by
    refine (hE2Eq ?_ ?_).trans lz1
    · exact hf2b shA0 (by decide) (by decide) (by decide) (by decide)
    · exact hf2b (shA0 + 1) (by decide) (by decide) (by decide) (by decide)
  have hz2b' : (semXIR I (e2StoreConstIR hZ shA0) s2a).M.size = s.M.size := hz2b.trans hz2a'
  generalize semXIR I (e2StoreConstIR hZ shA0) s2a = s2b at sz0 hM2b hz2b' hf2b hA2b ⊢
  have hMask2b : rd s2b.M shMask = toWord (2 ^ 32 - 1) := by
    rw [hf2b shMask (by decide) (by decide) (by decide) (by decide),
      hf2a shMask (by decide) (by decide) (by decide), hMask1]
  have hTh2b : ∀ a < 4, rdE2 s2b.M (hZ + 128 + 2 * a) = thetaE2 a := fun a ha => by
    refine (hE2Eq ?_ ?_).trans (th1 a ha)
    · rw [hf2b _ (by clear * -; unfold cTmp hZ; omega) (by clear * -; unfold shP hZ; omega) (by omega) (by omega),
        hf2a _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)]
    · rw [hf2b _ (by clear * -; unfold cTmp hZ; omega) (by clear * -; unfold shP hZ; omega) (by omega) (by omega),
        hf2a _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)]
  have hOut2b : ∀ x, regs ≤ x → (x < hZ ∨ hZ + 136 ≤ x) → rd s2b.M x = rd s.M x := fun x hx hOut => by
    rw [hf2b x (by clear * - hx; unfold cTmp regs at *; omega) (by clear * - hx; unfold shP regs at *; omega)
        (by clear * - hOut; omega) (by clear * - hOut; omega),
      hf2a x (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shA0 regs at *; omega)
        (by clear * - hx; unfold shA0 regs at *; omega),
      hf1 x (Or.inl hx) (by clear * - hOut; omega), hf0 x hx]
  obtain ⟨hM3, hz3, hMask3, hZ3, hF3⟩ := prepZLoop_sem I s2b hM2b ζ (by rw [hz2b']; exact hsz) hA2b sz0 hMask2b
  have hz3' : (semXIR I (.loopK shBlkC shBlkN 3 prepZBody)
      (semXIR I (.blk [.const shBlk 1, .const shBlkN 3]) s2b)).M.size = s.M.size := hz3.trans hz2b'
  generalize semXIR I (.loopK shBlkC shBlkN 3 prepZBody)
      (semXIR I (.blk [.const shBlk 1, .const shBlkN 3]) s2b) = s3 at hM3 hz3' hMask3 hZ3 hF3 ⊢
  obtain ⟨hM4, hz4, hMask4, hD4, hF4⟩ := prepDenomLoop_sem I s3 hM3 ζ (by rw [hz3']; exact hsz) hMask3
    (fun k hk => hZ3 k (by omega))
  have hz4' : (semXIR I (.loopK shBlkC shBlkN 4 prepDenomOuterBody)
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s3)).M.size = s.M.size := hz4.trans hz3'
  generalize semXIR I (.loopK shBlkC shBlkN 4 prepDenomOuterBody)
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s3) = s4 at hM4 hz4' hMask4 hD4 hF4 ⊢
  have hTh4 : ∀ a < 4, rdE2 s4.M (hZ + 128 + 2 * a) = thetaE2 a := fun a ha => by
    refine (hE2Eq ?_ ?_).trans (hTh2b a ha)
    · rw [hF4 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega)),
        hF3 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
    · rw [hF4 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega)),
        hF3 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
  obtain ⟨hM5, hz5, hMask5, hW5, hF5⟩ := prepWeightsLoop_sem I s4 hM4 ζ (by rw [hz4']; exact hsz) hMask4 hTh4 hD4
  have hz5' : (semXIR I (.loopK shBlkC shBlkN 4 prepWeightsOuterBody)
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s4)).M.size = s.M.size := hz5.trans hz4'
  generalize semXIR I (.loopK shBlkC shBlkN 4 prepWeightsOuterBody)
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s4) = s5 at hM5 hz5' hMask5 hW5 hF5 ⊢
  have hTh5 : ∀ a < 4, rdE2 s5.M (hZ + 128 + 2 * a) = thetaE2 a := fun a ha => by
    refine (hE2Eq ?_ ?_).trans (hTh4 a ha)
    · rw [hF5 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
    · rw [hF5 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by omega))]
  have hZ5 : ∀ l < 19, rdE2 s5.M (zAddr + 2 * l) = Z l := fun l hl => by
    refine (hE2Eq ?_ ?_).trans (hZVals l hl)
    · rw [hF5 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega),
        hF4 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega),
        hF3 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega),
        hOut2b _ (by clear * - hzA; omega) (by clear * - hzA hl; omega)]
    · rw [hF5 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega),
        hF4 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega),
        hF3 _ (by clear * - hzA; omega) (by clear * - hzA hl; omega),
        hOut2b _ (by clear * - hzA; omega) (by clear * - hzA hl; omega)]
  obtain ⟨hM6, hz6, hMask6, hF6⟩ := prepMaskLoop_sem I s5 hM5 Z (by rw [hz5']; exact hsz) hzA hMask5 hTh5 hZ5
  have hz6' : (semXIR I (.loopK shBlkC shBlkN 4 (prepMaskOuterBody zAddr))
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5)).M.size = s.M.size := hz6.trans hz5'
  generalize semXIR I (.loopK shBlkC shBlkN 4 (prepMaskOuterBody zAddr))
      (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5) = s6 at hM6 hz6' hMask6 hF6 ⊢
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun a ha k hk => ?_, hMask6, hM6, hz6', fun x hx hOut => ?_⟩
  · refine (hE2Eq ?_ ?_).trans (hZ3 k (by omega))
    · rw [hF6 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
        hF5 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
        hF4 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
    · rw [hF6 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
        hF5 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
        hF4 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
  · refine (hE2Eq ?_ ?_).trans (hD4 k hk)
    · rw [hF6 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
        hF5 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
    · rw [hF6 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega)),
        hF5 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
  · refine (hE2Eq ?_ ?_).trans (hW5 a ha k hk)
    · rw [hF6 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
    · rw [hF6 _ (by clear * -; unfold regs hZ; omega) (Or.inl (by omega))]
  · rw [hF6 x hx (by clear * - hOut; omega), hF5 x hx (by clear * - hOut; omega),
      hF4 x hx (by clear * - hOut; omega), hF3 x hx (by clear * - hOut; omega), hOut2b x hx hOut]

/-! ### Stage 3: `evalPsiIR_sem` (`psiPointFormula`, register framing, `zeroLoop_sem`, `evalPsiPointBody_sem`, `evalPsiOuterBody_sem`, `evalPsiIR_sem`) -/

private def writesRegLT (bound : ℕ) : XIR → Bool
  | .blk ps => ps.all fun p => decide (p.dst < bound)
  | .load d _ | .input d _ => decide (d < bound)
  | .store _ _ => decide (cTmp < bound)
  | .out _ => true
  | .seq p q | .ite _ p q => writesRegLT bound p && writesRegLT bound q
  | .loopK c _ _ b => decide (c < bound) && decide (cTmp < bound) && writesRegLT bound b
  | .loopT c _ _ b => decide (c < bound) && writesRegLT bound b

private theorem not_writes_of_writesRegLT {bound i : ℕ} :
    ∀ {P : XIR}, writesRegLT bound P = true → bound ≤ i → ¬ Writes P i
  | .blk ps, h, hi => by
    rintro ⟨p, hp, rfl⟩
    have h1 := of_decide_eq_true (List.all_eq_true.mp h p hp)
    omega
  | .load d _, h, hi => by
    have h1 := of_decide_eq_true h; intro h2; simp only [Writes] at h2; omega
  | .input d _, h, hi => by
    have h1 := of_decide_eq_true h; intro h2; simp only [Writes] at h2; omega
  | .store _ _, h, hi => by
    have h1 := of_decide_eq_true h; intro h2; simp only [Writes] at h2; omega
  | .out _, _, _ => by intro h2; exact h2
  | .seq p q, h, hi => by
    simp only [writesRegLT, Bool.and_eq_true] at h
    rintro (h1 | h2)
    · exact not_writes_of_writesRegLT h.1 hi h1
    · exact not_writes_of_writesRegLT h.2 hi h2
  | .ite _ p q, h, hi => by
    simp only [writesRegLT, Bool.and_eq_true] at h
    rintro (h1 | h2)
    · exact not_writes_of_writesRegLT h.1 hi h1
    · exact not_writes_of_writesRegLT h.2 hi h2
  | .loopK c _ _ b, h, hi => by
    simp only [writesRegLT, Bool.and_eq_true, decide_eq_true_eq] at h
    rintro (h1 | h2 | h3)
    · omega
    · omega
    · exact not_writes_of_writesRegLT h.2 hi h3
  | .loopT c _ _ b, h, hi => by
    simp only [writesRegLT, Bool.and_eq_true, decide_eq_true_eq] at h
    rintro (h1 | h2)
    · omega
    · exact not_writes_of_writesRegLT h.2 hi h2

private theorem frame_of_writesRegLT (I : Array Word) (P : XIR) (s : St) (hW : WF P) (hM : Inv s.M)
    {bound : ℕ} (hlt : writesRegLT bound P = true) {r : ℕ} (hr0 : bound ≤ r) (hr1 : r < regs) :
    rd (semXIR I P s).M r = rd s.M r :=
  Lvm.X.frame I P s hW hM r hr1 (not_writes_of_writesRegLT hlt hr0)

private theorem zeroLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n dst : ℕ}
    (hn : n < 2 ^ 64) (hdst : regs ≤ dst) (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size)
    (hv0 : rd s.M yV = 0) (hd0 : rd s.M yDs = toWord dst) (hn0 : rd s.M yN = toWord n) :
    (∀ i < n, rd (semXIR I (.loopK yC yN (toWord n) zeroBody) s).M (dst + i) = 0) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (.loopK yC yN (toWord n) zeroBody) s).M r = rd s.M r) ∧
    (∀ r, 208 ≤ r → r < regs → rd (semXIR I (.loopK yC yN (toWord n) zeroBody) s).M r = rd s.M r) ∧
    Inv (semXIR I (.loopK yC yN (toWord n) zeroBody) s).M := by
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M yV = 0 ∧ rd s'.M yDs = toWord (dst + j) ∧ (∀ i < j, rd s'.M (dst + i) = 0) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + j ≤ r) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s.M) i = rd s.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), size_entryK ..,
      (hE _ (by decide) (by decide)).trans hv0,
      ((hE _ (by decide) (by decide)).trans hd0).trans (by rw [Nat.add_zero]),
      fun _ hi => absurd hi (by omega),
      fun r hr _ => hE _ (by clear * - hr; unfold yC regs at *; omega) (by clear * - hr; unfold cTmp regs at *; omega)⟩
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I zeroBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    rw [zeroBody, semXIR_seq]
    obtain ⟨st1, f1, hM1⟩ := store_sem (p := yDs) (v := yV) (x := dst + j) I s' i1 (by decide) (by decide) i4
      (by omega) (by omega) (by rw [i2]; omega)
    have z1 : (semXIR I (.store yDs yV) s').M.size = s.M.size := (size_sem ..).trans i2
    generalize semXIR I (.store yDs yV) s' = s1 at st1 f1 hM1 z1 ⊢
    have hM2 := inv_sem (P := .blk [.op .add yDs yDs cOne]) I (wf_blk_of (by decide)) hM1
    have z2 : (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M.size = s.M.size := (size_sem ..).trans z1
    have hd2 : rd (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M yDs = toWord (dst + (j + 1)) := by
      have hs1 := hM1.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs1; unfold yDs regs at *; omega),
        f1 yDs (by clear * - hdst; unfold yDs regs at *; omega) (by decide), i4,
        show rd s1.M cOne = toWord 1 from hM1.2 0 (by decide), toWord_add]
      exact congrArg toWord (by omega)
    have hf2 : ∀ r, r ≠ yDs → rd (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M r = rd s1.M r := fun r hr => by
      simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
    generalize semXIR I (.blk [.op .add yDs yDs cOne]) s1 = s2 at hM2 z2 hd2 hf2 ⊢
    refine ⟨inv_decS hM2 (by decide), (size_decS ..).trans z2,
      (rd_decS (by decide) _).trans ((hf2 yV (by decide)).trans ((f1 yV (by clear * - hdst; unfold yV regs at *; omega) (by decide)).trans i3)),
      (rd_decS (by decide) _).trans hd2, fun i hi => ?_, fun r hr hOut => ?_⟩
    · rw [rd_decS (by clear * - hdst; unfold yC regs at *; omega), hf2 _ (by clear * - hdst; unfold yDs regs at *; omega)]
      by_cases hij : i = j
      · subst hij; exact st1.trans i3
      · rw [f1 _ (by omega) (by clear * - hdst; unfold cTmp regs at *; omega)]; exact i5 i (by omega)
    · rw [rd_decS (by clear * - hr; unfold yC regs at *; omega), hf2 r (by clear * - hr; unfold yDs regs at *; omega),
        f1 r (by omega) (by clear * - hr; unfold cTmp regs at *; omega), i6 r hr (by omega)]
  have hfin := loopK_run I zeroBody P s hM (by decide) (by decide) (by decide) hn0 hn h0 hstep
  have hwf : WF (.loopK yC yN (toWord n) zeroBody) := by
    have h1 : wellFormed (.loopK yC yN (toWord n) zeroBody) = wellFormed (.loopK yC yN 0 zeroBody) := rfl
    exact (wellFormed_iff _).1 (h1.trans (by decide))
  have hlt : writesRegLT 208 (.loopK yC yN (toWord n) zeroBody) = true := by
    have h1 : writesRegLT 208 (.loopK yC yN (toWord n) zeroBody) = writesRegLT 208 (.loopK yC yN 0 zeroBody) := rfl
    rw [h1]; decide
  exact ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2,
    fun r hr0 hr1 => frame_of_writesRegLT I _ s hwf hM hlt hr0 hr1, hfin.1⟩

private theorem extend_eval_any {N m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N) (hN64 : N ≤ 64)
    (Q : Polynomial BF64) (hQ : Q.degree < (2 ^ m : ℕ)) (A : ℕ → BF64) (hA : ∀ x < 2 ^ m, A x = Q.eval (point x)) :
    ∀ i < 2 ^ n, fwdRun point N n
      (fun i => if i < 2 ^ m then bflyRun point N 0 m A i else 0) i = Q.eval (point i) := by
  intro i hi
  have hpt := point_injOn_N hN64
  set c : Fin (2 ^ m) → BF64 := coeffsOfValues point N m A
  rw [fwdRun_enc point_xor hpt (m := m) (n := n) hmn hn c _ (fun x => by
      by_cases hx : x < 2 ^ m
      · rw [ite_eq_left hx, dite_eq_left hx, bflyRun_eq point N 0 m A hx]; rfl
      · rw [ite_eq_right hx, dite_eq_right hx]) hi, ← Subfield32.FD.encPoly_eval_K]
  congr 1
  have hk : 2 ^ m ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.range (2 ^ m)) (v := point)
    (Subfield32.FD.ptK_injOn_range (by omega)) ?_ ?_ fun j hj => ?_
  · rw [Finset.card_range]; exact Polynomial.mem_degreeLT.1 (encPoly_mem hpt hk c)
  · rwa [Finset.card_range]
  · rw [Subfield32.FD.encPoly_eval_K, coeffs_spec point_xor hpt (by omega) A (Finset.mem_range.1 hj), hA j (Finset.mem_range.1 hj)]

/-- Exact point formula for `ψ_a` computed by `evalPsiPointBody`, matching `StepH.MathBridge.Mirror.psiPointFormula`. -/
def psiPointFormula (ζ : E2) (a : ℕ) (s maskVal : BF64) : BF64 :=
  let t k := frobOrb ζ k + ⟨s, 0⟩
  let m := (t 0 * t 1) * (t 2 * t 3)
  let r := lagWeight ζ a 0 * (t 1 * (t 2 * t 3)) + lagWeight ζ a 1 * (t 0 * (t 2 * t 3)) +
    lagWeight ζ a 2 * ((t 0 * t 1) * t 3) + lagWeight ζ a 3 * ((t 0 * t 1) * t 2)
  r.re + m.re * maskVal

private theorem loadShift_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {ζ : E2} {d k : ℕ} (hd : 16 ≤ d) (hd1 : d + 1 < regs) (hdP : d ≠ shP) (hdP1 : d + 1 ≠ shP)
    (hdT : d ≠ shT0) (hdT1 : d + 1 ≠ shT0) (hk : k < 4)
    (hZval : rdE2 s.M (hZ + 2 * k) = frobOrb ζ k) :
    let P := XIR.seq (e2LoadConstIR d (hZ + 2 * k)) (.blk [.op .xor d d shT0])
    rdE2 (semXIR I P s).M d = frobOrb ζ k + ⟨rdK s.M shT0, 0⟩ ∧
    Inv (semXIR I P s).M ∧ (semXIR I P s).M.size = s.M.size ∧
    ∀ r, r ≠ shP → r ≠ d → r ≠ d + 1 → rd (semXIR I P s).M r = rd s.M r := by
  dsimp only
  rw [semXIR_seq]
  obtain ⟨l1, hM1, _, hz1, hf1⟩ := e2LoadConstIR_sem (d := d) (addr := hZ + 2 * k) I s hM
    hd hd1 hdP hdP1 (by clear * -; unfold regs hZ; omega) (by clear * - hk; unfold hZ; omega)
  rw [hZval] at l1
  generalize semXIR I (e2LoadConstIR d (hZ + 2 * k)) s = s1 at l1 hM1 hz1 hf1 ⊢
  have hM2 := inv_sem (P := .blk [.op .xor d d shT0]) I (by simp [WF, Prim.dst]; omega) hM1
  have hz2 : (semXIR I (.blk [.op .xor d d shT0]) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hf2 : ∀ r, r ≠ d → rd (semXIR I (.blk [.op .xor d d shT0]) s1).M r = rd s1.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have hval : rdE2 (semXIR I (.blk [.op .xor d d shT0]) s1).M d = frobOrb ζ k + ⟨rdK s.M shT0, 0⟩ := by
    have hs1 := hM1.1
    have hre : rdK (semXIR I (.blk [.op .xor d d shT0]) s1).M d = (frobOrb ζ k).re + rdK s.M shT0 := by
      simp only [rdK, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
      rw [rd_set_self (by clear * - hs1 hd1; unfold regs at *; omega), wK_xor,
        hf1 shT0 (by decide) hdT.symm hdT1.symm]
      exact congrArg (· + rdK s.M shT0) (congrArg QuadraticAlgebra.re l1)
    have him : rdK (semXIR I (.blk [.op .xor d d shT0]) s1).M (d + 1) = (frobOrb ζ k).im + 0 := by
      rw [rdK_eq (hf2 (d + 1) (by omega)), add_zero]
      exact congrArg QuadraticAlgebra.im l1
    exact QuadraticAlgebra.ext hre him
  exact ⟨hval, hM2, hz2, fun r h1 h2 h3 => (hf2 r h2).trans (hf1 r h1 h2 h3)⟩

set_option maxHeartbeats 400000 in
private theorem accTerm_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {ζ : E2} {x y a k : ℕ} (hx : 16 ≤ x) (_hx1 : x + 1 < regs) (hy : 16 ≤ y) (_hy1 : y + 1 < regs)
    (_hH : x ≠ shH0 ∧ x + 1 ≠ shH0 ∧ x ≠ shH0 + 1 ∧ x + 1 ≠ shH0 + 1)
    (_hHy : y ≠ shH0 ∧ y + 1 ≠ shH0 ∧ y ≠ shH0 + 1 ∧ y + 1 ≠ shH0 + 1)
    (ha : a < 4) (hk : k < 4)
    (hU0 : rd s.M shU0 = toWord (hZ + 16 + 8 * a))
    (hW : rdE2 s.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k) :
    let P := XIR.seq (e2MulIR shH0 x y)
      (.seq (.blk [.const shT2 (toWord (2 * k)), .op .add shP shU0 shT2])
      (.seq (e2LoadRegIR shB0 shP)
      (.seq (e2MulIR shH0 shH0 shB0)
            (.blk [.op .xor shAcc shAcc shH0]))))
    rdK (semXIR I P s).M shAcc = rdK s.M shAcc + (lagWeight ζ a k * (rdE2 s.M x * rdE2 s.M y)).re ∧
    Inv (semXIR I P s).M ∧ (semXIR I P s).M.size = s.M.size ∧
    ∀ r, 16 ≤ r → r ≠ shH0 → r ≠ shH0 + 1 → r ≠ shT2 → r ≠ shP → r ≠ shT3 →
      r ≠ shB0 → r ≠ shB0 + 1 → r ≠ shAcc → rd (semXIR I P s).M r = rd s.M r := by
  dsimp only
  rw [semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  obtain ⟨m1, hM1, _, hz1, hf1⟩ := e2MulIR_sem (d := shH0) (a := x) (b := y) I s hM
    (by decide) (by decide) hx hy
  generalize semXIR I (e2MulIR shH0 x y) s = s1 at m1 hM1 hz1 hf1 ⊢
  let blk2 := XIR.blk [.const shT2 (toWord (2 * k)), .op .add shP shU0 shT2]
  have hM2 := inv_sem (P := blk2) I (wf_blk_of (by simp [Prim.dst, shT2, shP])) hM1
  have hz2 : (semXIR I blk2 s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hp2 : rd (semXIR I blk2 s1).M shP = toWord (hZ + 16 + 8 * a + 2 * k) := by
    have hs1 := hM1.1; simp only [blk2, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs1; unfold shP regs at *; omega),
      rd_set_ne (by decide : shT2 ≠ shU0),
      hf1 shU0 (by decide) (by decide) (by decide), hU0,
      rd_set_self (by clear * - hs1; unfold shT2 regs at *; omega), toWord_add]
  have hf2 : ∀ r, r ≠ shT2 → r ≠ shP → rd (semXIR I blk2 s1).M r = rd s1.M r := fun r h1 h2 => by
    simp only [blk2, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I blk2 s1 = s2 at hM2 hz2 hp2 hf2 ⊢
  obtain ⟨l3, hM3, _, hz3, hf3⟩ := e2LoadRegIR_sem (d := shB0) (pReg := shP) (addr := hZ + 16 + 8 * a + 2 * k) I s2 hM2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by clear * -; unfold regs hZ; omega) (by clear * - ha hk; unfold hZ; omega) hp2
  have hW2 : rdE2 s2.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k := by
    refine (rdE2_eq_of_rd ?_ ?_).trans hW
    · rw [hf2 _ (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega),
        hf1 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega)]
    · rw [hf2 _ (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega),
        hf1 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega)]
  rw [hW2] at l3
  have hz3' : (semXIR I (e2LoadRegIR shB0 shP) s2).M.size = s.M.size := hz3.trans hz2
  generalize semXIR I (e2LoadRegIR shB0 shP) s2 = s3 at l3 hM3 hz3' hf3 ⊢
  obtain ⟨m4, hM4, _, hz4, hf4⟩ := e2MulIR_sem (d := shH0) (a := shH0) (b := shB0) I s3 hM3
    (by decide) (by decide) (by decide) (by decide)
  have hH3 : rdE2 s3.M shH0 = rdE2 s.M x * rdE2 s.M y := by
    refine (rdE2_eq_of_rd ?_ ?_).trans m1
    · rw [hf3 shH0 (by decide) (by decide) (by decide), hf2 shH0 (by decide) (by decide)]
    · rw [hf3 (shH0 + 1) (by decide) (by decide) (by decide), hf2 (shH0 + 1) (by decide) (by decide)]
  rw [hH3, l3, mul_comm] at m4
  have hz4' : (semXIR I (e2MulIR shH0 shH0 shB0) s3).M.size = s.M.size := hz4.trans hz3'
  generalize semXIR I (e2MulIR shH0 shH0 shB0) s3 = s4 at m4 hM4 hz4' hf4 ⊢
  have hM5 := inv_sem (P := .blk [.op .xor shAcc shAcc shH0]) I (wf_blk_of (by decide)) hM4
  have hz5 : (semXIR I (.blk [.op .xor shAcc shAcc shH0]) s4).M.size = s.M.size := (size_sem ..).trans hz4'
  have hf5 : ∀ r, r ≠ shAcc → rd (semXIR I (.blk [.op .xor shAcc shAcc shH0]) s4).M r = rd s4.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have hAcc5 : rdK (semXIR I (.blk [.op .xor shAcc shAcc shH0]) s4).M shAcc =
      rdK s.M shAcc + (lagWeight ζ a k * (rdE2 s.M x * rdE2 s.M y)).re := by
    have hs4 := hM4.1; simp only [rdK, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs4; unfold shAcc regs at *; omega), wK_xor,
      hf4 shAcc (by decide) (by decide) (by decide), hf3 shAcc (by decide) (by decide) (by decide),
      hf2 shAcc (by decide) (by decide), hf1 shAcc (by decide) (by decide) (by decide)]
    exact congrArg (rdK s.M shAcc + ·) (congrArg QuadraticAlgebra.re m4)
  exact ⟨hAcc5, hM5, hz5, fun r hr h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [hf5 r h8, hf4 r hr h1 h2, hf3 r h5 h6 h7, hf2 r h3 h4, hf1 r hr h1 h2]⟩

private def evalPsiPointPre : XIR :=
  .seq (.blk [.const shP (toWord hSg), .op .add shP shP shJ])
  (.seq (.load shT0 shP)
  (.seq (.seq (e2LoadConstIR shA0 (hZ + 0)) (.blk [.op .xor shA0 shA0 shT0]))
  (.seq (.seq (e2LoadConstIR shB0 (hZ + 2)) (.blk [.op .xor shB0 shB0 shT0]))
  (.seq (.seq (e2LoadConstIR shD0 (hZ + 4)) (.blk [.op .xor shD0 shD0 shT0]))
  (.seq (.seq (e2LoadConstIR shE0 (hZ + 6)) (.blk [.op .xor shE0 shE0 shT0]))
  (.seq (e2MulIR shF0 shA0 shB0)
  (.seq (e2MulIR shG0 shD0 shE0)
  (.seq (e2MulIR shH0 shF0 shG0)
  (.seq (.blk [.op .or shT1 shH0 shH0])
  (.seq (e2MulIR shH0 shB0 shG0)
  (.seq (.blk [.op .or shP shU0 shU0])
  (.seq (e2LoadRegIR shA0 shP)
  (.seq (e2MulIR shH0 shH0 shA0)
  (.seq (.blk [.op .or shAcc shH0 shH0])
        (.seq (e2LoadConstIR shA0 (hZ + 0)) (.blk [.op .xor shA0 shA0 shT0]))))))))))))))))

private def evalPsiPointPost : XIR :=
  .seq (.seq (e2MulIR shH0 shA0 shG0) (.seq (.blk [.const shT2 (toWord (2 * 1)), .op .add shP shU0 shT2])
        (.seq (e2LoadRegIR shB0 shP) (.seq (e2MulIR shH0 shH0 shB0) (.blk [.op .xor shAcc shAcc shH0])))))
  (.seq (.seq (e2MulIR shH0 shF0 shE0) (.seq (.blk [.const shT2 (toWord (2 * 2)), .op .add shP shU0 shT2])
        (.seq (e2LoadRegIR shB0 shP) (.seq (e2MulIR shH0 shH0 shB0) (.blk [.op .xor shAcc shAcc shH0])))))
  (.seq (.seq (e2MulIR shH0 shF0 shD0) (.seq (.blk [.const shT2 (toWord (2 * 3)), .op .add shP shU0 shT2])
        (.seq (e2LoadRegIR shB0 shP) (.seq (e2MulIR shH0 shH0 shB0) (.blk [.op .xor shAcc shAcc shH0])))))
  (.seq (.blk [.const shP (toWord hTmp), .op .add shP shP shJ])
  (.seq (.load shT2 shP)
  (.seq (mulK shT1 shT1 shT2)
  (.seq (.blk [.op .xor shAcc shAcc shT1, .op .add shQ shBase shJ])
  (.seq (.store shQ shAcc)
        (.blk [.op .add shJ shJ cOne]))))))))

private theorem evalPsiPointBody_split (I : Array Word) (s : St) :
    semXIR I evalPsiPointBody s = semXIR I evalPsiPointPost (semXIR I evalPsiPointPre s) := by
  simp only [evalPsiPointBody, evalPsiPointPre, evalPsiPointPost, semXIR_seq]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem evalPsiPointPre_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {ζ : E2} {a j : ℕ} (ha : a < 4) (hj : j < 8192)
    (hJ : rd s.M shJ = toWord j)
    (hU0 : rd s.M shU0 = toWord (hZ + 16 + 8 * a))
    (hOrb : ∀ k < 4, rdE2 s.M (hZ + 2 * k) = frobOrb ζ k)
    (hW0 : rdE2 s.M (hZ + 16 + 8 * a) = lagWeight ζ a 0) :
    let t := fun k => frobOrb ζ k + ⟨rdK s.M (hSg + j), 0⟩
    let s' := semXIR I evalPsiPointPre s
    rdE2 s'.M shA0 = t 0 ∧ rdE2 s'.M shD0 = t 2 ∧ rdE2 s'.M shE0 = t 3 ∧
    rdE2 s'.M shF0 = t 0 * t 1 ∧ rdE2 s'.M shG0 = t 2 * t 3 ∧
    rdK s'.M shT1 = ((t 0 * t 1) * (t 2 * t 3)).re ∧
    rdK s'.M shAcc = (lagWeight ζ a 0 * (t 1 * (t 2 * t 3))).re ∧
    Inv s'.M ∧ s'.M.size = s.M.size ∧
    ∀ r, r = shJ ∨ r = shBase ∨ r = shU0 ∨ r = shBlk ∨ regs ≤ r → rd s'.M r = rd s.M r := by
  dsimp only
  have hE2 := @rdE2_eq_of_rd
  have hOrSelf : ∀ x : Word, XOp.eval .or x x = x := fun x => BitVec.or_self
  rw [evalPsiPointPre, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
    semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  let b1 := XIR.blk [.const shP (toWord hSg), .op .add shP shP shJ]
  have hM1 := inv_sem (P := b1) I (wf_blk_of (by decide)) hM
  have hz1 : (semXIR I b1 s).M.size = s.M.size := size_sem ..
  have hp1 : rd (semXIR I b1 s).M shP = toWord (hSg + j) := by
    have hs := hM.1; simp only [b1, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs; unfold shP regs at *; omega),
      rd_set_self (by clear * - hs; unfold shP regs at *; omega),
      rd_set_ne (by decide : shP ≠ shJ), hJ, toWord_add]
  have hf1 : ∀ r, r ≠ shP → rd (semXIR I b1 s).M r = rd s.M r := fun r hr => by
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne hr.symm, rd_set_ne hr.symm]
  generalize semXIR I b1 s = s1 at hM1 hz1 hp1 hf1 ⊢
  obtain ⟨l2, hf2, hM2⟩ := load_sem (d := shT0) (p := shP) (x := hSg + j) I s1 hM1 (by decide) (by decide) hp1 (by clear * - hj; unfold hSg; omega)
  have hz2 : (semXIR I (.load shT0 shP) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hSval : rdK (semXIR I (.load shT0 shP) s1).M shT0 = rdK s.M (hSg + j) :=
    rdK_eq (l2.trans (hf1 _ (by clear * -; unfold shP hSg; omega)))
  generalize semXIR I (.load shT0 shP) s1 = s2 at l2 hf2 hM2 hz2 hSval ⊢
  have fr2 : ∀ r, r ≠ shP → r ≠ shT0 → rd s2.M r = rd s.M r := fun r h1 h2 => (hf2 r h2).trans (hf1 r h1)
  obtain ⟨vA, hM3, hz3, hf3⟩ := loadShift_sem (ζ := ζ) (d := shA0) (k := 0) I s2 hM2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hE2 (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega))
          (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega))).trans (hOrb 0 (by decide)))
  rw [hSval] at vA; have hz3' := hz3.trans hz2
  generalize semXIR I (.seq (e2LoadConstIR shA0 (hZ + 0)) (.blk [.op .xor shA0 shA0 shT0])) s2 = s3 at vA hM3 hz3' hf3 ⊢
  obtain ⟨vB, hM4, hz4, hf4⟩ := loadShift_sem (ζ := ζ) (d := shB0) (k := 1) I s3 hM3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hE2 ((hf3 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)).trans
            (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega)))
          ((hf3 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)).trans
            (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega)))).trans (hOrb 1 (by decide)))
  rw [rdK_eq (hf3 shT0 (by decide) (by decide) (by decide)), hSval] at vB; have hz4' := hz4.trans hz3'
  generalize semXIR I (.seq (e2LoadConstIR shB0 (hZ + 2)) (.blk [.op .xor shB0 shB0 shT0])) s3 = s4 at vB hM4 hz4' hf4 ⊢
  obtain ⟨vD, hM5, hz5, hf5⟩ := loadShift_sem (ζ := ζ) (d := shD0) (k := 2) I s4 hM4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hE2 ((hf4 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega)).trans
            ((hf3 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)).trans
              (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega))))
          ((hf4 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega)).trans
            ((hf3 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)).trans
              (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega))))).trans (hOrb 2 (by decide)))
  rw [rdK_eq ((hf4 shT0 (by decide) (by decide) (by decide)).trans (hf3 shT0 (by decide) (by decide) (by decide))), hSval] at vD; have hz5' := hz5.trans hz4'
  generalize semXIR I (.seq (e2LoadConstIR shD0 (hZ + 4)) (.blk [.op .xor shD0 shD0 shT0])) s4 = s5 at vD hM5 hz5' hf5 ⊢
  obtain ⟨vE, hM6, hz6, hf6⟩ := loadShift_sem (ζ := ζ) (d := shE0) (k := 3) I s5 hM5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hE2 ((hf5 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega)).trans
            ((hf4 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega)).trans
              ((hf3 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)).trans
                (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega)))))
          ((hf5 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega)).trans
            ((hf4 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega)).trans
              ((hf3 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega)).trans
                (fr2 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega)))))).trans (hOrb 3 (by decide)))
  rw [rdK_eq ((hf5 shT0 (by decide) (by decide) (by decide)).trans ((hf4 shT0 (by decide) (by decide) (by decide)).trans (hf3 shT0 (by decide) (by decide) (by decide)))), hSval] at vE
  have hz6' := hz6.trans hz5'
  generalize semXIR I (.seq (e2LoadConstIR shE0 (hZ + 6)) (.blk [.op .xor shE0 shE0 shT0])) s5 = s6 at vE hM6 hz6' hf6 ⊢
  have fr6 : ∀ r, r ≠ shP → r ≠ shT0 → r ≠ shA0 → r ≠ shA0 + 1 → r ≠ shB0 → r ≠ shB0 + 1 →
      r ≠ shD0 → r ≠ shD0 + 1 → r ≠ shE0 → r ≠ shE0 + 1 → rd s6.M r = rd s.M r :=
    fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      (hf6 r h1 h9 h10).trans ((hf5 r h1 h7 h8).trans ((hf4 r h1 h5 h6).trans ((hf3 r h1 h3 h4).trans (fr2 r h1 h2))))
  have vA6 : rdE2 s6.M shA0 = frobOrb ζ 0 + ⟨rdK s.M (hSg + j), 0⟩ :=
    (hE2 ((hf6 shA0 (by decide) (by decide) (by decide)).trans ((hf5 shA0 (by decide) (by decide) (by decide)).trans (hf4 shA0 (by decide) (by decide) (by decide))))
         ((hf6 (shA0+1) (by decide) (by decide) (by decide)).trans ((hf5 (shA0+1) (by decide) (by decide) (by decide)).trans (hf4 (shA0+1) (by decide) (by decide) (by decide))))).trans vA
  have vB6 : rdE2 s6.M shB0 = frobOrb ζ 1 + ⟨rdK s.M (hSg + j), 0⟩ :=
    (hE2 ((hf6 shB0 (by decide) (by decide) (by decide)).trans (hf5 shB0 (by decide) (by decide) (by decide)))
         ((hf6 (shB0+1) (by decide) (by decide) (by decide)).trans (hf5 (shB0+1) (by decide) (by decide) (by decide)))).trans vB
  have vD6 : rdE2 s6.M shD0 = frobOrb ζ 2 + ⟨rdK s.M (hSg + j), 0⟩ :=
    (hE2 (hf6 shD0 (by decide) (by decide) (by decide)) (hf6 (shD0+1) (by decide) (by decide) (by decide))).trans vD
  have vT06 : rdK s6.M shT0 = rdK s.M (hSg + j) :=
    (rdK_eq ((hf6 shT0 (by decide) (by decide) (by decide)).trans ((hf5 shT0 (by decide) (by decide) (by decide)).trans
      ((hf4 shT0 (by decide) (by decide) (by decide)).trans (hf3 shT0 (by decide) (by decide) (by decide)))))).trans hSval
  obtain ⟨vF, hM7, _, hz7, hf7⟩ := e2MulIR_sem (d := shF0) (a := shA0) (b := shB0) I s6 hM6 (by decide) (by decide) (by decide) (by decide)
  rw [vA6, vB6] at vF; have hz7' := hz7.trans hz6'
  generalize semXIR I (e2MulIR shF0 shA0 shB0) s6 = s7 at vF hM7 hz7' hf7 ⊢
  obtain ⟨vG, hM8, _, hz8, hf8⟩ := e2MulIR_sem (d := shG0) (a := shD0) (b := shE0) I s7 hM7 (by decide) (by decide) (by decide) (by decide)
  rw [(hE2 (hf7 shD0 (by decide) (by decide) (by decide)) (hf7 (shD0+1) (by decide) (by decide) (by decide))).trans vD6,
      (hE2 (hf7 shE0 (by decide) (by decide) (by decide)) (hf7 (shE0+1) (by decide) (by decide) (by decide))).trans vE] at vG
  have hz8' := hz8.trans hz7'
  generalize semXIR I (e2MulIR shG0 shD0 shE0) s7 = s8 at vG hM8 hz8' hf8 ⊢
  obtain ⟨vM, hM9, _, hz9, hf9⟩ := e2MulIR_sem (d := shH0) (a := shF0) (b := shG0) I s8 hM8 (by decide) (by decide) (by decide) (by decide)
  rw [(hE2 (hf8 shF0 (by decide) (by decide) (by decide)) (hf8 (shF0+1) (by decide) (by decide) (by decide))).trans vF, vG] at vM
  have hz9' := hz9.trans hz8'
  generalize semXIR I (e2MulIR shH0 shF0 shG0) s8 = s9 at vM hM9 hz9' hf9 ⊢
  have hM10 := inv_sem (P := .blk [.op .or shT1 shH0 shH0]) I (wf_blk_of (by decide)) hM9
  have hz10 : (semXIR I (.blk [.op .or shT1 shH0 shH0]) s9).M.size = s.M.size := (size_sem ..).trans hz9'
  have vT1 : rdK (semXIR I (.blk [.op .or shT1 shH0 shH0]) s9).M shT1 =
      (((frobOrb ζ 0 + ⟨rdK s.M (hSg + j), 0⟩) * (frobOrb ζ 1 + ⟨rdK s.M (hSg + j), 0⟩)) *
       ((frobOrb ζ 2 + ⟨rdK s.M (hSg + j), 0⟩) * (frobOrb ζ 3 + ⟨rdK s.M (hSg + j), 0⟩))).re := by
    have hs9 := hM9.1; simp only [rdK, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by clear * - hs9; unfold shT1 regs at *; omega), hOrSelf]
    exact congrArg QuadraticAlgebra.re vM
  have hf10 : ∀ r, r ≠ shT1 → rd (semXIR I (.blk [.op .or shT1 shH0 shH0]) s9).M r = rd s9.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .or shT1 shH0 shH0]) s9 = s10 at hM10 hz10 vT1 hf10 ⊢
  have fr10 : ∀ r, 16 ≤ r → r ≠ shF0 → r ≠ shF0 + 1 → r ≠ shG0 → r ≠ shG0 + 1 → r ≠ shH0 → r ≠ shH0 + 1 → r ≠ shT1 →
      rd s10.M r = rd s6.M r :=
    fun r hr h1 h2 h3 h4 h5 h6 h7 => (hf10 r h7).trans ((hf9 r hr h5 h6).trans ((hf8 r hr h3 h4).trans (hf7 r hr h1 h2)))
  have vF10 : rdE2 s10.M shF0 = (frobOrb ζ 0 + ⟨rdK s.M (hSg + j), 0⟩) * (frobOrb ζ 1 + ⟨rdK s.M (hSg + j), 0⟩) :=
    (hE2 ((hf10 shF0 (by decide)).trans ((hf9 shF0 (by decide) (by decide) (by decide)).trans (hf8 shF0 (by decide) (by decide) (by decide))))
         ((hf10 (shF0+1) (by decide)).trans ((hf9 (shF0+1) (by decide) (by decide) (by decide)).trans (hf8 (shF0+1) (by decide) (by decide) (by decide))))).trans vF
  have vG10 : rdE2 s10.M shG0 = (frobOrb ζ 2 + ⟨rdK s.M (hSg + j), 0⟩) * (frobOrb ζ 3 + ⟨rdK s.M (hSg + j), 0⟩) :=
    (hE2 ((hf10 shG0 (by decide)).trans (hf9 shG0 (by decide) (by decide) (by decide)))
         ((hf10 (shG0+1) (by decide)).trans (hf9 (shG0+1) (by decide) (by decide) (by decide)))).trans vG
  obtain ⟨vH0, hM11, _, hz11, hf11⟩ := e2MulIR_sem (d := shH0) (a := shB0) (b := shG0) I s10 hM10 (by decide) (by decide) (by decide) (by decide)
  rw [(hE2 (fr10 shB0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
           (fr10 (shB0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans vB6, vG10] at vH0
  have hz11' := hz11.trans hz10
  generalize semXIR I (e2MulIR shH0 shB0 shG0) s10 = s11 at vH0 hM11 hz11' hf11 ⊢
  have hM12 := inv_sem (P := .blk [.op .or shP shU0 shU0]) I (wf_blk_of (by decide)) hM11
  have hz12 : (semXIR I (.blk [.op .or shP shU0 shU0]) s11).M.size = s.M.size := (size_sem ..).trans hz11'
  have hp12 : rd (semXIR I (.blk [.op .or shP shU0 shU0]) s11).M shP = toWord (hZ + 16 + 8 * a) := by
    have hs11 := hM11.1; simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by clear * - hs11; unfold shP regs at *; omega), hOrSelf,
      hf11 shU0 (by decide) (by decide) (by decide),
      fr10 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fr6 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hU0]
  have hf12 : ∀ r, r ≠ shP → rd (semXIR I (.blk [.op .or shP shU0 shU0]) s11).M r = rd s11.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .or shP shU0 shU0]) s11 = s12 at hM12 hz12 hp12 hf12 ⊢
  obtain ⟨l13, hM13, _, hz13, hf13⟩ := e2LoadRegIR_sem (d := shA0) (pReg := shP) (addr := hZ + 16 + 8 * a) I s12 hM12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by clear * -; unfold regs hZ; omega) (by clear * - ha; unfold hZ; omega) hp12
  have hW0_eq : rdE2 s12.M (hZ + 16 + 8 * a) = lagWeight ζ a 0 := by
    refine (hE2 ?_ ?_).trans hW0
    · rw [hf12 _ (by clear * -; unfold shP hZ; omega), hf11 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega),
        fr10 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT1 hZ; omega),
        fr6 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shE0 hZ; omega) (by clear * -; unfold shE0 hZ; omega)]
    · rw [hf12 _ (by clear * -; unfold shP hZ; omega), hf11 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega),
        fr10 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT1 hZ; omega),
        fr6 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shE0 hZ; omega) (by clear * -; unfold shE0 hZ; omega)]
  rw [hW0_eq] at l13; have hz13' := hz13.trans hz12
  generalize semXIR I (e2LoadRegIR shA0 shP) s12 = s13 at l13 hM13 hz13' hf13 ⊢
  obtain ⟨vH0', hM14, _, hz14, hf14⟩ := e2MulIR_sem (d := shH0) (a := shH0) (b := shA0) I s13 hM13 (by decide) (by decide) (by decide) (by decide)
  rw [(hE2 ((hf13 shH0 (by decide) (by decide) (by decide)).trans (hf12 shH0 (by decide)))
           ((hf13 (shH0+1) (by decide) (by decide) (by decide)).trans (hf12 (shH0+1) (by decide)))).trans vH0, l13, mul_comm] at vH0'
  have hz14' := hz14.trans hz13'
  generalize semXIR I (e2MulIR shH0 shH0 shA0) s13 = s14 at vH0' hM14 hz14' hf14 ⊢
  have hM15 := inv_sem (P := .blk [.op .or shAcc shH0 shH0]) I (wf_blk_of (by decide)) hM14
  have hz15 : (semXIR I (.blk [.op .or shAcc shH0 shH0]) s14).M.size = s.M.size := (size_sem ..).trans hz14'
  have vAcc0 : rdK (semXIR I (.blk [.op .or shAcc shH0 shH0]) s14).M shAcc =
      (lagWeight ζ a 0 * ((frobOrb ζ 1 + ⟨rdK s.M (hSg + j), 0⟩) * ((frobOrb ζ 2 + ⟨rdK s.M (hSg + j), 0⟩) * (frobOrb ζ 3 + ⟨rdK s.M (hSg + j), 0⟩)))).re := by
    have hs14 := hM14.1; simp only [rdK, sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by clear * - hs14; unfold shAcc regs at *; omega), hOrSelf]
    exact congrArg QuadraticAlgebra.re vH0'
  have hf15 : ∀ r, r ≠ shAcc → rd (semXIR I (.blk [.op .or shAcc shH0 shH0]) s14).M r = rd s14.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .or shAcc shH0 shH0]) s14 = s15 at hM15 hz15 vAcc0 hf15 ⊢
  have fr15 : ∀ r, 16 ≤ r → r ≠ shH0 → r ≠ shH0 + 1 → r ≠ shP → r ≠ shT3 → r ≠ shA0 → r ≠ shA0 + 1 → r ≠ shAcc →
      rd s15.M r = rd s10.M r :=
    fun r hr h1 h2 h3 h4 h5 h6 h7 => (hf15 r h7).trans ((hf14 r hr h1 h2).trans ((hf13 r h4 h5 h6).trans ((hf12 r h3).trans (hf11 r hr h1 h2))))
  obtain ⟨vA16, hM16, hz16, hf16⟩ := loadShift_sem (ζ := ζ) (d := shA0) (k := 0) I s15 hM15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hE2 ((fr15 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shAcc hZ; omega)).trans
            ((fr10 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT1 hZ; omega)).trans
              (fr6 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shE0 hZ; omega) (by clear * -; unfold shE0 hZ; omega))))
          ((fr15 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shAcc hZ; omega)).trans
            ((fr10 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shF0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shG0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT1 hZ; omega)).trans
              (fr6 _ (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shA0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shD0 hZ; omega) (by clear * -; unfold shE0 hZ; omega) (by clear * -; unfold shE0 hZ; omega))))).trans (hOrb 0 (by decide)))
  rw [rdK_eq ((fr15 shT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (fr10 shT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))), vT06] at vA16
  have hz16' := hz16.trans hz15
  generalize semXIR I (.seq (e2LoadConstIR shA0 (hZ + 0)) (.blk [.op .xor shA0 shA0 shT0])) s15 = s16 at vA16 hM16 hz16' hf16 ⊢
  refine ⟨vA16,
    (hE2 ((hf16 shD0 (by decide) (by decide) (by decide)).trans ((fr15 shD0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (fr10 shD0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
         ((hf16 (shD0+1) (by decide) (by decide) (by decide)).trans ((fr15 (shD0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (fr10 (shD0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))).trans vD6,
    (hE2 ((hf16 shE0 (by decide) (by decide) (by decide)).trans ((fr15 shE0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (fr10 shE0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
         ((hf16 (shE0+1) (by decide) (by decide) (by decide)).trans ((fr15 (shE0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (fr10 (shE0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))).trans vE,
    (hE2 ((hf16 shF0 (by decide) (by decide) (by decide)).trans (fr15 shF0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
         ((hf16 (shF0+1) (by decide) (by decide) (by decide)).trans (fr15 (shF0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))).trans vF10,
    (hE2 ((hf16 shG0 (by decide) (by decide) (by decide)).trans (fr15 shG0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
         ((hf16 (shG0+1) (by decide) (by decide) (by decide)).trans (fr15 (shG0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))).trans vG10,
    (rdK_eq ((hf16 shT1 (by decide) (by decide) (by decide)).trans (fr15 shT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))).trans vT1,
    (rdK_eq (hf16 shAcc (by decide) (by decide) (by decide))).trans vAcc0,
    hM16, hz16', fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | hr
  · exact (hf16 shJ (by decide) (by decide) (by decide)).trans ((fr15 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fr10 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (fr6 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
  · exact (hf16 shBase (by decide) (by decide) (by decide)).trans ((fr15 shBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fr10 shBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (fr6 shBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
  · exact (hf16 shU0 (by decide) (by decide) (by decide)).trans ((fr15 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fr10 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (fr6 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
  · exact (hf16 shBlk (by decide) (by decide) (by decide)).trans ((fr15 shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fr10 shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (fr6 shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
  · exact (hf16 r (by clear * - hr; unfold shP regs at *; omega) (by clear * - hr; unfold shA0 regs at *; omega) (by clear * - hr; unfold shA0 regs at *; omega)).trans
      ((fr15 r (by clear * - hr; unfold regs at *; omega) (by clear * - hr; unfold shH0 regs at *; omega) (by clear * - hr; unfold shH0 regs at *; omega)
        (by clear * - hr; unfold shP regs at *; omega) (by clear * - hr; unfold shT3 regs at *; omega)
        (by clear * - hr; unfold shA0 regs at *; omega) (by clear * - hr; unfold shA0 regs at *; omega) (by clear * - hr; unfold shAcc regs at *; omega)).trans
      ((fr10 r (by clear * - hr; unfold regs at *; omega) (by clear * - hr; unfold shF0 regs at *; omega) (by clear * - hr; unfold shF0 regs at *; omega)
        (by clear * - hr; unfold shG0 regs at *; omega) (by clear * - hr; unfold shG0 regs at *; omega)
        (by clear * - hr; unfold shH0 regs at *; omega) (by clear * - hr; unfold shH0 regs at *; omega) (by clear * - hr; unfold shT1 regs at *; omega)).trans
      (fr6 r (by clear * - hr; unfold shP regs at *; omega) (by clear * - hr; unfold shT0 regs at *; omega)
        (by clear * - hr; unfold shA0 regs at *; omega) (by clear * - hr; unfold shA0 regs at *; omega)
        (by clear * - hr; unfold shB0 regs at *; omega) (by clear * - hr; unfold shB0 regs at *; omega)
        (by clear * - hr; unfold shD0 regs at *; omega) (by clear * - hr; unfold shD0 regs at *; omega)
        (by clear * - hr; unfold shE0 regs at *; omega) (by clear * - hr; unfold shE0 regs at *; omega))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem evalPsiPointPost_sem (I : Array Word) (s16 : St) (hM16 : Inv s16.M)
    {ζ : E2} {sVal : BF64} {a j : ℕ} (ha : a < 4) (hj : j < 8192) (hsz : hPsi a + 2 ^ 25 ≤ s16.M.size)
    (hJ : rd s16.M shJ = toWord j)
    (hBase : rd s16.M shBase = toWord (hPsi a))
    (hU0 : rd s16.M shU0 = toWord (hZ + 16 + 8 * a))
    (vA16 : rdE2 s16.M shA0 = frobOrb ζ 0 + ⟨sVal, 0⟩)
    (vD16 : rdE2 s16.M shD0 = frobOrb ζ 2 + ⟨sVal, 0⟩)
    (vE16 : rdE2 s16.M shE0 = frobOrb ζ 3 + ⟨sVal, 0⟩)
    (vF16 : rdE2 s16.M shF0 = (frobOrb ζ 0 + ⟨sVal, 0⟩) * (frobOrb ζ 1 + ⟨sVal, 0⟩))
    (vG16 : rdE2 s16.M shG0 = (frobOrb ζ 2 + ⟨sVal, 0⟩) * (frobOrb ζ 3 + ⟨sVal, 0⟩))
    (vT1 : rdK s16.M shT1 = (((frobOrb ζ 0 + ⟨sVal, 0⟩) * (frobOrb ζ 1 + ⟨sVal, 0⟩)) *
      ((frobOrb ζ 2 + ⟨sVal, 0⟩) * (frobOrb ζ 3 + ⟨sVal, 0⟩))).re)
    (vAcc0 : rdK s16.M shAcc = (lagWeight ζ a 0 * ((frobOrb ζ 1 + ⟨sVal, 0⟩) *
      ((frobOrb ζ 2 + ⟨sVal, 0⟩) * (frobOrb ζ 3 + ⟨sVal, 0⟩)))).re)
    (hW : ∀ k < 4, rdE2 s16.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k) :
    rdK (semXIR I evalPsiPointPost s16).M (hPsi a + j) = psiPointFormula ζ a sVal (rdK s16.M (hTmp + j)) ∧
    rd (semXIR I evalPsiPointPost s16).M shJ = toWord (j + 1) ∧
    rd (semXIR I evalPsiPointPost s16).M shBase = toWord (hPsi a) ∧
    rd (semXIR I evalPsiPointPost s16).M shU0 = toWord (hZ + 16 + 8 * a) ∧
    rd (semXIR I evalPsiPointPost s16).M shBlk = rd s16.M shBlk ∧
    Inv (semXIR I evalPsiPointPost s16).M ∧
    (semXIR I evalPsiPointPost s16).M.size = s16.M.size ∧
    ∀ x, regs ≤ x → x ≠ hPsi a + j → rd (semXIR I evalPsiPointPost s16).M x = rd s16.M x := by
  have hE2 := @rdE2_eq_of_rd
  have hPsiGe : regs ≤ hPsi a + j ∧ hPsi a + j < 2 ^ 64 := by unfold regs hPsi hPsi0 hPsiStr; omega
  rw [evalPsiPointPost, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  obtain ⟨vAcc1, hM17, hz17, hf17⟩ := accTerm_sem (ζ := ζ) (x := shA0) (y := shG0) (a := a) (k := 1) I s16 hM16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha (by decide) hU0 (hW 1 (by decide))
  rw [vAcc0, vA16, vG16] at vAcc1
  generalize semXIR I (.seq (e2MulIR shH0 shA0 shG0) _) s16 = s17 at vAcc1 hM17 hz17 hf17 ⊢
  obtain ⟨vAcc2, hM18, hz18, hf18⟩ := accTerm_sem (ζ := ζ) (x := shF0) (y := shE0) (a := a) (k := 2) I s17 hM17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha (by decide)
    ((hf17 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hU0)
    ((hE2 (hf17 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shAcc hZ; omega))
          (hf17 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shAcc hZ; omega))).trans (hW 2 (by decide)))
  rw [vAcc1,
    (hE2 (hf17 shF0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
         (hf17 (shF0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans vF16,
    (hE2 (hf17 shE0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
         (hf17 (shE0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans vE16] at vAcc2
  have hz18' := hz18.trans hz17
  generalize semXIR I (.seq (e2MulIR shH0 shF0 shE0) _) s17 = s18 at vAcc2 hM18 hz18' hf18 ⊢
  obtain ⟨vAcc3, hM19, hz19, hf19⟩ := accTerm_sem (ζ := ζ) (x := shF0) (y := shD0) (a := a) (k := 3) I s18 hM18
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha (by decide)
    ((hf18 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hf17 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hU0))
    ((hE2 ((hf18 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shAcc hZ; omega)).trans
            (hf17 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shAcc hZ; omega)))
          ((hf18 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shAcc hZ; omega)).trans
            (hf17 _ (by clear * -; unfold hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shH0 hZ; omega) (by clear * -; unfold shT2 hZ; omega) (by clear * -; unfold shP hZ; omega) (by clear * -; unfold shT3 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shB0 hZ; omega) (by clear * -; unfold shAcc hZ; omega)))).trans (hW 3 (by decide)))
  rw [vAcc2,
    (hE2 ((hf18 shF0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hf17 shF0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
         ((hf18 (shF0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hf17 (shF0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))).trans vF16,
    (hE2 ((hf18 shD0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hf17 shD0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
         ((hf18 (shD0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hf17 (shD0+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))).trans vD16] at vAcc3
  have hz19' := hz19.trans hz18'
  generalize semXIR I (.seq (e2MulIR shH0 shF0 shD0) _) s18 = s19 at vAcc3 hM19 hz19' hf19 ⊢
  have fr19 : ∀ r, 16 ≤ r → r ≠ shH0 → r ≠ shH0 + 1 → r ≠ shT2 → r ≠ shP → r ≠ shT3 →
      r ≠ shB0 → r ≠ shB0 + 1 → r ≠ shAcc → rd s19.M r = rd s16.M r :=
    fun r hr h1 h2 h3 h4 h5 h6 h7 h8 =>
      (hf19 r hr h1 h2 h3 h4 h5 h6 h7 h8).trans ((hf18 r hr h1 h2 h3 h4 h5 h6 h7 h8).trans (hf17 r hr h1 h2 h3 h4 h5 h6 h7 h8))
  let b20 := XIR.blk [.const shP (toWord hTmp), .op .add shP shP shJ]
  have hM20 := inv_sem (P := b20) I (wf_blk_of (by decide)) hM19
  have hz20 : (semXIR I b20 s19).M.size = s16.M.size := (size_sem ..).trans hz19'
  have hp20 : rd (semXIR I b20 s19).M shP = toWord (hTmp + j) := by
    have hs19 := hM19.1; simp only [b20, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs19; unfold shP regs at *; omega),
      rd_set_self (by clear * - hs19; unfold shP regs at *; omega),
      rd_set_ne (by decide : shP ≠ shJ),
      fr19 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hJ, toWord_add]
  have hf20 : ∀ r, r ≠ shP → rd (semXIR I b20 s19).M r = rd s19.M r := fun r hr => by
    simp only [b20, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne hr.symm, rd_set_ne hr.symm]
  generalize semXIR I b20 s19 = s20 at hM20 hz20 hp20 hf20 ⊢
  obtain ⟨l21, hf21, hM21⟩ := load_sem (d := shT2) (p := shP) (x := hTmp + j) I s20 hM20 (by decide) (by decide) hp20 (by clear * - hj; unfold hTmp; omega)
  have hz21 : (semXIR I (.load shT2 shP) s20).M.size = s16.M.size := (size_sem ..).trans hz20
  have hMask21 : rdK (semXIR I (.load shT2 shP) s20).M shT2 = rdK s16.M (hTmp + j) :=
    rdK_eq (l21.trans ((hf20 _ (by clear * -; unfold shP hTmp; omega)).trans
      (fr19 _ (by clear * -; unfold hTmp; omega) (by clear * -; unfold shH0 hTmp; omega) (by clear * -; unfold shH0 hTmp; omega)
        (by clear * -; unfold shT2 hTmp; omega) (by clear * -; unfold shP hTmp; omega) (by clear * -; unfold shT3 hTmp; omega)
        (by clear * -; unfold shB0 hTmp; omega) (by clear * -; unfold shB0 hTmp; omega) (by clear * -; unfold shAcc hTmp; omega))))
  generalize semXIR I (.load shT2 shP) s20 = s21 at l21 hf21 hM21 hz21 hMask21 ⊢
  have hM22 := inv_sem (P := mulK shT1 shT1 shT2) I ((wellFormed_iff _).1 (by decide)) hM21
  have hz22 : (semXIR I (mulK shT1 shT1 shT2) s21).M.size = s16.M.size := (size_sem ..).trans hz21
  have hm22 : rdK (semXIR I (mulK shT1 shT1 shT2) s21).M shT1 =
      (((frobOrb ζ 0 + ⟨sVal, 0⟩) * (frobOrb ζ 1 + ⟨sVal, 0⟩)) *
       ((frobOrb ζ 2 + ⟨sVal, 0⟩) * (frobOrb ζ 3 + ⟨sVal, 0⟩))).re * rdK s16.M (hTmp + j) := by
    have hmul := mulK_sem hM21 (d := shT1) (a := shT1) (b := shT2) (by decide) (by decide) (by decide) (by decide) (I := I)
    rw [hmul, hMask21, rdK_eq ((hf21 shT1 (by decide)).trans ((hf20 shT1 (by decide)).trans
      (fr19 shT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))), vT1]
  have hf22 : ∀ r, 9 ≤ r → r ≠ shT1 → rd (semXIR I (mulK shT1 shT1 shT2) s21).M r = rd s21.M r :=
    fun r hr hne => mulK_frame I s21 shT1 shT1 shT2 (Or.inr hr) hne
  generalize semXIR I (mulK shT1 shT1 shT2) s21 = s22 at hM22 hz22 hm22 hf22 ⊢
  let b23 := XIR.blk [.op .xor shAcc shAcc shT1, .op .add shQ shBase shJ]
  have hM23 := inv_sem (P := b23) I (wf_blk_of (by decide)) hM22
  have hz23 : (semXIR I b23 s22).M.size = s16.M.size := (size_sem ..).trans hz22
  have hAcc23 : rdK (semXIR I b23 s22).M shAcc = psiPointFormula ζ a sVal (rdK s16.M (hTmp + j)) := by
    have hs22 := hM22.1; simp only [rdK, b23, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_ne (by decide : shQ ≠ shAcc),
      rd_set_self (by clear * - hs22; unfold shAcc regs at *; omega), wK_xor]
    change rdK s22.M shAcc + rdK s22.M shT1 = _
    rw [rdK_eq ((hf22 shAcc (by decide) (by decide)).trans ((hf21 shAcc (by decide)).trans (hf20 shAcc (by decide)))),
      vAcc3, hm22]
    rfl
  have hQ23 : rd (semXIR I b23 s22).M shQ = toWord (hPsi a + j) := by
    have hs22 := hM22.1; simp only [b23, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs22; unfold shQ regs at *; omega),
      rd_set_ne (by decide : shAcc ≠ shBase), rd_set_ne (by decide : shAcc ≠ shJ),
      hf22 shBase (by decide) (by decide), hf21 shBase (by decide), hf20 shBase (by decide),
      fr19 shBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBase,
      hf22 shJ (by decide) (by decide), hf21 shJ (by decide), hf20 shJ (by decide),
      fr19 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hJ, toWord_add]
  have hf23 : ∀ r, r ≠ shAcc → r ≠ shQ → rd (semXIR I b23 s22).M r = rd s22.M r := fun r h1 h2 => by
    simp only [b23, sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I b23 s22 = s23 at hM23 hz23 hAcc23 hQ23 hf23 ⊢
  obtain ⟨st24, hf24, hM24⟩ := store_sem (p := shQ) (v := shAcc) (x := hPsi a + j) I s23 hM23 (by decide) (by decide) hQ23
    hPsiGe.1 hPsiGe.2 (by rw [hz23]; clear * - hsz hj; omega)
  have hz24 : (semXIR I (.store shQ shAcc) s23).M.size = s16.M.size := (size_sem ..).trans hz23
  generalize semXIR I (.store shQ shAcc) s23 = s24 at st24 hf24 hM24 hz24 ⊢
  have hM25 := inv_sem (P := .blk [.op .add shJ shJ cOne]) I (wf_blk_of (by decide)) hM24
  have hz25 : (semXIR I (.blk [.op .add shJ shJ cOne]) s24).M.size = s16.M.size := (size_sem ..).trans hz24
  have hf25 : ∀ r, r ≠ shJ → rd (semXIR I (.blk [.op .add shJ shJ cOne]) s24).M r = rd s24.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  have fr24 : ∀ r, r = shJ ∨ r = shBase ∨ r = shU0 ∨ r = shBlk ∨ (regs ≤ r ∧ r ≠ hPsi a + j) → rd s24.M r = rd s16.M r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | ⟨hr, hne⟩
    · rw [hf24 shJ (by clear * -; unfold shJ hPsi hPsi0; omega) (by decide), hf23 shJ (by decide) (by decide),
        hf22 shJ (by decide) (by decide), hf21 shJ (by decide), hf20 shJ (by decide),
        fr19 shJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hf24 shBase (by clear * -; unfold shBase hPsi hPsi0; omega) (by decide), hf23 shBase (by decide) (by decide),
        hf22 shBase (by decide) (by decide), hf21 shBase (by decide), hf20 shBase (by decide),
        fr19 shBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hf24 shU0 (by clear * -; unfold shU0 hPsi hPsi0; omega) (by decide), hf23 shU0 (by decide) (by decide),
        hf22 shU0 (by decide) (by decide), hf21 shU0 (by decide), hf20 shU0 (by decide),
        fr19 shU0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hf24 shBlk (by clear * -; unfold shBlk hPsi hPsi0; omega) (by decide), hf23 shBlk (by decide) (by decide),
        hf22 shBlk (by decide) (by decide), hf21 shBlk (by decide), hf20 shBlk (by decide),
        fr19 shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hf24 r hne (by clear * - hr; unfold cTmp regs at *; omega),
        hf23 r (by clear * - hr; unfold shAcc regs at *; omega) (by clear * - hr; unfold shQ regs at *; omega),
        hf22 r (by clear * - hr; unfold regs at *; omega) (by clear * - hr; unfold shT1 regs at *; omega),
        hf21 r (by clear * - hr; unfold shT2 regs at *; omega), hf20 r (by clear * - hr; unfold shP regs at *; omega),
        fr19 r (by clear * - hr; unfold regs at *; omega) (by clear * - hr; unfold shH0 regs at *; omega)
          (by clear * - hr; unfold shH0 regs at *; omega) (by clear * - hr; unfold shT2 regs at *; omega)
          (by clear * - hr; unfold shP regs at *; omega) (by clear * - hr; unfold shT3 regs at *; omega)
          (by clear * - hr; unfold shB0 regs at *; omega) (by clear * - hr; unfold shB0 regs at *; omega)
          (by clear * - hr; unfold shAcc regs at *; omega)]
  have hJ25 : rd (semXIR I (.blk [.op .add shJ shJ cOne]) s24).M shJ = toWord (j + 1) := by
    have hs24 := hM24.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs24; unfold shJ regs at *; omega), fr24 shJ (Or.inl rfl), hJ,
      show rd s24.M cOne = toWord 1 from hM24.2 0 (by decide), toWord_add]
  generalize semXIR I (.blk [.op .add shJ shJ cOne]) s24 = s25 at hM25 hz25 hf25 hJ25 ⊢
  refine ⟨(rdK_eq ((hf25 _ (by clear * -; unfold shJ hPsi hPsi0; omega)).trans st24)).trans hAcc23,
    hJ25,
    (hf25 shBase (by decide)).trans ((fr24 shBase (Or.inr (Or.inl rfl))).trans hBase),
    (hf25 shU0 (by decide)).trans ((fr24 shU0 (Or.inr (Or.inr (Or.inl rfl)))).trans hU0),
    (hf25 shBlk (by decide)).trans (fr24 shBlk (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    hM25, hz25,
    fun x hx hne => (hf25 x (by clear * - hx; unfold shJ regs at *; omega)).trans (fr24 x (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hne⟩)))))⟩

private theorem evalPsiPointBody_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {ζ : E2} {a j : ℕ} (ha : a < 4) (hj : j < 8192) (hsz : hPsi a + 2 ^ 25 ≤ s.M.size)
    (hJ : rd s.M shJ = toWord j)
    (hBase : rd s.M shBase = toWord (hPsi a))
    (hU0 : rd s.M shU0 = toWord (hZ + 16 + 8 * a))
    (hOrb : ∀ k < 4, rdE2 s.M (hZ + 2 * k) = frobOrb ζ k)
    (hW : ∀ k < 4, rdE2 s.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k) :
    rdK (semXIR I evalPsiPointBody s).M (hPsi a + j) =
      psiPointFormula ζ a (rdK s.M (hSg + j)) (rdK s.M (hTmp + j)) ∧
    rd (semXIR I evalPsiPointBody s).M shJ = toWord (j + 1) ∧
    rd (semXIR I evalPsiPointBody s).M shBase = toWord (hPsi a) ∧
    rd (semXIR I evalPsiPointBody s).M shU0 = toWord (hZ + 16 + 8 * a) ∧
    rd (semXIR I evalPsiPointBody s).M shBlk = rd s.M shBlk ∧
    Inv (semXIR I evalPsiPointBody s).M ∧
    (semXIR I evalPsiPointBody s).M.size = s.M.size ∧
    ∀ x, regs ≤ x → x ≠ hPsi a + j → rd (semXIR I evalPsiPointBody s).M x = rd s.M x := by
  have hW0 := hW 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at hW0
  obtain ⟨vA, vD, vE, vF, vG, vT1, vAcc0, hM1, hz1, hf1⟩ := evalPsiPointPre_sem I s hM ha hj hJ hU0 hOrb hW0
  rw [evalPsiPointBody_split]
  generalize semXIR I evalPsiPointPre s = s1 at vA vD vE vF vG vT1 vAcc0 hM1 hz1 hf1 ⊢
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := evalPsiPointPost_sem I s1 hM1 ha hj (by rw [hz1]; exact hsz)
    ((hf1 shJ (Or.inl rfl)).trans hJ)
    ((hf1 shBase (Or.inr (Or.inl rfl))).trans hBase)
    ((hf1 shU0 (Or.inr (Or.inr (Or.inl rfl)))).trans hU0)
    vA vD vE vF vG vT1 vAcc0
    (fun k hk => (rdE2_eq_of_rd (hf1 _ (Or.inr (Or.inr (Or.inr (Or.inr (by clear * -; unfold regs hZ; omega))))))
      (hf1 _ (Or.inr (Or.inr (Or.inr (Or.inr (by clear * -; unfold regs hZ; omega))))))).trans (hW k hk))
  rw [rdK_eq (hf1 _ (Or.inr (Or.inr (Or.inr (Or.inr (by clear * -; unfold regs hTmp; omega))))))] at p1
  exact ⟨p1, p2, p3, p4, p5.trans (hf1 shBlk (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), p6, p7.trans hz1,
    fun x hx hne => (p8 x hx hne).trans (hf1 x (Or.inr (Or.inr (Or.inr (Or.inr hx)))))⟩

private theorem evalPsiOuterBlk1_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) {a : ℕ}
    (hBlk : rd s.M shBlk = toWord a) :
    let blk := XIR.blk [.const shT0 19, .op .mul ySr shBlk shT0,
      .const shT0 (toWord (hZ + 48)), .op .add ySr ySr shT0,
      .const yStr 1, .const yDs (toWord hTmp)]
    rd (semXIR I blk s).M ySr = toWord (hZ + 48 + 19 * a) ∧
    rd (semXIR I blk s).M yStr = toWord 1 ∧
    rd (semXIR I blk s).M yDs = toWord hTmp ∧
    (∀ r, r ≠ shT0 → r ≠ ySr → r ≠ yStr → r ≠ yDs → rd (semXIR I blk s).M r = rd s.M r) := by
  dsimp only; rw [sem_blk]
  generalize s.M = M at hs hBlk ⊢
  rw [runPrims_cons]
  obtain ⟨r1, f1, z1⟩ := prim_const_sem M shT0 19 (by clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M (.const shT0 19) = M1 at r1 f1 z1 ⊢
  rw [runPrims_cons]
  obtain ⟨r2, f2, z2⟩ := prim_op_sem M1 .mul ySr shBlk shT0 (by rw [z1]; clear * - hs; unfold ySr regs at *; omega)
  rw [XOp.eval, f1 shBlk (by decide), hBlk, r1, show (19 : Word) = toWord 19 from rfl, toWord_mul'] at r2
  generalize Prim.run M1 (.op .mul ySr shBlk shT0) = M2 at r2 f2 z2 ⊢
  rw [runPrims_cons]
  obtain ⟨r3, f3, z3⟩ := prim_const_sem M2 shT0 (toWord (hZ + 48)) (by rw [z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M2 (.const shT0 (toWord (hZ + 48))) = M3 at r3 f3 z3 ⊢
  rw [runPrims_cons]
  obtain ⟨r4, f4, z4⟩ := prim_op_sem M3 .add ySr ySr shT0 (by rw [z3, z2, z1]; clear * - hs; unfold ySr regs at *; omega)
  rw [XOp.eval, f3 ySr (by decide), r2, r3, toWord_add] at r4
  generalize Prim.run M3 (.op .add ySr ySr shT0) = M4 at r4 f4 z4 ⊢
  rw [runPrims_cons]
  obtain ⟨r5, f5, z5⟩ := prim_const_sem M4 yStr 1 (by rw [z4, z3, z2, z1]; clear * - hs; unfold yStr regs at *; omega)
  generalize Prim.run M4 (.const yStr 1) = M5 at r5 f5 z5 ⊢
  rw [runPrims_cons, runPrims_nil]
  obtain ⟨r6, f6, _⟩ := prim_const_sem M5 yDs (toWord hTmp) (by rw [z5, z4, z3, z2, z1]; clear * - hs; unfold yDs regs at *; omega)
  refine ⟨(f6 ySr (by decide)).trans ((f5 ySr (by decide)).trans (r4.trans (congrArg toWord (by clear * -; ring)))),
    (f6 yStr (by decide)).trans r5, r6, fun r h1 h2 h3 h4 => ?_⟩
  rw [f6 r h4, f5 r h3, f4 r h2, f3 r h1, f2 r h2, f1 r h1]

private theorem evalPsiOuterBlk2_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) {a : ℕ}
    (hBlk : rd s.M shBlk = toWord a) :
    let blk := XIR.blk [.const shT0 (toWord hPsiStr), .op .mul shBase shBlk shT0,
      .const shT0 (toWord hPsi0), .op .add shBase shBase shT0,
      .const shT0 8, .op .mul shU0 shBlk shT0,
      .const shT0 (toWord (hZ + 16)), .op .add shU0 shU0 shT0,
      .const yV 0, .op .or yDs shBase shBase, .const yN (toWord (2 ^ 25))]
    rd (semXIR I blk s).M shBase = toWord (hPsi a) ∧
    rd (semXIR I blk s).M shU0 = toWord (hZ + 16 + 8 * a) ∧
    rd (semXIR I blk s).M yV = 0 ∧
    rd (semXIR I blk s).M yDs = toWord (hPsi a) ∧
    rd (semXIR I blk s).M yN = toWord (2 ^ 25) ∧
    (∀ r, r ≠ shT0 → r ≠ shBase → r ≠ shU0 → r ≠ yV → r ≠ yDs → r ≠ yN → rd (semXIR I blk s).M r = rd s.M r) := by
  dsimp only; rw [sem_blk]
  generalize s.M = M at hs hBlk ⊢
  rw [runPrims_cons]
  obtain ⟨r1, f1, z1⟩ := prim_const_sem M shT0 (toWord hPsiStr) (by clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M (.const shT0 (toWord hPsiStr)) = M1 at r1 f1 z1 ⊢
  rw [runPrims_cons]
  obtain ⟨r2, f2, z2⟩ := prim_op_sem M1 .mul shBase shBlk shT0 (by rw [z1]; clear * - hs; unfold shBase regs at *; omega)
  rw [XOp.eval, f1 shBlk (by decide), hBlk, r1, toWord_mul'] at r2
  generalize Prim.run M1 (.op .mul shBase shBlk shT0) = M2 at r2 f2 z2 ⊢
  rw [runPrims_cons]
  obtain ⟨r3, f3, z3⟩ := prim_const_sem M2 shT0 (toWord hPsi0) (by rw [z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M2 (.const shT0 (toWord hPsi0)) = M3 at r3 f3 z3 ⊢
  rw [runPrims_cons]
  obtain ⟨r4, f4, z4⟩ := prim_op_sem M3 .add shBase shBase shT0 (by rw [z3, z2, z1]; clear * - hs; unfold shBase regs at *; omega)
  rw [XOp.eval, f3 shBase (by decide), r2, r3, toWord_add] at r4
  generalize Prim.run M3 (.op .add shBase shBase shT0) = M4 at r4 f4 z4 ⊢
  rw [runPrims_cons]
  obtain ⟨r5, f5, z5⟩ := prim_const_sem M4 shT0 8 (by rw [z4, z3, z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M4 (.const shT0 8) = M5 at r5 f5 z5 ⊢
  rw [runPrims_cons]
  obtain ⟨r6, f6, z6⟩ := prim_op_sem M5 .mul shU0 shBlk shT0 (by rw [z5, z4, z3, z2, z1]; clear * - hs; unfold shU0 regs at *; omega)
  rw [XOp.eval, f5 shBlk (by decide), f4 shBlk (by decide), f3 shBlk (by decide), f2 shBlk (by decide), f1 shBlk (by decide), hBlk, r5,
    show (8 : Word) = toWord 8 from rfl, toWord_mul'] at r6
  generalize Prim.run M5 (.op .mul shU0 shBlk shT0) = M6 at r6 f6 z6 ⊢
  rw [runPrims_cons]
  obtain ⟨r7, f7, z7⟩ := prim_const_sem M6 shT0 (toWord (hZ + 16)) (by rw [z6, z5, z4, z3, z2, z1]; clear * - hs; unfold shT0 regs at *; omega)
  generalize Prim.run M6 (.const shT0 (toWord (hZ + 16))) = M7 at r7 f7 z7 ⊢
  rw [runPrims_cons]
  obtain ⟨r8, f8, z8⟩ := prim_op_sem M7 .add shU0 shU0 shT0 (by rw [z7, z6, z5, z4, z3, z2, z1]; clear * - hs; unfold shU0 regs at *; omega)
  rw [XOp.eval, f7 shU0 (by decide), r6, r7, toWord_add] at r8
  generalize Prim.run M7 (.op .add shU0 shU0 shT0) = M8 at r8 f8 z8 ⊢
  rw [runPrims_cons]
  obtain ⟨r9, f9, z9⟩ := prim_const_sem M8 yV 0 (by rw [z8, z7, z6, z5, z4, z3, z2, z1]; clear * - hs; unfold yV regs at *; omega)
  generalize Prim.run M8 (.const yV 0) = M9 at r9 f9 z9 ⊢
  rw [runPrims_cons]
  obtain ⟨r10, f10, z10⟩ := prim_op_sem M9 .or yDs shBase shBase (by rw [z9, z8, z7, z6, z5, z4, z3, z2, z1]; clear * - hs; unfold yDs regs at *; omega)
  rw [XOp.eval, BitVec.or_self, f9 shBase (by decide), f8 shBase (by decide), f7 shBase (by decide),
    f6 shBase (by decide), f5 shBase (by decide), r4] at r10
  generalize Prim.run M9 (.op .or yDs shBase shBase) = M10 at r10 f10 z10 ⊢
  rw [runPrims_cons, runPrims_nil]
  obtain ⟨r11, f11, _⟩ := prim_const_sem M10 yN (toWord (2 ^ 25)) (by rw [z10, z9, z8, z7, z6, z5, z4, z3, z2, z1]; clear * - hs; unfold yN regs at *; omega)
  have hBaseEq : toWord (a * hPsiStr + hPsi0) = toWord (hPsi a) := congrArg toWord (by unfold hPsi; ring)
  have hU0Eq : toWord (a * 8 + (hZ + 16)) = toWord (hZ + 16 + 8 * a) := congrArg toWord (by ring)
  refine ⟨(f11 shBase (by decide)).trans ((f10 shBase (by decide)).trans ((f9 shBase (by decide)).trans ((f8 shBase (by decide)).trans
      ((f7 shBase (by decide)).trans ((f6 shBase (by decide)).trans ((f5 shBase (by decide)).trans (r4.trans hBaseEq))))))),
    (f11 shU0 (by decide)).trans ((f10 shU0 (by decide)).trans ((f9 shU0 (by decide)).trans (r8.trans hU0Eq))),
    (f11 yV (by decide)).trans ((f10 yV (by decide)).trans r9),
    (f11 yDs (by decide)).trans (r10.trans hBaseEq), r11,
    fun r h1 h2 h3 h4 h5 h6 => by
      rw [f11 r h6, f10 r h5, f9 r h4, f8 r h3, f7 r h1, f6 r h3, f5 r h1, f4 r h2, f3 r h1, f2 r h2, f1 r h1]⟩

private theorem writesRegLT_of_allBelow {b : ℕ} : ∀ {P : XIR}, Lvm6.FD.AllBelow b P → writesRegLT b P = true
  | .blk ps, h => List.all_eq_true.mpr fun p hp => decide_eq_true (h p hp)
  | .load _ _, h => decide_eq_true h
  | .store _ _, h => decide_eq_true h
  | .input _ _, h => decide_eq_true h
  | .out _, _ => rfl
  | .seq _ _, ⟨h1, h2⟩ => (Bool.and_eq_true _ _).mpr ⟨writesRegLT_of_allBelow h1, writesRegLT_of_allBelow h2⟩
  | .ite _ _ _, ⟨h1, h2⟩ => (Bool.and_eq_true _ _).mpr ⟨writesRegLT_of_allBelow h1, writesRegLT_of_allBelow h2⟩
  | .loopK _ _ _ _, ⟨h1, h2, h3⟩ => by
    simp only [writesRegLT, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, writesRegLT_of_allBelow h3⟩
  | .loopT _ _ _ _, ⟨h1, h2⟩ => by
    simp only [writesRegLT, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, writesRegLT_of_allBelow h2⟩

private theorem evalPsi_sub_wf_lt :
    wellFormed (zeroIR 8192 hTmp) = true ∧ writesRegLT 208 (zeroIR 8192 hTmp) = true ∧
    wellFormed (mcpLoop 19) = true ∧ writesRegLT 208 (mcpLoop 19) = true ∧
    wellFormed (fwd2NIR 26 13 hTb) = true ∧ writesRegLT 208 (fwd2NIR 26 13 hTb) = true ∧
    wellFormed (bfly2NIR 26 13 hTb) = true ∧ writesRegLT 208 (bfly2NIR 26 13 hTb) = true ∧
    wellFormed (fwd2NIR 26 25 hTb) = true ∧ writesRegLT 208 (fwd2NIR 26 25 hTb) = true :=
  ⟨(wellFormed_iff _).2 (wf_zeroIR 8192 hTmp),
   writesRegLT_of_allBelow (Lvm6.FD.allBelow_mono (by decide) (Lvm6.X.allBelow_zeroIR 8192 hTmp)),
   (wellFormed_iff _).2 (Lvm6.X.wf_mcpLoop 19),
   writesRegLT_of_allBelow (Lvm6.FD.allBelow_mono (by decide) (Lvm6.X.allBelow_mcpLoop 19)),
   (wellFormed_iff _).2 (Subfield32.NTT.wf_fwd2NIR 26 13 hTb),
   writesRegLT_of_allBelow (Lvm6.FD.allBelow_mono (by decide) (Subfield32.Frame.allBelow_fwd2NIR 26 13 hTb)),
   (wellFormed_iff _).2 (Subfield32.NTT.wf_bfly2NIR 26 13 hTb),
   writesRegLT_of_allBelow (Lvm6.FD.allBelow_mono (by decide) (Subfield32.Frame.allBelow_bfly2NIR 26 13 hTb)),
   (wellFormed_iff _).2 (Subfield32.NTT.wf_fwd2NIR 26 25 hTb),
   writesRegLT_of_allBelow (Lvm6.FD.allBelow_mono (by decide) (Subfield32.Frame.allBelow_fwd2NIR 26 25 hTb))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem evalPsiOuterBody_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {ζ : E2} {Z : ℕ → E2} {a : ℕ} (ha : a < 4)
    (hsz : hPsi 3 + 2 ^ 25 ≤ s.M.size)
    (hBlk : rd s.M shBlk = toWord a)
    (hTbV : ∀ v < 26, ∀ i < 26, rdK s.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0)
    (hSgV : ∀ j < 8192, rdK s.M (hSg + j) = (novelX point 1024).eval (point j))
    (hOrb : ∀ k < 4, rdE2 s.M (hZ + 2 * k) = frobOrb ζ k)
    (hW : ∀ k < 4, rdE2 s.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k)
    (hMask : ∀ l < 19, rdK s.M (hZ + 48 + 19 * a + l) = maskCoeff Z a l) :
    (∀ P : Polynomial BF64, P.degree < (8192 : ℕ) →
      (∀ j < 8192, P.eval (point j) =
        psiPointFormula ζ a ((novelX point 1024).eval (point j)) (encN point (fun l : Fin 19 => maskCoeff Z a l.val) j)) →
      ∀ p < 2 ^ 25, rdK (semXIR I evalPsiOuterBody s).M (hPsi a + p) = P.eval (point p)) ∧
    rd (semXIR I evalPsiOuterBody s).M shBlk = toWord (a + 1) ∧
    Inv (semXIR I evalPsiOuterBody s).M ∧
    (semXIR I evalPsiOuterBody s).M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hTmp ∨ hTmp + 8192 ≤ x) → (x < hPsi a ∨ hPsi a + 2 ^ 25 ≤ x) →
      rd (semXIR I evalPsiOuterBody s).M x = rd s.M x := by
  have hE2 := @rdE2_eq_of_rd
  have hPsiLe : hPsi a + 2 ^ 25 ≤ s.M.size := le_trans (by clear * - ha; unfold hPsi hPsi0 hPsiStr; omega) hsz
  have hTmpLe : hTmp + 8192 ≤ s.M.size := le_trans (by decide) hsz
  obtain ⟨hZeroWF', hZeroLT, hMcpWF', hMcpLT, hFwd13WF', hFwd13LT, hBfly13WF', hBfly13LT, hFwd23WF', hFwd23LT⟩ := evalPsi_sub_wf_lt
  have hZeroWF : WF (zeroIR 8192 hTmp) := (wellFormed_iff _).1 hZeroWF'
  have hMcpWF : WF (mcpLoop 19) := (wellFormed_iff _).1 hMcpWF'
  have hFwd13WF : WF (fwd2NIR 26 13 hTb) := (wellFormed_iff _).1 hFwd13WF'
  have hBfly13WF : WF (bfly2NIR 26 13 hTb) := (wellFormed_iff _).1 hBfly13WF'
  have hFwd23WF : WF (fwd2NIR 26 25 hTb) := (wellFormed_iff _).1 hFwd23WF'
  rw [evalPsiOuterBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
    semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- 1. `zeroIR 8192 hTmp`
  obtain ⟨z1, hf1, hM1⟩ := zeroIR_sem (n := 8192) (dst := hTmp) I s hM (by decide) (by decide) (by decide) hTmpLe
  have hz1 : (semXIR I (zeroIR 8192 hTmp) s).M.size = s.M.size := size_sem ..
  have hBlk1 : rd (semXIR I (zeroIR 8192 hTmp) s).M shBlk = toWord a :=
    (frame_of_writesRegLT I _ s hZeroWF hM hZeroLT (by decide) (by decide)).trans hBlk
  generalize semXIR I (zeroIR 8192 hTmp) s = s1 at z1 hf1 hM1 hz1 hBlk1 ⊢
  -- 2. set `ySr, yStr, yDs`
  let blk2 := XIR.blk [.const shT0 19, .op .mul ySr shBlk shT0,
    .const shT0 (toWord (hZ + 48)), .op .add ySr ySr shT0,
    .const yStr 1, .const yDs (toWord hTmp)]
  have hM2 := inv_sem (P := blk2) I (wf_blk_of (by decide)) hM1
  have hz2 : (semXIR I blk2 s1).M.size = s.M.size := (size_sem ..).trans hz1
  obtain ⟨hSr2, hStr2, hDs2, hf2⟩ := evalPsiOuterBlk1_sem I s1 hM1.1 hBlk1
  generalize semXIR I blk2 s1 = s2 at hM2 hz2 hSr2 hStr2 hDs2 hf2 ⊢
  -- 3. `mcpLoop 19`
  obtain ⟨mc3, hf3, hM3⟩ := mcpLoop_sem (n := 19) (src := hZ + 48 + 19 * a) (str := 1) (dst := hTmp) I s2 hM2
    (by decide) (by clear * - ha; unfold hZ; omega) (by decide) (by decide) (by rw [hz2]; exact le_trans (by decide) hTmpLe)
    (fun i hi => Or.inr (by clear * - ha hi; unfold hZ hTmp; omega))
    (fun i _ => by clear * -; unfold regs hZ; omega) hSr2 hDs2 hStr2
  have hz3 : (semXIR I (mcpLoop 19) s2).M.size = s.M.size := (size_sem ..).trans hz2
  have hBlk3 : rd (semXIR I (mcpLoop 19) s2).M shBlk = toWord a :=
    (frame_of_writesRegLT I _ s2 hMcpWF hM2 hMcpLT (by decide) (by decide)).trans
      ((hf2 shBlk (by decide) (by decide) (by decide) (by decide)).trans hBlk1)
  generalize semXIR I (mcpLoop 19) s2 = s3 at mc3 hf3 hM3 hz3 hBlk3 ⊢
  -- 4. `rA0 := hTmp` ; `fwd2NIR 26 13 hTb`
  have hM4 := inv_sem (P := .blk [.const rA0 (toWord hTmp)]) I (wf_blk_of (by decide)) hM3
  have hz4 : (semXIR I (.blk [.const rA0 (toWord hTmp)]) s3).M.size = s.M.size := (size_sem ..).trans hz3
  have hrA4 : rd (semXIR I (.blk [.const rA0 (toWord hTmp)]) s3).M rA0 = toWord hTmp := by
    have hs3 := hM3.1; simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by clear * - hs3; unfold rA0 regs at *; omega)
  have hf4 : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord hTmp)]) s3).M r = rd s3.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.const rA0 (toWord hTmp)]) s3 = s4 at hM4 hz4 hrA4 hf4 ⊢
  have fr4 : ∀ x, regs ≤ x → (x < hTmp ∨ hTmp + 8192 ≤ x) → rd s4.M x = rd s.M x := fun x hx hOut => by
    rw [hf4 x (by clear * - hx; unfold rA0 regs at *; omega),
      hf3 x (keepC_of_regs hx) (hOut.imp id fun h => le_trans (by decide) h),
      hf2 x (by clear * - hx; unfold shT0 regs at *; omega) (by clear * - hx; unfold ySr regs at *; omega)
        (by clear * - hx; unfold yStr regs at *; omega) (by clear * - hx; unfold yDs regs at *; omega),
      hf1 x hx hOut]
  let cMask : Fin (2 ^ 13) → BF64 := fun k => if k.val < 19 then maskCoeff Z a k.val else 0
  have hTmp4 : ∀ i < 2 ^ 13, rdK s4.M (hTmp + i) = if hi : i < 2 ^ 13 then cMask ⟨i, hi⟩ else 0 := by
    intro i hi
    rw [dite_eq_left hi, rdK_eq (hf4 _ (by clear * -; unfold rA0 hTmp; omega))]
    by_cases hi15 : i < 19
    · dsimp only [cMask]; rw [ite_eq_left hi15, rdK_eq (mc3 i hi15), Nat.one_mul,
        rdK_eq (hf2 _ (by clear * -; unfold shT0 hZ; omega) (by clear * -; unfold ySr hZ; omega) (by clear * -; unfold yStr hZ; omega) (by clear * -; unfold yDs hZ; omega)),
        rdK_eq (hf1 _ (by clear * -; unfold regs hZ; omega) (Or.inr (by clear * -; unfold hZ hTmp; omega)))]
      exact hMask i hi15
    · dsimp only [cMask]; rw [ite_eq_right hi15, rdK,
        hf3 _ (keepC_of_regs (by clear * -; unfold regs hTmp; omega)) (Or.inr (by clear * - hi15; omega)),
        hf2 _ (by clear * -; unfold shT0 hTmp; omega) (by clear * -; unfold ySr hTmp; omega) (by clear * -; unfold yStr hTmp; omega) (by clear * -; unfold yDs hTmp; omega),
        z1 i hi]
      rfl
  obtain ⟨fw5, hf5, hM5⟩ := fwd2NIR_sem (N := 26) (A := hTmp) (tb := hTb) (ℓ := 13)
    (Y := fun i => if hi : i < 2 ^ 13 then cMask ⟨i, hi⟩ else 0) I s4 hM4 (by decide) (by decide) (by decide) (by decide)
    (by rw [hz4]; exact hTmpLe) (by decide) (by decide) (Or.inl (by decide)) hrA4
    (fun v hv i hi => (rdK_eq (fr4 _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hTmp; omega)))).trans (hTbV v hv i hi))
    hTmp4
  have hz5 : (semXIR I (fwd2NIR 26 13 hTb) s4).M.size = s.M.size := (size_sem ..).trans hz4
  have hBlk5 : rd (semXIR I (fwd2NIR 26 13 hTb) s4).M shBlk = toWord a :=
    (frame_of_writesRegLT I _ s4 hFwd13WF hM4 hFwd13LT (by decide) (by decide)).trans
      ((hf4 shBlk (by decide)).trans hBlk3)
  have hMaskEval5 : ∀ j < 8192, rdK (semXIR I (fwd2NIR 26 13 hTb) s4).M (hTmp + j) =
      encN point (fun l : Fin 19 => maskCoeff Z a l.val) j := by
    intro j hj
    rw [fw5 j hj, fwdRun_enc point_xor (point_injOn_N (by decide : 26 ≤ 64)) (m := 13) (n := 13) le_rfl (by decide) cMask _ (fun _ => rfl) hj]
    unfold encN
    rw [Fin.sum_univ_eq_sum_range (fun x => (if x < 19 then maskCoeff Z a x else 0) * algebraMap BF64 BF64 ((novelX point x).eval (point j))),
      Fin.sum_univ_eq_sum_range (fun x => maskCoeff Z a x * algebraMap BF64 BF64 ((novelX point x).eval (point j))),
      ← Finset.sum_range_add_sum_Ico _ (by decide : 19 ≤ 2 ^ 13),
      Finset.sum_eq_zero (s := Finset.Ico 19 (2 ^ 13)) (fun x hx => by
        rw [ite_eq_right (by have := (Finset.mem_Ico.1 hx).1; omega), zero_mul]), add_zero]
    exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (Finset.mem_range.1 hx)]
  generalize semXIR I (fwd2NIR 26 13 hTb) s4 = s5 at fw5 hf5 hM5 hz5 hBlk5 hMaskEval5 ⊢
  have fr5 : ∀ x, regs ≤ x → (x < hTmp ∨ hTmp + 8192 ≤ x) → rd s5.M x = rd s.M x :=
    fun x hx hOut => (hf5 x hx hOut).trans (fr4 x hx hOut)
  -- 5. Setup `shBase, shU0, yV, yDs, yN` and `zeroLoop (2^25)` on `hPsi a`
  let blk6 := XIR.blk [.const shT0 (toWord hPsiStr), .op .mul shBase shBlk shT0,
    .const shT0 (toWord hPsi0), .op .add shBase shBase shT0,
    .const shT0 8, .op .mul shU0 shBlk shT0,
    .const shT0 (toWord (hZ + 16)), .op .add shU0 shU0 shT0,
    .const yV 0, .op .or yDs shBase shBase, .const yN (toWord (2 ^ 25))]
  have hM6 := inv_sem (P := blk6) I (wf_blk_of (by decide)) hM5
  have hz6 : (semXIR I blk6 s5).M.size = s.M.size := (size_sem ..).trans hz5
  obtain ⟨hBase6, hU06, hV6, hDs6, hN6, hf6⟩ := evalPsiOuterBlk2_sem I s5 hM5.1 hBlk5
  generalize semXIR I blk6 s5 = s6 at hM6 hz6 hBase6 hU06 hV6 hDs6 hN6 hf6 ⊢
  obtain ⟨z7, hf7, hrf7, hM7⟩ := zeroLoop_sem (n := 2 ^ 25) (dst := hPsi a) I s6 hM6
    (by decide) (by clear * -; unfold regs hPsi hPsi0; omega) (by clear * - ha; unfold hPsi hPsi0 hPsiStr; omega)
    (by rw [hz6]; exact hPsiLe) hV6 hDs6 hN6
  have hz7 : (semXIR I (.loopK yC yN (toWord (2 ^ 25)) zeroBody) s6).M.size = s.M.size := (size_sem ..).trans hz6
  generalize semXIR I (.loopK yC yN (toWord (2 ^ 25)) zeroBody) s6 = s7 at z7 hf7 hrf7 hM7 hz7 ⊢
  -- 6. Init `shJ := 0, shN1 := 8192` and run `loopK 8192 evalPsiPointBody`
  have hM8 := inv_sem (P := .blk [.const shJ 0, .const shN1 8192]) I (wf_blk_of (by decide)) hM7
  have hz8 : (semXIR I (.blk [.const shJ 0, .const shN1 8192]) s7).M.size = s.M.size := (size_sem ..).trans hz7
  have hr8 : rd (semXIR I (.blk [.const shJ 0, .const shN1 8192]) s7).M shJ = toWord 0 ∧
      rd (semXIR I (.blk [.const shJ 0, .const shN1 8192]) s7).M shN1 = toWord 8192 := by
    have hs7 := hM7.1; simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact ⟨by rw [rd_set_ne (by decide), rd_set_self (by clear * - hs7; unfold shJ regs at *; omega)]; rfl,
           by rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs7; unfold shN1 regs at *; omega)]; rfl⟩
  have hf8 : ∀ r, r ≠ shJ → r ≠ shN1 → rd (semXIR I (.blk [.const shJ 0, .const shN1 8192]) s7).M r = rd s7.M r := fun r h1 h2 => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I (.blk [.const shJ 0, .const shN1 8192]) s7 = s8 at hM8 hz8 hr8 hf8 ⊢
  have fr8_s5 : ∀ x, regs ≤ x → (x < hPsi a ∨ hPsi a + 2 ^ 25 ≤ x) → rd s8.M x = rd s5.M x := fun x hx hOut => by
    rw [hf8 x (by clear * - hx; unfold shJ regs at *; omega) (by clear * - hx; unfold shN1 regs at *; omega),
      hf7 x hx hOut, hf6 x (by clear * - hx; unfold shT0 regs at *; omega) (by clear * - hx; unfold shBase regs at *; omega)
        (by clear * - hx; unfold shU0 regs at *; omega) (by clear * - hx; unfold yV regs at *; omega)
        (by clear * - hx; unfold yDs regs at *; omega) (by clear * - hx; unfold yN regs at *; omega)]
  let Q : ℕ → St → Prop := fun j st =>
    Inv st.M ∧ st.M.size = s.M.size ∧ rd st.M shJ = toWord j ∧
    rd st.M shBase = toWord (hPsi a) ∧ rd st.M shU0 = toWord (hZ + 16 + 8 * a) ∧ rd st.M shBlk = toWord a ∧
    (∀ k < j, rdK st.M (hPsi a + k) =
      psiPointFormula ζ a ((novelX point 1024).eval (point k)) (encN point (fun l : Fin 19 => maskCoeff Z a l.val) k)) ∧
    (∀ k, j ≤ k → k < 2 ^ 25 → rd st.M (hPsi a + k) = 0) ∧
    (∀ x, regs ≤ x → (x < hPsi a ∨ hPsi a + 2 ^ 25 ≤ x) → rd st.M x = rd s5.M x)
  have hQ0 : Q 0 ⟨entryK shC1 shN1 (toWord 8192) s8.M, s8.o⟩ := by
    refine ⟨inv_entryK hM8 (by decide), (size_entryK ..).trans hz8,
      (entryK_frame _ (by decide) (by decide)).trans hr8.1,
      (entryK_frame _ (by decide) (by decide)).trans ((hf8 shBase (by decide) (by decide)).trans ((hrf7 shBase (by decide) (by decide)).trans hBase6)),
      (entryK_frame _ (by decide) (by decide)).trans ((hf8 shU0 (by decide) (by decide)).trans ((hrf7 shU0 (by decide) (by decide)).trans hU06)),
      (entryK_frame _ (by decide) (by decide)).trans ((hf8 shBlk (by decide) (by decide)).trans ((hrf7 shBlk (by decide) (by decide)).trans
        ((hf6 shBlk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlk5))),
      fun _ hk => absurd hk (by omega),
      fun k _ hk => (entryK_frame _ (by clear * -; unfold shC1 hPsi hPsi0; omega) (by clear * -; unfold cTmp hPsi hPsi0; omega)).trans
        ((hf8 _ (by clear * -; unfold shJ hPsi hPsi0; omega) (by clear * -; unfold shN1 hPsi hPsi0; omega)).trans (z7 k hk)),
      fun x hx hOut => (entryK_frame _ (by clear * - hx; unfold shC1 regs at *; omega) (by clear * - hx; unfold cTmp regs at *; omega)).trans (fr8_s5 x hx hOut)⟩
  have hStepQ : ∀ j st, j < 8192 → Q j st → Q (j + 1) (decS shC1 (semXIR I evalPsiPointBody st)) := by
    intro j st hj ⟨hMj, hzj, hJj, hBasej, hU0j, hBlkj, hDonej, hZeroj, hFrj⟩
    have hZ_out : ∀ x, hZ ≤ x → x < hZ + 128 → rd st.M x = rd s.M x := fun x h1 h2 =>
      (hFrj x (by clear * - h1; unfold regs hZ at *; omega) (Or.inl (by clear * - h2; unfold hZ hPsi hPsi0 at *; omega))).trans
        (fr5 x (by clear * - h1; unfold regs hZ at *; omega) (Or.inr (by clear * - h1; unfold hZ hTmp at *; omega)))
    obtain ⟨vPt, hJ', hBase', hU0', hBlk', hMj', hzj', hFrj'⟩ := evalPsiPointBody_sem (ζ := ζ) I st hMj ha hj
      (by rw [hzj]; exact hPsiLe) hJj hBasej hU0j
      (fun k hk => (hE2 (hZ_out _ (by clear * - hk; omega) (by clear * - hk; omega)) (hZ_out _ (by clear * - hk; omega) (by clear * - hk; omega))).trans (hOrb k hk))
      (fun k hk => (hE2 (hZ_out _ (by clear * - ha hk; omega) (by clear * - ha hk; omega)) (hZ_out _ (by clear * - ha hk; omega) (by clear * - ha hk; omega))).trans (hW k hk))
    have hSg_j : rdK st.M (hSg + j) = (novelX point 1024).eval (point j) := by
      rw [rdK_eq ((hFrj _ (by clear * -; unfold regs hSg; omega) (Or.inl (by clear * - hj; unfold hSg hPsi hPsi0; omega))).trans
        (fr5 _ (by clear * -; unfold regs hSg; omega) (Or.inl (by clear * - hj; unfold hSg hTmp; omega))))]
      exact hSgV j hj
    have hTmp_j : rdK st.M (hTmp + j) = encN point (fun l : Fin 19 => maskCoeff Z a l.val) j := by
      rw [rdK_eq (hFrj _ (by clear * -; unfold regs hTmp; omega) (Or.inl (by clear * - hj; unfold hTmp hPsi hPsi0; omega)))]
      exact hMaskEval5 j hj
    rw [hSg_j, hTmp_j] at vPt
    generalize semXIR I evalPsiPointBody st = st' at vPt hJ' hBase' hU0' hBlk' hMj' hzj' hFrj' ⊢
    refine ⟨inv_decS hMj' (by decide), (size_decS ..).trans (hzj'.trans hzj),
      (rd_decS (by decide) _).trans hJ', (rd_decS (by decide) _).trans hBase',
      (rd_decS (by decide) _).trans hU0', (rd_decS (by decide) _).trans (hBlk'.trans hBlkj),
      fun k hk => ?_, fun k hk1 hk2 => ?_, fun x hx hOut => ?_⟩
    · rw [rdK_eq (rd_decS (by clear * -; unfold shC1 hPsi hPsi0; omega) _)]
      by_cases hkj : k = j
      · subst hkj; exact vPt
      · rw [rdK_eq (hFrj' _ (by clear * -; unfold regs hPsi hPsi0; omega) (by omega))]; exact hDonej k (by omega)
    · rw [rd_decS (by clear * -; unfold shC1 hPsi hPsi0; omega),
        hFrj' _ (by clear * -; unfold regs hPsi hPsi0; omega) (by omega), hZeroj k (by omega) hk2]
    · rw [rd_decS (by clear * - hx; unfold shC1 regs at *; omega),
        hFrj' x hx (by clear * - hOut hj; omega), hFrj x hx hOut]
  have hQfin := loopK_run (K := 8192) I evalPsiPointBody Q s8 hM8 (by decide) (by decide) (by decide) hr8.2
    (by norm_num) hQ0 hStepQ
  have hL8192 : (8192 : Word) = toWord 8192 := rfl
  rw [hL8192] at *
  generalize semXIR I (.loopK shC1 shN1 (toWord 8192) evalPsiPointBody) s8 = s9 at hQfin ⊢
  obtain ⟨hM9, hz9, _, hBase9, _, hBlk9, hPsi9, hZero9, hFr9⟩ := hQfin
  -- 7. `rA0 := shBase` ; `bfly2NIR 26 13 hTb` ; `rA0 := shBase` ; `fwd2NIR 26 25 hTb` ; `shBlk++`
  have hM10 := inv_sem (P := .blk [.op .or rA0 shBase shBase]) I (wf_blk_of (by decide)) hM9
  have hz10 : (semXIR I (.blk [.op .or rA0 shBase shBase]) s9).M.size = s.M.size := (size_sem ..).trans hz9
  have hrA10 : rd (semXIR I (.blk [.op .or rA0 shBase shBase]) s9).M rA0 = toWord (hPsi a) := by
    have hs9 := hM9.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs9; unfold rA0 regs at *; omega), BitVec.or_self, hBase9]
  have hf10 : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.op .or rA0 shBase shBase]) s9).M r = rd s9.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .or rA0 shBase shBase]) s9 = s10 at hM10 hz10 hrA10 hf10 ⊢
  let A_fn : ℕ → BF64 := fun j =>
    psiPointFormula ζ a ((novelX point 1024).eval (point j)) (encN point (fun l : Fin 19 => maskCoeff Z a l.val) j)
  have hTb10 : ∀ v < 26, ∀ i < 26, rdK s10.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0 := fun v hv i hi => by
    rw [rdK_eq ((hf10 _ (by clear * -; unfold rA0 hTb; omega)).trans
      ((hFr9 _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hPsi hPsi0; omega))).trans
        (fr5 _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hTmp; omega)))))]
    exact hTbV v hv i hi
  obtain ⟨bf11, hf11, hM11⟩ := bfly2NIR_sem (N := 26) (A := hPsi a) (tb := hTb) (ℓ := 13) (Y := A_fn) I s10 hM10
    (by decide) (by decide) (by clear * -; unfold regs hPsi hPsi0; omega) (by clear * - ha; unfold hPsi hPsi0 hPsiStr; omega)
    (by rw [hz10]; clear * - hPsiLe; omega) (by decide) (by decide) (Or.inl (by clear * -; unfold hTb hPsi hPsi0; omega))
    hrA10 hTb10 (fun i hi => (rdK_eq (hf10 _ (by clear * -; unfold rA0 hPsi hPsi0; omega))).trans (hPsi9 i hi))
  have hz11 : (semXIR I (bfly2NIR 26 13 hTb) s10).M.size = s.M.size := (size_sem ..).trans hz10
  have hBase11 : rd (semXIR I (bfly2NIR 26 13 hTb) s10).M shBase = toWord (hPsi a) :=
    (frame_of_writesRegLT I _ s10 hBfly13WF hM10 hBfly13LT (by decide) (by decide)).trans ((hf10 shBase (by decide)).trans hBase9)
  have hBlk11 : rd (semXIR I (bfly2NIR 26 13 hTb) s10).M shBlk = toWord a :=
    (frame_of_writesRegLT I _ s10 hBfly13WF hM10 hBfly13LT (by decide) (by decide)).trans ((hf10 shBlk (by decide)).trans hBlk9)
  generalize semXIR I (bfly2NIR 26 13 hTb) s10 = s11 at bf11 hf11 hM11 hz11 hBase11 hBlk11 ⊢
  have hM12 := inv_sem (P := .blk [.op .or rA0 shBase shBase]) I (wf_blk_of (by decide)) hM11
  have hz12 : (semXIR I (.blk [.op .or rA0 shBase shBase]) s11).M.size = s.M.size := (size_sem ..).trans hz11
  have hrA12 : rd (semXIR I (.blk [.op .or rA0 shBase shBase]) s11).M rA0 = toWord (hPsi a) := by
    have hs11 := hM11.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs11; unfold rA0 regs at *; omega), BitVec.or_self, hBase11]
  have hf12 : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.op .or rA0 shBase shBase]) s11).M r = rd s11.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .or rA0 shBase shBase]) s11 = s12 at hM12 hz12 hrA12 hf12 ⊢
  have hY12 : ∀ i < 2 ^ 25, rdK s12.M (hPsi a + i) = if i < 2 ^ 13 then bflyRun point 26 0 13 A_fn i else 0 := by
    intro i hi
    rw [rdK_eq (hf12 _ (by clear * -; unfold rA0 hPsi hPsi0; omega))]
    by_cases hi13 : i < 2 ^ 13
    · rw [ite_eq_left hi13]; exact bf11 i hi13
    · rw [ite_eq_right hi13, rdK,
        hf11 _ (by clear * -; unfold regs hPsi hPsi0; omega) (Or.inr (by clear * - hi13; omega)),
        hf10 _ (by clear * -; unfold rA0 hPsi hPsi0; omega), hZero9 i (by clear * - hi13; omega) hi]
      rfl
  obtain ⟨fw13, hf13, hM13⟩ := fwd2NIR_sem (N := 26) (A := hPsi a) (tb := hTb) (ℓ := 25)
    (Y := fun i => if i < 2 ^ 13 then bflyRun point 26 0 13 A_fn i else 0) I s12 hM12
    (by decide) (by decide) (by clear * -; unfold regs hPsi hPsi0; omega) (by clear * - ha; unfold hPsi hPsi0 hPsiStr; omega)
    (by rw [hz12]; exact hPsiLe) (by decide) (by decide) (Or.inl (by clear * -; unfold hTb hPsi hPsi0; omega))
    hrA12
    (fun v hv i hi => (rdK_eq ((hf12 _ (by clear * -; unfold rA0 hTb; omega)).trans
      (hf11 _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hPsi hPsi0; omega))))).trans (hTb10 v hv i hi))
    hY12
  have hz13 : (semXIR I (fwd2NIR 26 25 hTb) s12).M.size = s.M.size := (size_sem ..).trans hz12
  have hBlk13 : rd (semXIR I (fwd2NIR 26 25 hTb) s12).M shBlk = toWord a :=
    (frame_of_writesRegLT I _ s12 hFwd23WF hM12 hFwd23LT (by decide) (by decide)).trans ((hf12 shBlk (by decide)).trans hBlk11)
  generalize semXIR I (fwd2NIR 26 25 hTb) s12 = s13 at fw13 hf13 hM13 hz13 hBlk13 ⊢
  have hM14 := inv_sem (P := .blk [.op .add shBlk shBlk cOne]) I (wf_blk_of (by decide)) hM13
  have hz14 : (semXIR I (.blk [.op .add shBlk shBlk cOne]) s13).M.size = s.M.size := (size_sem ..).trans hz13
  have hBlk14 : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) s13).M shBlk = toWord (a + 1) := by
    have hs13 := hM13.1; simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by clear * - hs13; unfold shBlk regs at *; omega), hBlk13,
      show rd s13.M cOne = toWord 1 from hM13.2 0 (by decide), toWord_add]
  have hf14 : ∀ r, r ≠ shBlk → rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) s13).M r = rd s13.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.op .add shBlk shBlk cOne]) s13 = s14 at hM14 hz14 hBlk14 hf14 ⊢
  refine ⟨fun P hdeg hPag p hp => ?_, hBlk14, hM14, hz14, fun x hx hTmpOut hPsiOut => ?_⟩
  · rw [rdK_eq (hf14 _ (by clear * -; unfold shBlk hPsi hPsi0; omega)), fw13 p hp]
    exact extend_eval_any (N := 26) (m := 13) (n := 25) (by decide) (by decide) (by decide) P hdeg A_fn
      (fun j hj => (hPag j hj).symm) p hp
  · rw [hf14 x (by clear * - hx; unfold shBlk regs at *; omega), hf13 x hx hPsiOut,
      hf12 x (by clear * - hx; unfold rA0 regs at *; omega),
      hf11 x hx (by clear * - hPsiOut; omega),
      hf10 x (by clear * - hx; unfold rA0 regs at *; omega),
      hFr9 x hx hPsiOut, fr5 x hx hTmpOut]

private theorem hPsi_sub {a x : ℕ} (ha : a < 4) :
    (x < hPsi 0 ∨ hPsi 3 + 2 ^ 25 ≤ x) → (x < hPsi a ∨ hPsi a + 2 ^ 25 ≤ x) := by
  have hlo : hPsi 0 ≤ hPsi a := by unfold hPsi hPsi0 hPsiStr; omega
  have hhi : hPsi a + 2 ^ 25 ≤ hPsi 3 + 2 ^ 25 :=
    Nat.add_le_add_right (by unfold hPsi hPsi0 hPsiStr; omega) _
  exact fun h => h.imp (fun h1 => lt_of_lt_of_le h1 hlo) (fun h2 => le_trans hhi h2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 500000 in
private theorem evalPsiIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {ζ : E2} {Z : ℕ → E2} (hsz : hPsi 3 + 2 ^ 25 ≤ s.M.size)
    (hTbV : ∀ v < 26, ∀ i < 26, rdK s.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0)
    (hOrb : ∀ k < 4, rdE2 s.M (hZ + 2 * k) = frobOrb ζ k)
    (hW : ∀ a < 4, ∀ k < 4, rdE2 s.M (hZ + 16 + 8 * a + 2 * k) = lagWeight ζ a k)
    (hMask : ∀ a < 4, ∀ l < 19, rdK s.M (hZ + 48 + 19 * a + l) = maskCoeff Z a l) :
    (∀ a < 4, ∀ P : Polynomial BF64, P.degree < (8192 : ℕ) →
      (∀ j < 8192, P.eval (point j) =
        psiPointFormula ζ a ((novelX point 1024).eval (point j)) (encN point (fun l : Fin 19 => maskCoeff Z a l.val) j)) →
      ∀ p < 2 ^ 25, rdK (semXIR I evalPsiIR s).M (hPsi a + p) = P.eval (point p)) ∧
    Inv (semXIR I evalPsiIR s).M ∧
    (semXIR I evalPsiIR s).o = s.o ∧
    (semXIR I evalPsiIR s).M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hSg ∨ hSg + 8192 ≤ x) → (x < hTmp ∨ hTmp + 8192 ≤ x) →
      (x < hPsi 0 ∨ hPsi 3 + 2 ^ 25 ≤ x) → rd (semXIR I evalPsiIR s).M x = rd s.M x := by
  have hE2 := @rdE2_eq_of_rd
  suffices hmain :
      (∀ a < 4, ∀ P : Polynomial BF64, P.degree < (8192 : ℕ) →
        (∀ j < 8192, P.eval (point j) =
          psiPointFormula ζ a ((novelX point 1024).eval (point j)) (encN point (fun l : Fin 19 => maskCoeff Z a l.val) j)) →
        ∀ p < 2 ^ 25, rdK (semXIR I evalPsiIR s).M (hPsi a + p) = P.eval (point p)) ∧
      Inv (semXIR I evalPsiIR s).M ∧
      (semXIR I evalPsiIR s).M.size = s.M.size ∧
      ∀ x, regs ≤ x → (x < hSg ∨ hSg + 8192 ≤ x) → (x < hTmp ∨ hTmp + 8192 ≤ x) →
        (x < hPsi 0 ∨ hPsi 3 + 2 ^ 25 ≤ x) → rd (semXIR I evalPsiIR s).M x = rd s.M x by
    have ho : (semXIR I evalPsiIR s).o = s.o := sem_oF I _ s (by
      have h0 := stepHGlueIR_wf_fixed_out.2.2.2.2.2.2
      simp only [stepHGlueIR, hasOutF, Bool.or_eq_false_iff] at h0
      exact h0.2.2.1)
    exact ⟨hmain.1, hmain.2.1, ho, hmain.2.2.1, hmain.2.2.2⟩
  have hSgLe : hSg + 8192 ≤ s.M.size := le_trans (by decide) hsz
  rw [evalPsiIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- 1. `zeroIR 8192 hSg`
  obtain ⟨z1, hf1, hM1⟩ := zeroIR_sem (n := 8192) (dst := hSg) I s hM (by decide) (by decide) (by decide) hSgLe
  have hz1 : (semXIR I (zeroIR 8192 hSg) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (zeroIR 8192 hSg) s = s1 at z1 hf1 hM1 hz1 ⊢
  -- 2. `M[hSg + 1024] := 1`
  have hM2 := inv_sem (P := .blk [.const shP (toWord (hSg + 1024)), .const shT0 1]) I (wf_blk_of (by decide)) hM1
  have hz2 : (semXIR I (.blk [.const shP (toWord (hSg + 1024)), .const shT0 1]) s1).M.size = s.M.size := (size_sem ..).trans hz1
  have hr2 : rd (semXIR I (.blk [.const shP (toWord (hSg + 1024)), .const shT0 1]) s1).M shP = toWord (hSg + 1024) ∧
      rd (semXIR I (.blk [.const shP (toWord (hSg + 1024)), .const shT0 1]) s1).M shT0 = 1 := by
    have hs1 := hM1.1; simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact ⟨by rw [rd_set_ne (by decide), rd_set_self (by clear * - hs1; unfold shP regs at *; omega)],
           by rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs1; unfold shT0 regs at *; omega)]⟩
  have hf2 : ∀ r, r ≠ shP → r ≠ shT0 → rd (semXIR I (.blk [.const shP (toWord (hSg + 1024)), .const shT0 1]) s1).M r = rd s1.M r := fun r h1 h2 => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I (.blk [.const shP (toWord (hSg + 1024)), .const shT0 1]) s1 = s2 at hM2 hz2 hr2 hf2 ⊢
  obtain ⟨st3, hf3, hM3⟩ := store_sem (p := shP) (v := shT0) (x := hSg + 1024) I s2 hM2 (by decide) (by decide) hr2.1
    (by decide) (by decide) (by rw [hz2]; clear * - hSgLe; omega)
  have hz3 : (semXIR I (.store shP shT0) s2).M.size = s.M.size := (size_sem ..).trans hz2
  generalize semXIR I (.store shP shT0) s2 = s3 at st3 hf3 hM3 hz3 ⊢
  -- 3. `rA0 := hSg` ; `fwd2NIR 26 13 hTb`
  have hM4 := inv_sem (P := .blk [.const rA0 (toWord hSg)]) I (wf_blk_of (by decide)) hM3
  have hz4 : (semXIR I (.blk [.const rA0 (toWord hSg)]) s3).M.size = s.M.size := (size_sem ..).trans hz3
  have hrA4 : rd (semXIR I (.blk [.const rA0 (toWord hSg)]) s3).M rA0 = toWord hSg := by
    have hs3 := hM3.1; simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by clear * - hs3; unfold rA0 regs at *; omega)
  have hf4 : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord hSg)]) s3).M r = rd s3.M r := fun r hr => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; exact rd_set_ne hr.symm
  generalize semXIR I (.blk [.const rA0 (toWord hSg)]) s3 = s4 at hM4 hz4 hrA4 hf4 ⊢
  have fr4 : ∀ x, regs ≤ x → (x < hSg ∨ hSg + 8192 ≤ x) → rd s4.M x = rd s.M x := fun x hx hOut => by
    rw [hf4 x (by clear * - hx; unfold rA0 regs at *; omega),
      hf3 x (by clear * - hOut; omega) (by clear * - hx; unfold cTmp regs at *; omega),
      hf2 x (by clear * - hx; unfold shP regs at *; omega) (by clear * - hx; unfold shT0 regs at *; omega),
      hf1 x hx hOut]
  let cSg : Fin (2 ^ 13) → BF64 := fun k => if k.val = 1024 then 1 else 0
  have hY4 : ∀ i < 2 ^ 13, rdK s4.M (hSg + i) = if hi : i < 2 ^ 13 then cSg ⟨i, hi⟩ else 0 := by
    intro i hi
    rw [dite_eq_left hi, rdK_eq (hf4 _ (by clear * -; unfold rA0 hSg; omega))]
    by_cases h1024 : i = 1024
    · subst h1024; dsimp only [cSg]; rw [ite_eq_left rfl, rdK, st3, hr2.2]; rfl
    · dsimp only [cSg]; rw [ite_eq_right h1024, rdK,
        hf3 _ (by omega) (by clear * -; unfold cTmp hSg; omega),
        hf2 _ (by clear * -; unfold shP hSg; omega) (by clear * -; unfold shT0 hSg; omega), z1 i hi]
      rfl
  obtain ⟨fw5, hf5, hM5⟩ := fwd2NIR_sem (N := 26) (A := hSg) (tb := hTb) (ℓ := 13)
    (Y := fun i => if hi : i < 2 ^ 13 then cSg ⟨i, hi⟩ else 0) I s4 hM4 (by decide) (by decide) (by decide) (by decide)
    (by rw [hz4]; exact hSgLe) (by decide) (by decide) (Or.inl (by decide)) hrA4
    (fun v hv i hi => (rdK_eq (fr4 _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hSg; omega)))).trans (hTbV v hv i hi))
    hY4
  have hz5 : (semXIR I (fwd2NIR 26 13 hTb) s4).M.size = s.M.size := (size_sem ..).trans hz4
  have hSg5 : ∀ j < 8192, rdK (semXIR I (fwd2NIR 26 13 hTb) s4).M (hSg + j) = (novelX point 1024).eval (point j) := by
    intro j hj
    rw [fw5 j hj, fwdRun_enc point_xor (point_injOn_N (by decide : 26 ≤ 64)) (m := 13) (n := 13) le_rfl (by decide) cSg _ (fun _ => rfl) hj]
    unfold encN
    rw [Finset.sum_eq_single (⟨1024, by decide⟩ : Fin (2 ^ 13))]
    · dsimp only [cSg]; rw [ite_eq_left rfl, one_mul]; rfl
    · intro b _ hne; dsimp only [cSg]; rw [ite_eq_right (fun h => hne (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  generalize semXIR I (fwd2NIR 26 13 hTb) s4 = s5 at fw5 hf5 hM5 hz5 hSg5 ⊢
  have fr5 : ∀ x, regs ≤ x → (x < hSg ∨ hSg + 8192 ≤ x) → rd s5.M x = rd s.M x :=
    fun x hx hOut => (hf5 x hx hOut).trans (fr4 x hx hOut)
  -- 4. Init `shBlk := 0, shBlkN := 4` and run `loopK 4 evalPsiOuterBody`
  have hM6 := inv_sem (P := .blk [.const shBlk 0, .const shBlkN 4]) I (wf_blk_of (by decide)) hM5
  have hz6 : (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5).M.size = s.M.size := (size_sem ..).trans hz5
  have hr6 : rd (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5).M shBlk = toWord 0 ∧
      rd (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5).M shBlkN = toWord 4 := by
    have hs5 := hM5.1; simp only [sem_blk, runPrims, List.foldl, Prim.run]
    exact ⟨by rw [rd_set_ne (by decide), rd_set_self (by clear * - hs5; unfold shBlk regs at *; omega)]; rfl,
           by rw [rd_set_self (by simp only [Array.size_setIfInBounds]; clear * - hs5; unfold shBlkN regs at *; omega)]; rfl⟩
  have hf6 : ∀ r, r ≠ shBlk → r ≠ shBlkN → rd (semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5).M r = rd s5.M r := fun r h1 h2 => by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]; rw [rd_set_ne h2.symm, rd_set_ne h1.symm]
  generalize semXIR I (.blk [.const shBlk 0, .const shBlkN 4]) s5 = s6 at hM6 hz6 hr6 hf6 ⊢
  let Pout : ℕ → St → Prop := fun a st =>
    Inv st.M ∧ st.M.size = s.M.size ∧ rd st.M shBlk = toWord a ∧
    (∀ a' < a, ∀ P : Polynomial BF64, P.degree < (8192 : ℕ) →
      (∀ j < 8192, P.eval (point j) =
        psiPointFormula ζ a' ((novelX point 1024).eval (point j)) (encN point (fun l : Fin 19 => maskCoeff Z a' l.val) j)) →
      ∀ p < 2 ^ 25, rdK st.M (hPsi a' + p) = P.eval (point p)) ∧
    ∀ x, regs ≤ x → (x < hTmp ∨ hTmp + 8192 ≤ x) → (x < hPsi 0 ∨ hPsi 3 + 2 ^ 25 ≤ x) → rd st.M x = rd s5.M x
  have hP0 : Pout 0 ⟨entryK shBlkC shBlkN (toWord 4) s6.M, s6.o⟩ := by
    refine ⟨inv_entryK hM6 (by decide), (size_entryK ..).trans hz6,
      (entryK_frame _ (by decide) (by decide)).trans hr6.1,
      fun _ ha => absurd ha (by omega),
      fun x hx _ _ => (entryK_frame _ (by clear * - hx; unfold shBlkC regs at *; omega) (by clear * - hx; unfold cTmp regs at *; omega)).trans
        (hf6 x (by clear * - hx; unfold shBlk regs at *; omega) (by clear * - hx; unfold shBlkN regs at *; omega))⟩
  have hStep : ∀ a st, a < 4 → Pout a st → Pout (a + 1) (decS shBlkC (semXIR I evalPsiOuterBody st)) := by
    intro a st ha ⟨hMa, hza, hBlka, hDonea, hFra⟩
    have hZ_eq : ∀ x, hZ ≤ x → x < hZ + 128 → rd st.M x = rd s.M x := fun x h1 h2 =>
      (hFra x (by clear * - h1; unfold regs hZ at *; omega) (Or.inr (by clear * - h1; unfold hZ hTmp at *; omega)) (Or.inl (by clear * - h2; unfold hZ hPsi hPsi0 at *; omega))).trans
        (fr5 x (by clear * - h1; unfold regs hZ at *; omega) (Or.inr (by clear * - h1; unfold hZ hSg at *; omega)))
    obtain ⟨vPsi, hBlka', hMa', hza', hFra'⟩ := evalPsiOuterBody_sem (ζ := ζ) (Z := Z) I st hMa ha
      (by rw [hza]; exact hsz) hBlka
      (fun v hv i hi => (rdK_eq ((hFra _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hTmp; omega)) (Or.inl (by clear * - hv hi; unfold hTb hPsi hPsi0; omega))).trans
        (fr5 _ (by clear * -; unfold regs hTb; omega) (Or.inl (by clear * - hv hi; unfold hTb hSg; omega))))).trans (hTbV v hv i hi))
      (fun j hj => (rdK_eq (hFra _ (by clear * -; unfold regs hSg; omega) (Or.inl (by clear * - hj; unfold hSg hTmp; omega)) (Or.inl (by clear * - hj; unfold hSg hPsi hPsi0; omega)))).trans (hSg5 j hj))
      (fun k hk => (hE2 (hZ_eq _ (by clear * - hk; omega) (by clear * - hk; omega)) (hZ_eq _ (by clear * - hk; omega) (by clear * - hk; omega))).trans (hOrb k hk))
      (fun k hk => (hE2 (hZ_eq _ (by clear * - ha hk; omega) (by clear * - ha hk; omega)) (hZ_eq _ (by clear * - ha hk; omega) (by clear * - ha hk; omega))).trans (hW a ha k hk))
      (fun l hl => (rdK_eq (hZ_eq _ (by clear * - ha hl; omega) (by clear * - ha hl; omega))).trans (hMask a ha l hl))
    generalize semXIR I evalPsiOuterBody st = st' at vPsi hBlka' hMa' hza' hFra' ⊢
    refine ⟨inv_decS hMa' (by decide), (size_decS ..).trans (hza'.trans hza),
      (rd_decS (by decide) _).trans hBlka', fun a' ha' P hdeg hPag p hp => ?_, fun x hx hTmpOut hPsiOut => ?_⟩
    · rw [rdK_eq (rd_decS (by clear * -; unfold shBlkC hPsi hPsi0; omega) _)]
      by_cases haa : a' = a
      · subst haa; exact vPsi P hdeg hPag p hp
      · rw [rdK_eq (hFra' _ (by clear * -; unfold regs hPsi hPsi0; omega)
          (Or.inr (by clear * -; unfold hTmp hPsi hPsi0; omega))
          (by clear * - ha ha' haa hp; unfold hPsi hPsi0 hPsiStr at *; omega))]
        exact hDonea a' (by omega) P hdeg hPag p hp
    · rw [rd_decS (by clear * - hx; unfold shBlkC regs at *; omega),
        hFra' x hx hTmpOut (hPsi_sub ha hPsiOut),
        hFra x hx hTmpOut hPsiOut]
  have hfin := loopK_run (K := 4) I evalPsiOuterBody Pout s6 hM6 (by decide) (by decide) (by decide) hr6.2
    (by norm_num) hP0 hStep
  have hL4 : (4 : Word) = toWord 4 := rfl
  rw [hL4] at *
  generalize semXIR I (.loopK shBlkC shBlkN (toWord 4) evalPsiOuterBody) s6 = s7 at hfin ⊢
  obtain ⟨hM7, hz7, _, hDone7, hFr7⟩ := hfin
  exact ⟨hDone7, hM7, hz7, fun x hx hSgOut hTmpOut hPsiOut => (hFr7 x hx hTmpOut hPsiOut).trans (fr5 x hx hSgOut)⟩


/- Stage 5. All passing blocks agree, so overwriting an earlier result is harmless. -/
private abbrev Co54 := Fin 65536 → BF64
private def pad54 (c : Co54) (i : ℕ) : BF64 := if h : i < 65536 then c ⟨i,h⟩ else 0
private def win54 (S : List ℕ) (V : ℕ → E2) (r i : Co54) :=
  1563850 ≤ agreeCntE2 S (fun j => (V j).re) (fun j => (V j).im) r i
private abbrev cr54 (S : List ℕ) (V : ℕ → E2) (b : ℕ) :=
  candBlk 26 25 65536 S (fun j => (V j).re) b
private abbrev ci54 (S : List ℕ) (V : ℕ → E2) (b : ℕ) :=
  candBlk 26 25 65536 S (fun j => (V j).im) b

private theorem winners54 {S : List ℕ} {V : ℕ → E2} {cRe cIm : Co54}
    (hnd : S.Nodup) (hA : S.length = 1563868) (hSn : ∀ j ∈ S, j < 2^25)
    (herr : ((S.take 1563868).toFinset.filter fun j => (V j).re ≠ encN point cRe j ∨ (V j).im ≠ encN point cIm j).card ≤ 18) :
    (∃ b < 10, win54 S V (cr54 S V b) (ci54 S V b)) ∧
    (∀ r i, win54 S V r i → r = cRe ∧ i = cIm) := by
  rw [List.take_of_length_le hA.le] at herr
  let y := fun j => (V j).re
  let z := fun j => (V j).im
  have good : win54 S V cRe cIm := by
    unfold win54
    rw [agreeCntE2_eq_card hnd]
    have h := Finset.card_filter_add_card_filter_not (s := S.toFinset)
      (fun j => encN point cRe j = (V j).re ∧ encN point cIm j = (V j).im)
    rw [List.toFinset_card_of_nodup hnd, hA] at h
    have hn : (S.toFinset.filter fun j => ¬(encN point cRe j = (V j).re ∧ encN point cIm j = (V j).im)).card ≤ 18 := by
      refine le_trans (Finset.card_le_card fun j hj => ?_) herr
      simp only [Finset.mem_filter, not_and_or, ne_comm] at hj ⊢
      exact hj
    omega
  constructor
  · obtain ⟨b,hb,h1,h2⟩ := pigeonhole_oneErr_E2 (nb := 10) (yRe := y) (yIm := z)
      hnd (by rw [hA]; decide) hSn (by decide) herr
    have exact54 : ∀ (f : ℕ → BF64) (c : Co54), Subfield32.FD.OneErr 25 65536 (sliceBlk S (65536+2) b) f c →
        candBlk 26 25 65536 S f b = c := by
      intro f c hc
      funext x
      exact (Subfield32.FD.fd1_correct (N := 26) (by decide) (by decide) hc x.val
        (lt_of_lt_of_le x.isLt (by decide))).trans (dite_eq_left x.isLt)
    refine ⟨b,hb,?_⟩
    unfold cr54 ci54
    change win54 S V (candBlk 26 25 65536 S y b) (candBlk 26 25 65536 S z b)
    rw [exact54 y cRe h1, exact54 z cIm h2]
    exact good
  · intro r i hw
    unfold win54 at hw good
    rw [agreeCntE2_eq_card hnd] at hw good
    have cl : ∀ (c d : Co54) (f : ℕ → BF64),
        1563850 ≤ (S.toFinset.filter fun j => encN point c j = f j).card →
        1563850 ≤ (S.toFinset.filter fun j => encN point d j = f j).card → c = d :=
      fun _ _ _ => unique_close_encN (N := 26) (by decide) (by decide) (by decide) hnd hSn (by rw [hA]; decide)
    exact ⟨cl r cRe y (hw.trans (Finset.card_le_card fun j h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1,h.2.1⟩))
      (good.trans (Finset.card_le_card fun j h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1,h.2.1⟩)),
      cl i cIm z (hw.trans (Finset.card_le_card fun j h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1,h.2.2⟩))
      (good.trans (Finset.card_le_card fun j h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1,h.2.2⟩))⟩

private theorem reg54 {s : St} (h : Inv s.M) {i : ℕ} (hi : i < regs) : i < s.M.size :=
  lt_of_lt_of_le hi h.1

private theorem block54 (I : Array Word) (s : St) (h : Inv s.M) (ps : List Prim)
    (hw : ps.all (fun p => decide (4 ≤ p.dst ∧ p.dst < regs)) = true) :
    Inv (semXIR I (.blk ps) s).M ∧ (semXIR I (.blk ps) s).M.size = s.M.size ∧
    ∀ x, regs ≤ x → rd (semXIR I (.blk ps) s).M x = rd s.M x :=
  ⟨inv_sem I (P := .blk ps) (fun p hp => (of_decide_eq_true (List.all_eq_true.mp hw p hp)).1) h,
    size_sem .., fun _ hx => rd_runPrims_of_not_writes (fun p hp =>
      ne_of_lt (lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp hw p hp)).2 hx)) s.M⟩

private theorem one54 {s : St} (h : Inv s.M) : rd s.M cOne = toWord 1 := h.2 0 (by decide)

private theorem regEntry54 {c n : ℕ} {K : Word} (M : Mem) (hc : c < regs) (x : ℕ) (hx : regs ≤ x) :
    rd (entryK c n K M) x = rd M x :=
  entryK_frame _ (ne_of_lt (lt_of_lt_of_le hc hx)) (ne_of_lt (lt_of_lt_of_le (by decide) hx))

private theorem regDec54 {c : ℕ} (s : St) (hc : c < regs) (x : ℕ) (hx : regs ≤ x) :
    rd (decS c s).M x = rd s.M x := rd_decS (ne_of_lt (lt_of_lt_of_le hc hx)) _

private theorem or54 (x y u v : Word) :
    ((x ^^^ u) ||| (y ^^^ v)) = 0 ↔ wK x = wK u ∧ wK y = wK v := by
  rw [wK_inj, wK_inj]
  exact BitVec.or_eq_zero_iff.trans (and_congr BitVec.xor_eq_zero_iff BitVec.xor_eq_zero_iff)

private theorem eq54 (x y : Word) : x ^^^ y = 0 ↔ wK x = wK y :=
  BitVec.xor_eq_zero_iff.trans wK_inj.symm

private theorem ltu54 {a b : ℕ} (ha : a < 2^64) (hb : b < 2^64) :
    XOp.ltu.eval (toWord a) (toWord b) = 0 ↔ b ≤ a := by
  rw [ltW_toWord ha hb]
  by_cases h : a < b
  · simp [h, bW, Nat.not_le_of_lt h]
  · simp [h, bW, Nat.le_of_not_lt h]


private theorem agree54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {j a p : ℕ}
    (hj : j < 1563868) (hp : p < 2^25)
    (hJ : rd s0.M shJ = toWord j) (ha : rd s0.M shAg = toWord a)
    (hs : rd s0.M (hPass + j) = toWord p) :
    let t := semXIR I agreeBody s0
    Inv t.M ∧ rd t.M shJ = toWord (j+1) ∧
    rd t.M shAg = toWord (if rdK s0.M (hERe+p) = rdK s0.M (XGB.bfD 0 6 + 2*p) ∧
      rdK s0.M (hEIm+p) = rdK s0.M (XGB.bfD 0 6 + 2*p+1) then a+1 else a) ∧
    ∀ x, regs ≤ x → rd t.M x = rd s0.M x := by
  dsimp only
  simp only [agreeBody, semXIR_seq]
  let b1 := XIR.blk [.const shP (toWord hPass), .op .add shP shP shJ]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shP (toWord hPass), .op .add shP shP shJ] (by decide)
  have r1shP : rd (semXIR I b1 s0).M shP = toWord (hPass+j) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,hJ,toWord_add]
  have fr1shJ : rd (semXIR I b1 s0).M shJ = rd s0.M shJ := rd_blk_of_not_dst I [.const shP (toWord hPass), .op .add shP shP shJ] s0 (by simp +decide)
  have fr1shAg : rd (semXIR I b1 s0).M shAg = rd s0.M shAg := rd_blk_of_not_dst I [.const shP (toWord hPass), .op .add shP shP shJ] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shP fr1shJ fr1shAg ⊢
  obtain ⟨r2shT0,g2,m2⟩ := load_sem (d := shT0) (x := hPass+j) I s1 m1 (by decide) (by decide) (r1shP) (by clear * - hj; unfold hPass; omega)
  have z2 := size_sem I (.load shT0 shP) s1
  have f2 : ∀ x, regs ≤ x → rd (semXIR I (.load shT0 shP) s1).M x = rd s1.M x := fun _ hx => g2 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shT0 shP) s1 = s2 at r2shT0 g2 m2 z2 f2 ⊢
  have ptr : rd s2.M shT0 = toWord p := r2shT0.trans ((f1 _ (by unfold regs hPass; omega)).trans hs)
  let b3 := XIR.blk [.const shP (toWord hERe), .op .add shP shP shT0]
  obtain ⟨m3,z3,f3⟩ := block54 I s2 m2 [.const shP (toWord hERe), .op .add shP shP shT0] (by decide)
  have r3shP : rd (semXIR I b3 s2).M shP = toWord (hERe+p) := by
    have hs := m2.1
    simp only [b3, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,ptr,toWord_add]
  have fr3shJ : rd (semXIR I b3 s2).M shJ = rd s2.M shJ := rd_blk_of_not_dst I [.const shP (toWord hERe), .op .add shP shP shT0] s2 (by simp +decide)
  have fr3shAg : rd (semXIR I b3 s2).M shAg = rd s2.M shAg := rd_blk_of_not_dst I [.const shP (toWord hERe), .op .add shP shP shT0] s2 (by simp +decide)
  have fr3shT0 : rd (semXIR I b3 s2).M shT0 = rd s2.M shT0 := rd_blk_of_not_dst I [.const shP (toWord hERe), .op .add shP shP shT0] s2 (by simp +decide)
  generalize semXIR I b3 s2 = s3 at m3 z3 f3 r3shP fr3shJ fr3shAg fr3shT0 ⊢
  obtain ⟨r4shV0,g4,m4⟩ := load_sem (d := shV0) (x := hERe+p) I s3 m3 (by decide) (by decide) (r3shP) (by clear * - hp; unfold hERe; omega)
  have z4 := size_sem I (.load shV0 shP) s3
  have f4 : ∀ x, regs ≤ x → rd (semXIR I (.load shV0 shP) s3).M x = rd s3.M x := fun _ hx => g4 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shV0 shP) s3 = s4 at r4shV0 g4 m4 z4 f4 ⊢
  have v4shV0 : rd s4.M shV0 = rd s0.M (hERe+p) := by
    have hx : regs ≤ hERe+p := by clear * -; unfold regs hERe; omega
    exact r4shV0 |>.trans (f3 (hERe+p) hx) |>.trans (f2 (hERe+p) hx) |>.trans (f1 (hERe+p) hx)
  let b5 := XIR.blk [.const shP (toWord hEIm), .op .add shP shP shT0]
  obtain ⟨m5,z5,f5⟩ := block54 I s4 m4 [.const shP (toWord hEIm), .op .add shP shP shT0] (by decide)
  have r5shP : rd (semXIR I b5 s4).M shP = toWord (hEIm+p) := by
    have hs := m4.1
    simp only [b5, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,(g4 shT0 (by decide)).trans ((fr3shT0).trans (ptr)),toWord_add]
  have fr5shJ : rd (semXIR I b5 s4).M shJ = rd s4.M shJ := rd_blk_of_not_dst I [.const shP (toWord hEIm), .op .add shP shP shT0] s4 (by simp +decide)
  have fr5shAg : rd (semXIR I b5 s4).M shAg = rd s4.M shAg := rd_blk_of_not_dst I [.const shP (toWord hEIm), .op .add shP shP shT0] s4 (by simp +decide)
  have fr5shT0 : rd (semXIR I b5 s4).M shT0 = rd s4.M shT0 := rd_blk_of_not_dst I [.const shP (toWord hEIm), .op .add shP shP shT0] s4 (by simp +decide)
  have fr5shV0 : rd (semXIR I b5 s4).M shV0 = rd s4.M shV0 := rd_blk_of_not_dst I [.const shP (toWord hEIm), .op .add shP shP shT0] s4 (by simp +decide)
  generalize semXIR I b5 s4 = s5 at m5 z5 f5 r5shP fr5shJ fr5shAg fr5shT0 fr5shV0 ⊢
  obtain ⟨r6shV1,g6,m6⟩ := load_sem (d := shV1) (x := hEIm+p) I s5 m5 (by decide) (by decide) (r5shP) (by clear * - hp; unfold hEIm; omega)
  have z6 := size_sem I (.load shV1 shP) s5
  have f6 : ∀ x, regs ≤ x → rd (semXIR I (.load shV1 shP) s5).M x = rd s5.M x := fun _ hx => g6 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shV1 shP) s5 = s6 at r6shV1 g6 m6 z6 f6 ⊢
  have v6shV1 : rd s6.M shV1 = rd s0.M (hEIm+p) := by
    have hx : regs ≤ hEIm+p := by clear * -; unfold regs hEIm; omega
    exact r6shV1 |>.trans (f5 (hEIm+p) hx) |>.trans (f4 (hEIm+p) hx) |>.trans (f3 (hEIm+p) hx) |>.trans (f2 (hEIm+p) hx) |>.trans (f1 (hEIm+p) hx)
  let b7 := XIR.blk [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1]
  obtain ⟨m7,z7,f7⟩ := block54 I s6 m6 [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1] (by decide)
  have r7shP : rd (semXIR I b7 s6).M shP = toWord (XGB.bfD 0 6 + 2*p) := by
    have hs := m6.1
    simp only [b7, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,XOp.eval,(g6 shT0 (by decide)).trans ((fr5shT0).trans ((g4 shT0 (by decide)).trans ((fr3shT0).trans (ptr)))),toWord_add,toWord_add]; exact congrArg toWord (by omega)
  have fr7shJ : rd (semXIR I b7 s6).M shJ = rd s6.M shJ := rd_blk_of_not_dst I [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1] s6 (by simp +decide)
  have fr7shAg : rd (semXIR I b7 s6).M shAg = rd s6.M shAg := rd_blk_of_not_dst I [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1] s6 (by simp +decide)
  have fr7shV0 : rd (semXIR I b7 s6).M shV0 = rd s6.M shV0 := rd_blk_of_not_dst I [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1] s6 (by simp +decide)
  have fr7shV1 : rd (semXIR I b7 s6).M shV1 = rd s6.M shV1 := rd_blk_of_not_dst I [.op .add shP shT0 shT0, .const shT1 (toWord (XGB.bfD 0 6)), .op .add shP shP shT1] s6 (by simp +decide)
  generalize semXIR I b7 s6 = s7 at m7 z7 f7 r7shP fr7shJ fr7shAg fr7shV0 fr7shV1 ⊢
  obtain ⟨r8shV2,g8,m8⟩ := load_sem (d := shV2) (x := XGB.bfD 0 6 + 2*p) I s7 m7 (by decide) (by decide) (r7shP) (by clear * - hp; change 10536091648 + 2*p < 2^64; omega)
  have z8 := size_sem I (.load shV2 shP) s7
  have f8 : ∀ x, regs ≤ x → rd (semXIR I (.load shV2 shP) s7).M x = rd s7.M x := fun _ hx => g8 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shV2 shP) s7 = s8 at r8shV2 g8 m8 z8 f8 ⊢
  have v8shV2 : rd s8.M shV2 = rd s0.M (XGB.bfD 0 6 + 2*p) := by
    have hx : regs ≤ XGB.bfD 0 6 + 2*p := by clear * -; change 256 ≤ 10536091648 + 2*p; omega
    exact r8shV2 |>.trans (f7 (XGB.bfD 0 6 + 2*p) hx) |>.trans (f6 (XGB.bfD 0 6 + 2*p) hx) |>.trans (f5 (XGB.bfD 0 6 + 2*p) hx) |>.trans (f4 (XGB.bfD 0 6 + 2*p) hx) |>.trans (f3 (XGB.bfD 0 6 + 2*p) hx) |>.trans (f2 (XGB.bfD 0 6 + 2*p) hx) |>.trans (f1 (XGB.bfD 0 6 + 2*p) hx)
  let b9 := XIR.blk [.op .add shP shP cOne]
  obtain ⟨m9,z9,f9⟩ := block54 I s8 m8 [.op .add shP shP cOne] (by decide)
  have r9shP : rd (semXIR I b9 s8).M shP = toWord (XGB.bfD 0 6 + 2*p+1) := by
    have hs := m8.1
    simp only [b9, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,(g8 shP (by decide)).trans (r7shP),one54 m8,toWord_add]
  have fr9shJ : rd (semXIR I b9 s8).M shJ = rd s8.M shJ := rd_blk_of_not_dst I [.op .add shP shP cOne] s8 (by simp +decide)
  have fr9shAg : rd (semXIR I b9 s8).M shAg = rd s8.M shAg := rd_blk_of_not_dst I [.op .add shP shP cOne] s8 (by simp +decide)
  have fr9shV0 : rd (semXIR I b9 s8).M shV0 = rd s8.M shV0 := rd_blk_of_not_dst I [.op .add shP shP cOne] s8 (by simp +decide)
  have fr9shV1 : rd (semXIR I b9 s8).M shV1 = rd s8.M shV1 := rd_blk_of_not_dst I [.op .add shP shP cOne] s8 (by simp +decide)
  have fr9shV2 : rd (semXIR I b9 s8).M shV2 = rd s8.M shV2 := rd_blk_of_not_dst I [.op .add shP shP cOne] s8 (by simp +decide)
  generalize semXIR I b9 s8 = s9 at m9 z9 f9 r9shP fr9shJ fr9shAg fr9shV0 fr9shV1 fr9shV2 ⊢
  obtain ⟨r10shV3,g10,m10⟩ := load_sem (d := shV3) (x := XGB.bfD 0 6 + 2*p+1) I s9 m9 (by decide) (by decide) (r9shP) (by clear * - hp; change 10536091648 + 2*p+1 < 2^64; omega)
  have z10 := size_sem I (.load shV3 shP) s9
  have f10 : ∀ x, regs ≤ x → rd (semXIR I (.load shV3 shP) s9).M x = rd s9.M x := fun _ hx => g10 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shV3 shP) s9 = s10 at r10shV3 g10 m10 z10 f10 ⊢
  have v10shV3 : rd s10.M shV3 = rd s0.M (XGB.bfD 0 6 + 2*p+1) := by
    have hx : regs ≤ XGB.bfD 0 6 + 2*p+1 := by clear * -; change 256 ≤ 10536091648 + 2*p+1; omega
    exact r10shV3 |>.trans (f9 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f8 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f7 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f6 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f5 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f4 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f3 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f2 (XGB.bfD 0 6 + 2*p+1) hx) |>.trans (f1 (XGB.bfD 0 6 + 2*p+1) hx)
  let b11 := XIR.blk [.op .xor shV0 shV0 shV2, .op .xor shV1 shV1 shV3, .op .or shV0 shV0 shV1]
  obtain ⟨m11,z11,f11⟩ := block54 I s10 m10 [.op .xor shV0 shV0 shV2, .op .xor shV1 shV1 shV3, .op .or shV0 shV0 shV1] (by decide)
  have r11shV0 : rd (semXIR I b11 s10).M shV0 = ((rd s0.M (hERe+p) ^^^ rd s0.M (XGB.bfD 0 6 + 2*p)) ||| (rd s0.M (hEIm+p) ^^^ rd s0.M (XGB.bfD 0 6 + 2*p+1))) := by
    have hs := m10.1
    simp only [b11, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [eval_or,eval_xor,eval_xor,(g10 shV0 (by decide)).trans ((fr9shV0).trans ((g8 shV0 (by decide)).trans ((fr7shV0).trans ((g6 shV0 (by decide)).trans ((fr5shV0).trans (v4shV0)))))),(g10 shV1 (by decide)).trans ((fr9shV1).trans ((g8 shV1 (by decide)).trans ((fr7shV1).trans (v6shV1)))),(g10 shV2 (by decide)).trans ((fr9shV2).trans (v8shV2)),v10shV3]
  have fr11shJ : rd (semXIR I b11 s10).M shJ = rd s10.M shJ := rd_blk_of_not_dst I [.op .xor shV0 shV0 shV2, .op .xor shV1 shV1 shV3, .op .or shV0 shV0 shV1] s10 (by simp +decide)
  have fr11shAg : rd (semXIR I b11 s10).M shAg = rd s10.M shAg := rd_blk_of_not_dst I [.op .xor shV0 shV0 shV2, .op .xor shV1 shV1 shV3, .op .or shV0 shV0 shV1] s10 (by simp +decide)
  generalize semXIR I b11 s10 = s11 at m11 z11 f11 r11shV0 fr11shJ fr11shAg ⊢
  have j11 : rd s11.M shJ = toWord j := (fr11shJ).trans ((g10 shJ (by decide)).trans ((fr9shJ).trans ((g8 shJ (by decide)).trans ((fr7shJ).trans ((g6 shJ (by decide)).trans ((fr5shJ).trans ((g4 shJ (by decide)).trans ((fr3shJ).trans ((g2 shJ (by decide)).trans ((fr1shJ).trans (hJ)))))))))))
  have a11 : rd s11.M shAg = toWord a := (fr11shAg).trans ((g10 shAg (by decide)).trans ((fr9shAg).trans ((g8 shAg (by decide)).trans ((fr7shAg).trans ((g6 shAg (by decide)).trans ((fr5shAg).trans ((g4 shAg (by decide)).trans ((fr3shAg).trans ((g2 shAg (by decide)).trans ((fr1shAg).trans (ha)))))))))))
  have hf : ∀ x, regs ≤ x → rd s11.M x = rd s0.M x := fun x hx => (f11 x hx).trans ((f10 x hx).trans ((f9 x hx).trans ((f8 x hx).trans ((f7 x hx).trans ((f6 x hx).trans ((f5 x hx).trans ((f4 x hx).trans ((f3 x hx).trans ((f2 x hx).trans (f1 x hx))))))))))
  simp only [semXIR_ite,r11shV0,or54]
  unfold rdK
  split
  · have m := inv_sem I (P := .blk [.op .add shAg shAg cOne]) (wf_blk_of (by decide)) m11
    refine ⟨inv_sem I (P := .blk [.op .add shJ shJ cOne]) (wf_blk_of (by decide)) m, ?_, ?_, ?_⟩
    · simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by rw [size_set]; exact reg54 m11 (by decide)),rd_set_ne (by decide),rd_set_ne (by decide),XOp.eval,j11,one54 m11,toWord_add]
    · simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide),rd_set_self (reg54 m11 (by decide)),XOp.eval,a11,one54 m11,toWord_add]
    · intro x hx
      simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (ne_of_lt (lt_of_lt_of_le (by decide) hx)),rd_set_ne (ne_of_lt (lt_of_lt_of_le (by decide) hx)),hf _ hx]
  · refine ⟨inv_sem I (P := .blk [.op .add shJ shJ cOne]) (wf_blk_of (by decide)) m11, ?_, ?_, ?_⟩
    · simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (reg54 m11 (by decide)),XOp.eval,j11,one54 m11,toWord_add]
    · simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide),a11]
    · intro x hx
      simp only [sem_blk, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (ne_of_lt (lt_of_lt_of_le (by decide) hx)),hf _ hx]

private noncomputable abbrev cnt54 (S : List ℕ) (V : ℕ → E2) (r i : Co54) :=
  agreeCntE2 S (fun j => (V j).re) (fun j => (V j).im) r i
private def vals54 (M : Mem) (V : ℕ → E2) :=
  ∀ j < 2^25, rdE2 M (XGB.bfD 0 6 + 2*j) = V j
private def pos54 (M : Mem) (S : List ℕ) :=
  ∀ i < 1563868, rd M (hPass + i) = toWord (S.getD i 0)
private def table54 (M : Mem) :=
  ∀ v < 26, ∀ i < 26, rdK M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0
private def enc54 (M : Mem) (E : ℕ) (c : Co54) :=
  ∀ p < 2^25, rdK M (E+p) = encN point c p
private def vec54 (M : Mem) (C : ℕ) (c : Co54) :=
  ∀ x, ∀ hx : x < 65536, rdK M (C+x) = c ⟨x,hx⟩
private def col54 (M : Mem) (C : ℕ) (c : Co54) :=
  ∀ x < 65542, rdK M (C+x) = pad54 c x
private def cols54 (M : Mem) (r i : Co54) :=
  col54 M (XGB.colBD 0) r ∧ col54 M (XGB.colBD 0 + XGB.strD 0) i
private def heap54 (M N : Mem) := ∀ x, regs ≤ x → rd M x = rd N x

private theorem agreeLoop54 (I : Array Word) (s : St) (m : Inv s.M)
    {S : List ℕ} {V : ℕ → E2} {r i : Co54}
    (hA : S.length = 1563868) (hSn : ∀ p ∈ S, p < 2^25)
    (hV : vals54 s.M V) (hS : pos54 s.M S)
    (er : enc54 s.M hERe r) (ei : enc54 s.M hEIm i)
    (hj : rd s.M shJ = 0) (ha : rd s.M shAg = 0) (hn : rd s.M shN1 = 1563868) :
    let t := semXIR I (.loopK shC1 shN1 1563868 agreeBody) s
    Inv t.M ∧ rd t.M shAg = toWord (cnt54 S V r i) ∧ heap54 t.M s.M := by
  let P := fun (j : ℕ) (t : St) => Inv t.M ∧ rd t.M shJ = toWord j ∧
    rd t.M shAg = toWord (cnt54 (S.take j) V r i) ∧ heap54 t.M s.M
  have h0 : P 0 ⟨entryK shC1 shN1 1563868 s.M,s.o⟩ := by
    exact ⟨inv_entryK m (by decide), (entryK_frame _ (by decide) (by decide)).trans hj,
      (entryK_frame _ (by decide) (by decide)).trans ha, regEntry54 _ (by decide)⟩
  have step : ∀ j t, j < 1563868 → P j t → P (j+1) (decS shC1 (semXIR I agreeBody t)) := by
    intro j t hj' ⟨mt,jt,at',ft⟩
    have hl : j < S.length := by omega
    have hp := hSn S[j] (List.getElem_mem hl)
    have ptr := (ft (hPass+j) (by unfold regs hPass; omega)).trans (hS j hj')
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some] at ptr
    obtain ⟨mu,ju,au,fu⟩ := agree54 I t mt hj' hp jt at' ptr
    refine ⟨inv_decS mu (by decide),(rd_decS (by decide) _).trans ju,
      (rd_decS (by decide) _).trans (au.trans (congrArg toWord ?_)),
      fun x hx => (regDec54 _ (by decide) x hx).trans ((fu x hx).trans (ft x hx))⟩
    have vr : rdK t.M (XGB.bfD 0 6 + 2*S[j]) = (V S[j]).re :=
      (rdK_eq (ft _ (by change 256 ≤ 10536091648 + 2*S[j]; omega))).trans
        (congrArg (fun e : E2 => e.re) (hV _ hp))
    have vi : rdK t.M (XGB.bfD 0 6 + 2*S[j]+1) = (V S[j]).im :=
      (rdK_eq (ft _ (by change 256 ≤ 10536091648 + 2*S[j]+1; omega))).trans
        (congrArg (fun e : E2 => e.im) (hV _ hp))
    have ar := (rdK_eq (ft (hERe+S[j]) (by unfold regs hERe; omega))).trans (er _ hp)
    have ai := (rdK_eq (ft (hEIm+S[j]) (by unfold regs hEIm; omega))).trans (ei _ hp)
    simp only [vr,vi,ar,ai,cnt54,agreeCntE2,List.take_succ_eq_append_getElem hl,List.filter_append,List.length_append]
    split <;> rename_i h <;> simp [h]
  obtain ⟨mf,_,af,ff⟩ := loopK_run (K := 1563868) I agreeBody P s m (by decide) (by decide) (by decide) hn (by decide) h0 step
  rw [List.take_of_length_le hA.le] at af
  exact ⟨mf,af,ff⟩

private theorem writeOne54 (I : Array Word) (s : St) (m : Inv s.M) {C D : ℕ} {c : Co54}
    (hc : vec54 s.M C c) (hd : regs ≤ D) (hdc : D + 65542 ≤ C)
    (hc2 : C + 65536 < 2^64) (hz : D + 65542 ≤ s.M.size) :
    let t := semXIR I (zeroIR 6 (D+65536)) (semXIR I (mcpIR 65536 C 1 D) s)
    Inv t.M ∧ col54 t.M D c ∧
    ∀ x, regs ≤ x → (x < D ∨ D + 65542 ≤ x) → rd t.M x = rd s.M x := by
  dsimp only
  obtain ⟨cp,fc,mc⟩ := mcpIR_sem (n:=65536) (src:=C) (dst:=D) (str:=1) I s m (by decide)
    hc2 (by decide) hd (by omega) (by omega) (fun j _ => Or.inr (by omega)) (fun j _ => by omega)
  have z := size_sem I (mcpIR 65536 C 1 D) s
  generalize semXIR I (mcpIR 65536 C 1 D) s = u at cp fc mc z ⊢
  obtain ⟨zr,fz,mz⟩ := zeroIR_sem (n:=6) (dst:=D+65536) I u mc (by decide) (by omega) (by omega) (by omega)
  refine ⟨mz,?_,fun x hx h => (fz x hx (by omega)).trans (fc x hx (by omega))⟩
  · intro x hx
    unfold pad54
    split
    · next h =>
      rw [rdK_eq (fz _ (by omega) (by omega)),rdK_eq (cp x h),one_mul,hc x h]
    · have hh : D+x = D+65536+(x-65536) := by omega
      rw [hh,rdK,zr _ (by omega)]
      rfl

private def outFrame54 (M N : Mem) :=
  ∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 65542 ≤ x) →
    (x < XGB.colBD 0 + XGB.strD 0 ∨ XGB.colBD 0 + XGB.strD 0 + 65542 ≤ x) →
    rd M x = rd N x

private theorem write54 (I : Array Word) (s : St) (m : Inv s.M) {r i : Co54}
    (hz : fdEnd hBFD 25 ≤ s.M.size) (hr : vec54 s.M hCRe r) (hi : vec54 s.M hCIm i) :
    let t := semXIR I writeCol0IR s
    Inv t.M ∧ cols54 t.M r i ∧ outFrame54 t.M s.M := by
  dsimp only
  simp only [writeCol0IR,semXIR_seq]
  obtain ⟨mu,ru,fu⟩ := writeOne54 (D:=XGB.colBD 0) I s m hr (by decide) (by decide) (by decide) (le_trans (by decide) hz)
  have z := (size_sem I (zeroIR 6 (XGB.colBD 0+65536)) (semXIR I (mcpIR 65536 hCRe 1 (XGB.colBD 0)) s)).trans (size_sem ..)
  generalize semXIR I (zeroIR 6 (XGB.colBD 0+65536)) (semXIR I (mcpIR 65536 hCRe 1 (XGB.colBD 0)) s) = u at mu ru fu z ⊢
  have iu : vec54 u.M hCIm i := fun x hx =>
    (rdK_eq (fu _ (by change 256 ≤ 14220000000+x; omega) (Or.inr (by change 11000000000+65542 ≤ 14220000000+x; omega)))).trans (hi x hx)
  obtain ⟨mt,it,ft⟩ := writeOne54 (D:=XGB.colBD 0+XGB.strD 0) I u mu iu (by decide) (by decide) (by decide) (by rw [z]; exact le_trans (by decide) hz)
  refine ⟨mt,⟨?_,it⟩,fun x hx h1 h2 => (ft x hx h2).trans (fu x hx h1)⟩
  intro x hx
  exact (rdK_eq (ft _ (by change 256 ≤ 11000000000+x; omega)
    (Or.inl (by change 11000000000+x < 11000000000+33554432; omega)))).trans (ru x hx)

private def low54 (M N : Mem) :=
  ∀ x, regs ≤ x → x < hCRe → rd M x = rd N x
private def scratch54 (M N : Mem) :=
  ∀ x, regs ≤ x → (x < hCRe ∨ fdEnd hBFD 25 ≤ x) → rd M x = rd N x
private theorem transfer54 {M N : Mem} (f : low54 M N) :
    (table54 N → table54 M) ∧ (∀ {V}, vals54 N V → vals54 M V) ∧ (∀ {S}, pos54 N S → pos54 M S) := by
  constructor
  · intro h v hv i hi
    exact (rdK_eq (f _ (by unfold regs hTb; omega) (by unfold hTb hCRe; omega))).trans (h v hv i hi)
  constructor
  · intro V h p hp
    refine Eq.trans ?_ (h p hp)
    unfold rdE2
    rw [rdK_eq (f (XGB.bfD 0 6 + 2*p) (by change 256 ≤ 10536091648+2*p; omega)
      (by change 10536091648+2*p < 14180000000; omega)),
      rdK_eq (f (XGB.bfD 0 6 + 2*p+1) (by change 256 ≤ 10536091648+2*p+1; omega)
      (by change 10536091648+2*p+1 < 14180000000; omega))]
  · intro S h j hj
    exact (f _ (by unfold regs hPass; omega) (by unfold hPass hCRe; omega)).trans (h j hj)

private theorem lamMove54 {T : List ℕ} {M N : Mem} (hl : T.length = 65538)
    (h : Subfield32.FD.LamOk 26 25 hBFD T N)
    (f : ∀ x, hBFD ≤ x → (x < yA hBFD 25 ∨ tA hBFD 25 ≤ x) → rd M x = rd N x) :
    Subfield32.FD.LamOk 26 25 hBFD T M := by
  refine ⟨fun v hv i hi => (rdK_eq (f _ ?_ ?_)).trans (h.1 v hv i hi),
    fun i hi => (f _ ?_ ?_).trans (h.2.1 i hi),
    fun i hi => (rdK_eq (f _ ?_ ?_)).trans (h.2.2.1 i hi),
    fun i hi => (rdK_eq (f _ ?_ ?_)).trans (h.2.2.2 i hi)⟩
  all_goals simp only [tbA,sA,yA,FD.tA,iA]
  all_goals omega

private def laneFrame54 (M N : Mem) :=
  ∀ x, regs ≤ x → (x < yA hBFD 25 ∨ tA hBFD 25 ≤ x) → rd M x = rd N x
private abbrev decoded54 (T : List ℕ) (y : ℕ → BF64) : Co54 :=
  fun x => Subfield32.FD.fd1 26 25 T y x.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem lane54 (I : Array Word) (s0 : St) (m0 : Inv s0.M)
    {T : List ℕ} {y : ℕ → BF64} {j : ℕ} (hj : j < 2) (hJ : rd s0.M shJ = toWord j)
    (hz : fdEnd hBFD 25 ≤ s0.M.size) (hl : T.length = 65538) (hn : ∀ p ∈ T, p < 2^25)
    (hm : Subfield32.FD.LamOk 26 25 hBFD T s0.M)
    (hy : ∀ p < 2^25, rdK s0.M (XGB.bfD 0 6+j+2*p) = y p) :
    let t := semXIR I (Subfield32.FD.laneIR 26 25 65538 hBFD) (semXIR I (mcpLoop (2^25))
      (semXIR I (.blk [.const ySr (toWord (XGB.bfD 0 6)), .op .add ySr ySr shJ,
        .const yStr 2, .const yDs (toWord (yA hBFD 25))]) s0))
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shJ = toWord j ∧
    vec54 t.M (outA hBFD 25) (decoded54 T y) ∧ laneFrame54 t.M s0.M := by
  dsimp only
  let b1 := XIR.blk [.const ySr (toWord (XGB.bfD 0 6)), .op .add ySr ySr shJ, .const yStr 2, .const yDs (toWord (yA hBFD 25))]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const ySr (toWord (XGB.bfD 0 6)), .op .add ySr ySr shJ, .const yStr 2, .const yDs (toWord (yA hBFD 25))] (by decide)
  have r1ySr : rd (semXIR I b1 s0).M ySr = toWord (XGB.bfD 0 6+j) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,hJ,toWord_add]
  have r1yStr : rd (semXIR I b1 s0).M yStr = 2 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1yDs : rd (semXIR I b1 s0).M yDs = toWord (yA hBFD 25) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have fr1shJ : rd (semXIR I b1 s0).M shJ = rd s0.M shJ := rd_blk_of_not_dst I [.const ySr (toWord (XGB.bfD 0 6)), .op .add ySr ySr shJ, .const yStr 2, .const yDs (toWord (yA hBFD 25))] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1ySr r1yStr r1yDs fr1shJ ⊢
  obtain ⟨cp,f2,m2⟩ := mcpLoop_sem (n:=2^25) (src:=XGB.bfD 0 6+j) (str:=2) (dst:=yA hBFD 25) I s1 m1
    (by decide) (by change 10536091648+j+2*2^25 < 2^64; omega) (by decide) (by decide)
    (by rw [z1]; exact le_trans (by decide) hz)
    (fun p hp => Or.inl (by change 10536091648+j+2*p < 14340000000+4096+2^25; omega))
    (fun p _ => by change 256 ≤ 10536091648+j+2*p; omega) r1ySr r1yDs r1yStr
  have z2 := size_sem I (mcpLoop (2^25)) s1
  generalize semXIR I (mcpLoop (2^25)) s1 = s2 at cp f2 m2 z2 ⊢
  have jf := (f2 shJ (by unfold KeepC; decide) (by decide)).trans (fr1shJ.trans hJ)
  have F : laneFrame54 s2.M s0.M := fun x hx h =>
    (f2 _ (keepC_of_regs hx) (h.imp id (fun hh => le_trans (by decide) hh))).trans (f1 x hx)
  have hL := lamMove54 hl hm (fun x hx => F x (le_trans (by decide) hx))
  have Y : ∀ p < 2^25, rdK s2.M (yA hBFD 25+p) = y p := fun p hp =>
    (rdK_eq (cp p hp)).trans ((rdK_eq (f1 _ (by change 256 ≤ 10536091648+j+2*p; omega))).trans (hy p hp))
  have lane := Subfield32.FD.laneIR_sem I s2 m2 (by decide) (by decide) (by decide)
    (by rw [z2,z1]; exact hz) (by decide) (by rw [hl]; decide) hn hL Y
  rw [hl] at lane
  obtain ⟨out,m3,_,f3⟩ := lane
  refine ⟨m3,(size_sem ..).trans (z2.trans z1),?_,fun x hx => out x (lt_of_lt_of_le hx (by decide)),?_⟩
  · exact (Lvm.X.frame I (Subfield32.FD.laneIR 26 25 65538 hBFD) s2
      (Subfield32.Frame.wf_laneIR 26 25 65538 hBFD) m2 shJ (by decide)
      (Subfield32.Frame.nw_laneIR 26 25 65538 hBFD (by decide))).trans jf
  · intro x hx h
    exact (f3 x hx (h.imp (fun hh => lt_of_lt_of_le hh (by decide)) id)).trans (F x hx h)

private theorem splitBlk54 (I : Array Word) (ps qs : List Prim) (s : St) :
    semXIR I (.blk (ps ++ qs)) s = semXIR I (.blk qs) (semXIR I (.blk ps) s) := by
  simp only [semXIR,runPrims_append]

private theorem padCopy54 (I : Array Word) (s0 : St) (m0 : Inv s0.M)
    {C j : ℕ} {c : Co54} (hJ : rd s0.M shJ = toWord j)
    (hC : hCRe+j*hPsiStr = C) (hR : regs ≤ C) (hB : C+2^25 ≤ hBFD)
    (hz : fdEnd hBFD 25 ≤ s0.M.size) (hc : vec54 s0.M (outA hBFD 25) c) :
    let t := semXIR I (.loopK yC yN (toWord (2 ^ 25 - 65536)) zeroBody)
      (semXIR I (.blk [.const yV 0,.const shT0 65536,.op .add yDs shBase shT0,.const yN (toWord (2 ^ 25 - 65536))])
      (semXIR I (mcpLoop 65536)
      (semXIR I (.blk [.const ySr (toWord (outA hBFD 25)),.const yStr 1,.op .or yDs shBase shBase])
      (semXIR I (.blk [.const shT0 (toWord hPsiStr),.op .mul shBase shJ shT0,.const shT0 (toWord hCRe),.op .add shBase shBase shT0]) s0))))
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shJ = toWord j ∧ rd t.M shBase = toWord C ∧
    (∀ p < 2^25, rdK t.M (C+p) = pad54 c p) ∧
    ∀ x, regs ≤ x → (x < C ∨ C+2^25 ≤ x) → rd t.M x = rd s0.M x := by
  dsimp only
  let b1 := XIR.blk [.const shT0 (toWord hPsiStr), .op .mul shBase shJ shT0, .const shT0 (toWord hCRe), .op .add shBase shBase shT0]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shT0 (toWord hPsiStr), .op .mul shBase shJ shT0, .const shT0 (toWord hCRe), .op .add shBase shBase shT0] (by decide)
  have r1shBase : rd (semXIR I b1 s0).M shBase = toWord C := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,XOp.eval,hJ,toWord_mul',toWord_add,Nat.add_comm,hC]
  have fr1shJ : rd (semXIR I b1 s0).M shJ = rd s0.M shJ := rd_blk_of_not_dst I [.const shT0 (toWord hPsiStr), .op .mul shBase shJ shT0, .const shT0 (toWord hCRe), .op .add shBase shBase shT0] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shBase fr1shJ ⊢
  let b2 := XIR.blk [.const ySr (toWord (outA hBFD 25)), .const yStr 1, .op .or yDs shBase shBase]
  obtain ⟨m2,z2,f2⟩ := block54 I s1 m1 [.const ySr (toWord (outA hBFD 25)), .const yStr 1, .op .or yDs shBase shBase] (by decide)
  have r2ySr : rd (semXIR I b2 s1).M ySr = toWord (outA hBFD 25) := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r2yStr : rd (semXIR I b2 s1).M yStr = 1 := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r2yDs : rd (semXIR I b2 s1).M yDs = toWord C := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [eval_or,BitVec.or_self,r1shBase]
  have fr2shJ : rd (semXIR I b2 s1).M shJ = rd s1.M shJ := rd_blk_of_not_dst I [.const ySr (toWord (outA hBFD 25)), .const yStr 1, .op .or yDs shBase shBase] s1 (by simp +decide)
  have fr2shBase : rd (semXIR I b2 s1).M shBase = rd s1.M shBase := rd_blk_of_not_dst I [.const ySr (toWord (outA hBFD 25)), .const yStr 1, .op .or yDs shBase shBase] s1 (by simp +decide)
  generalize semXIR I b2 s1 = s2 at m2 z2 f2 r2ySr r2yStr r2yDs fr2shJ fr2shBase ⊢
  have hu : hBFD < 2^64 := by decide
  have hs0 : hBFD ≤ s0.M.size := le_trans (by decide) hz
  obtain ⟨cp,f3,m3⟩ := mcpLoop_sem (n:=65536) (src:=outA hBFD 25) (str:=1) (dst:=C) I s2 m2
    (by decide) (by decide) hR (by omega) (by omega)
    (fun p hp => Or.inr (by unfold outA; omega))
    (fun p _ => le_trans (by decide : regs ≤ outA hBFD 25) (Nat.le_add_right ..)) r2ySr r2yDs r2yStr
  have z3 := size_sem I (mcpLoop 65536) s2
  generalize semXIR I (mcpLoop 65536) s2 = s3 at cp f3 m3 z3 ⊢
  let b4 := XIR.blk [.const yV 0, .const shT0 65536, .op .add yDs shBase shT0, .const yN (toWord (2 ^ 25 - 65536))]
  obtain ⟨m4,z4,f4⟩ := block54 I s3 m3 [.const yV 0, .const shT0 65536, .op .add yDs shBase shT0, .const yN (toWord (2 ^ 25 - 65536))] (by decide)
  have r4yV : rd (semXIR I b4 s3).M yV = 0 := by
    have hs := m3.1
    simp only [b4, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r4yDs : rd (semXIR I b4 s3).M yDs = toWord (C+65536) := by
    have hs := m3.1
    simp only [b4, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,(f3 shBase (by unfold KeepC; decide) (Or.inl (lt_of_lt_of_le (by decide) hR))).trans ((fr2shBase).trans (r1shBase))]; exact toWord_add C 65536
  have r4yN : rd (semXIR I b4 s3).M yN = toWord (2^25-65536) := by
    have hs := m3.1
    simp only [b4, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have fr4shJ : rd (semXIR I b4 s3).M shJ = rd s3.M shJ := rd_blk_of_not_dst I [.const yV 0, .const shT0 65536, .op .add yDs shBase shT0, .const yN (toWord (2 ^ 25 - 65536))] s3 (by simp +decide)
  have fr4shBase : rd (semXIR I b4 s3).M shBase = rd s3.M shBase := rd_blk_of_not_dst I [.const yV 0, .const shT0 65536, .op .add yDs shBase shT0, .const yN (toWord (2 ^ 25 - 65536))] s3 (by simp +decide)
  generalize semXIR I b4 s3 = s4 at m4 z4 f4 r4yV r4yDs r4yN fr4shJ fr4shBase ⊢
  have base4 : rd s4.M shBase = toWord C := (fr4shBase).trans ((f3 shBase (by unfold KeepC; decide) (Or.inl (lt_of_lt_of_le (by decide) hR))).trans ((fr2shBase).trans (r1shBase)))
  have j4 : rd s4.M shJ = toWord j := (fr4shJ).trans ((f3 shJ (by unfold KeepC; decide) (Or.inl (lt_of_lt_of_le (by decide) hR))).trans ((fr2shJ).trans ((fr1shJ).trans (hJ))))
  obtain ⟨zr,f5,g5,m5⟩ := zeroLoop_sem (n:=2^25-65536) (dst:=C+65536) I s4 m4 (by decide)
    (by omega) (by omega) (by omega) r4yV r4yDs r4yN
  refine ⟨m5,(size_sem ..).trans (z4.trans (z3.trans (z2.trans z1))),
    (g5 _ (by decide) (by decide)).trans j4,(g5 _ (by decide) (by decide)).trans base4,?_,?_⟩
  · intro p hp
    unfold pad54
    split
    · next h =>
      have hx : regs ≤ outA hBFD 25+p := le_trans (by decide : regs ≤ outA hBFD 25) (Nat.le_add_right ..)
      rw [rdK_eq (f5 _ (by omega) (by omega)),rdK_eq (f4 _ (by omega)),rdK_eq (cp p h),one_mul,
        rdK_eq (f2 _ hx),rdK_eq (f1 _ hx),hc p h]
    · rw [show C+p = C+65536+(p-65536) by omega,rdK,zr _ (by omega)]
      rfl
  · intro x hx h
    rw [f5 x hx (by omega),f4 x hx,f3 x (keepC_of_regs hx) (by omega),f2 x hx,f1 x hx]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem fwd54 (I : Array Word) (s0 : St) (m0 : Inv s0.M)
    {E C j : ℕ} {c : Co54} (hJ : rd s0.M shJ = toWord j) (hBase : rd s0.M shBase = toWord C)
    (hE : hERe+j*hPsiStr = E) (hC : hCRe ≤ C) (hCE : C+2^25 ≤ E) (hB : E+2^25 ≤ hBFD)
    (hz : fdEnd hBFD 25 ≤ s0.M.size) (ht : table54 s0.M) (hc : ∀ p < 2^25, rdK s0.M (C+p) = pad54 c p) :
    let t := semXIR I (fwd2NIR 26 25 hTb) (semXIR I (.blk [.op .or rA0 shQ shQ])
      (semXIR I (mcpLoop (2^25))
      (semXIR I (.blk [.op .or ySr shBase shBase,.const yStr 1,.op .or yDs shQ shQ])
      (semXIR I (.blk [.const shT0 (toWord hPsiStr),.op .mul shQ shJ shT0,.const shT0 (toWord hERe),.op .add shQ shQ shT0]) s0))))
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shJ = toWord j ∧ enc54 t.M E c ∧
    ∀ x, regs ≤ x → (x < E ∨ E+2^25 ≤ x) → rd t.M x = rd s0.M x := by
  dsimp only
  let b1 := XIR.blk [.const shT0 (toWord hPsiStr), .op .mul shQ shJ shT0, .const shT0 (toWord hERe), .op .add shQ shQ shT0]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shT0 (toWord hPsiStr), .op .mul shQ shJ shT0, .const shT0 (toWord hERe), .op .add shQ shQ shT0] (by decide)
  have r1shQ : rd (semXIR I b1 s0).M shQ = toWord E := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,XOp.eval,hJ,toWord_mul',toWord_add,Nat.add_comm,hE]
  have fr1shJ : rd (semXIR I b1 s0).M shJ = rd s0.M shJ := rd_blk_of_not_dst I [.const shT0 (toWord hPsiStr), .op .mul shQ shJ shT0, .const shT0 (toWord hERe), .op .add shQ shQ shT0] s0 (by simp +decide)
  have fr1shBase : rd (semXIR I b1 s0).M shBase = rd s0.M shBase := rd_blk_of_not_dst I [.const shT0 (toWord hPsiStr), .op .mul shQ shJ shT0, .const shT0 (toWord hERe), .op .add shQ shQ shT0] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shQ fr1shJ fr1shBase ⊢
  let b2 := XIR.blk [.op .or ySr shBase shBase, .const yStr 1, .op .or yDs shQ shQ]
  obtain ⟨m2,z2,f2⟩ := block54 I s1 m1 [.op .or ySr shBase shBase, .const yStr 1, .op .or yDs shQ shQ] (by decide)
  have r2ySr : rd (semXIR I b2 s1).M ySr = toWord C := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [eval_or,BitVec.or_self,(fr1shBase).trans (hBase)]
  have r2yStr : rd (semXIR I b2 s1).M yStr = 1 := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r2yDs : rd (semXIR I b2 s1).M yDs = toWord E := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [eval_or,BitVec.or_self,r1shQ]
  have fr2shJ : rd (semXIR I b2 s1).M shJ = rd s1.M shJ := rd_blk_of_not_dst I [.op .or ySr shBase shBase, .const yStr 1, .op .or yDs shQ shQ] s1 (by simp +decide)
  have fr2shBase : rd (semXIR I b2 s1).M shBase = rd s1.M shBase := rd_blk_of_not_dst I [.op .or ySr shBase shBase, .const yStr 1, .op .or yDs shQ shQ] s1 (by simp +decide)
  have fr2shQ : rd (semXIR I b2 s1).M shQ = rd s1.M shQ := rd_blk_of_not_dst I [.op .or ySr shBase shBase, .const yStr 1, .op .or yDs shQ shQ] s1 (by simp +decide)
  generalize semXIR I b2 s1 = s2 at m2 z2 f2 r2ySr r2yStr r2yDs fr2shJ fr2shBase fr2shQ ⊢
  have hu : hBFD < 2^64 := by decide
  have hs0 : hBFD ≤ s0.M.size := le_trans (by decide) hz
  have hRC : regs ≤ C := le_trans (by decide) hC
  have hR : regs ≤ E := by omega
  obtain ⟨cp,f3,m3⟩ := mcpLoop_sem (n:=2^25) (src:=C) (str:=1) (dst:=E) I s2 m2
    (by decide) (by omega) hR (by omega) (by omega)
    (fun p hp => Or.inl (by omega)) (fun p _ => by omega) r2ySr r2yDs r2yStr
  have z3 := size_sem I (mcpLoop (2^25)) s2
  generalize semXIR I (mcpLoop (2^25)) s2 = s3 at cp f3 m3 z3 ⊢
  let b4 := XIR.blk [.op .or rA0 shQ shQ]
  obtain ⟨m4,z4,f4⟩ := block54 I s3 m3 [.op .or rA0 shQ shQ] (by decide)
  have r4rA0 : rd (semXIR I b4 s3).M rA0 = toWord E := by
    have hs := m3.1
    simp only [b4, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [eval_or,BitVec.or_self,(f3 shQ (by unfold KeepC; decide) (Or.inl (lt_of_lt_of_le (by decide) hR))).trans ((fr2shQ).trans (r1shQ))]
  have fr4shJ : rd (semXIR I b4 s3).M shJ = rd s3.M shJ := rd_blk_of_not_dst I [.op .or rA0 shQ shQ] s3 (by simp +decide)
  have fr4shQ : rd (semXIR I b4 s3).M shQ = rd s3.M shQ := rd_blk_of_not_dst I [.op .or rA0 shQ shQ] s3 (by simp +decide)
  generalize semXIR I b4 s3 = s4 at m4 z4 f4 r4rA0 fr4shJ fr4shQ ⊢
  have j4 : rd s4.M shJ = toWord j := (fr4shJ).trans ((f3 shJ (by unfold KeepC; decide) (Or.inl (lt_of_lt_of_le (by decide) hR))).trans ((fr2shJ).trans ((fr1shJ).trans (hJ))))
  have F : ∀ x, regs ≤ x → (x < E ∨ E+2^25 ≤ x) → rd s4.M x = rd s0.M x := by
    intro x hx h
    rw [f4 x hx,f3 x (keepC_of_regs hx) h,f2 x hx,f1 x hx]
  have T := (transfer54 (M:=s4.M) (N:=s0.M) (fun x hx h => F x hx (Or.inl (by omega)))).1 ht
  have Y : ∀ p < 2^25, rdK s4.M (E+p) = pad54 c p := by
    intro p hp
    rw [rdK_eq (f4 _ (by omega)),rdK_eq (cp p hp),one_mul,rdK_eq (f2 _ (by omega)),rdK_eq (f1 _ (by omega)),hc p hp]
  have htb : hTb+26*26 ≤ hCRe := by decide
  obtain ⟨out,f5,m5⟩ := fwd2NIR_sem (N:=26) (ℓ:=25) (A:=E) (tb:=hTb) I s4 m4 (by decide)
    (by decide) hR (by omega) (by omega) (by decide) (by decide) (Or.inl (by omega)) r4rA0 T Y
  refine ⟨m5,(size_sem ..).trans (z4.trans (z3.trans (z2.trans z1))),?_,?_,
    fun x hx h => (f5 x hx h).trans (F x hx h)⟩
  · exact (Lvm.X.frame I (fwd2NIR 26 25 hTb) s4
      (Subfield32.NTT.wf_fwd2NIR 26 25 hTb) m4 shJ (by decide)
      (Subfield32.NTT.fwd2NIR_nw 26 25 hTb (Or.inr (by decide)))).trans j4
  · intro p hp
    exact (out p hp).trans (fwdRun_enc point_xor (point_injOn_N (n:=26) (by decide))
      (m:=16) (n:=25) (by decide) (by decide) c (pad54 c) (fun _ => rfl) hp)

private def coordFrame54 (M N : Mem) (C E : ℕ) :=
  ∀ x, regs ≤ x → (x < yA hBFD 25 ∨ FD.tA hBFD 25 ≤ x) →
    (x < C ∨ C+2^25 ≤ x) → (x < E ∨ E+2^25 ≤ x) → rd M x = rd N x

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem coord54 (I : Array Word) (s : St) (m : Inv s.M)
    {T : List ℕ} {y : ℕ → BF64} {j C E : ℕ} (hj : j < 2) (hJ : rd s.M shJ = toWord j)
    (hz : fdEnd hBFD 25 ≤ s.M.size) (hl : T.length = 65538) (hn : ∀ p ∈ T, p < 2^25)
    (hm : Subfield32.FD.LamOk 26 25 hBFD T s.M) (ht : table54 s.M)
    (hy : ∀ p < 2^25, rdK s.M (XGB.bfD 0 6+j+2*p) = y p)
    (hC : hCRe+j*hPsiStr = C) (hE : hERe+j*hPsiStr = E)
    (hc : hCRe ≤ C) (hce : C+2^25 ≤ E) (he : E+2^25 ≤ hBFD) :
    let t := semXIR I pigeonCoordBody s
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M shJ = toWord (j+1) ∧
    vec54 t.M C (decoded54 T y) ∧ enc54 t.M E (decoded54 T y) ∧ coordFrame54 t.M s.M C E := by
  dsimp only
  have sc := splitBlk54 I [.const shT0 (toWord hPsiStr),.op .mul shBase shJ shT0,.const shT0 (toWord hCRe),.op .add shBase shBase shT0]
    [.const ySr (toWord (outA hBFD 25)),.const yStr 1,.op .or yDs shBase shBase]
  have se := splitBlk54 I [.const shT0 (toWord hPsiStr),.op .mul shQ shJ shT0,.const shT0 (toWord hERe),.op .add shQ shQ shT0]
    [.op .or ySr shBase shBase,.const yStr 1,.op .or yDs shQ shQ]
  simp only [List.cons_append,List.nil_append] at sc se
  rw [pigeonCoordBody,semXIR_seq,semXIR_seq,semXIR_seq]
  obtain ⟨ma,za,ja,ca,fa⟩ := lane54 I s m hj hJ hz hl hn hm hy
  generalize semXIR I (Subfield32.FD.laneIR 26 25 65538 hBFD) _ = a at ma za ja ca fa ⊢
  rw [semXIR_seq,sc,semXIR_seq,semXIR_seq,semXIR_seq]
  have hr : regs ≤ C := le_trans (by decide) hc
  obtain ⟨mb,zb,jb,bb,cb,fb⟩ := padCopy54 I a ma ja hC hr (by omega) (by rw [za]; exact hz) ca
  generalize semXIR I (.loopK yC yN (toWord (2^25-65536)) zeroBody) _ = b at mb zb jb bb cb fb ⊢
  rw [semXIR_seq,se,semXIR_seq,semXIR_seq,semXIR_seq]
  have tb : table54 b.M := by
    refine (transfer54 (M:=b.M) (N:=s.M) ?_).1 ht
    intro x hx h
    exact (fb x hx (Or.inl (lt_of_lt_of_le h hc))).trans (fa x hx (Or.inl (lt_of_lt_of_le h (by decide))))
  obtain ⟨md,zd,jd,ed,fd⟩ := fwd54 I b mb jb bb hE hc hce he (by rw [zb,za]; exact hz) tb cb
  generalize semXIR I (fwd2NIR 26 25 hTb) _ = d at md zd jd ed fd ⊢
  obtain ⟨mf,zf,ff⟩ := block54 I d md [.op .add shJ shJ cOne] (by decide)
  refine ⟨mf,zf.trans (zd.trans (zb.trans za)),?_,?_,?_,?_⟩
  · simp only [sem_blk,runPrims,List.foldl,Prim.run]
    rw [rd_set_self (reg54 md (by decide)),XOp.eval,jd,one54 md,toWord_add]
  · intro p hp
    have hx : regs ≤ C+p := by omega
    rw [rdK_eq (ff _ hx),rdK_eq (fd _ hx (Or.inl (by omega))),cb p (by omega),pad54,dite_eq_left hp]
  · intro p hp
    exact (rdK_eq (ff _ (by omega))).trans (ed p hp)
  · intro x hx h h1 h2
    rw [ff x hx,fd x hx h2,fb x hx h1,fa x hx h]

private theorem twice54 (I : Array Word) {c n : ℕ} (b : XIR) (s : St) (m : Inv s.M)
    (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = 2) :
    semXIR I (.loopK c n 2 b) s = decS c (semXIR I b
      (decS c (semXIR I b ⟨entryK c n 2 s.M,s.o⟩))) := by
  rw [loopK_eq I b s m hc hcr hn hN,show (2 : Word).toNat = 2 by decide,iterL,iterL,iterL]

private theorem narrow54 {M N : Mem} {C E : ℕ} (f : coordFrame54 M N C E)
    (hc : hCRe ≤ C) (hce : C+2^25 ≤ E) (he : E+2^25 ≤ hBFD) :
    scratch54 M N := by
  intro x hx h
  rcases h with h|h
  · exact f x hx (Or.inl (lt_of_lt_of_le h (by decide))) (Or.inl (by omega)) (Or.inl (by omega))
  · have h' : hBFD ≤ x := le_trans (by decide) h
    exact f x hx (Or.inr (le_trans (by decide) h)) (Or.inr (by omega)) (Or.inr (by omega))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 600000 in
private theorem both54 (I : Array Word) (s : St) (m : Inv s.M)
    {T : List ℕ} {V : ℕ → E2} (hJ : rd s.M shJ = 0) (hU : rd s.M shU1 = 2)
    (hz : fdEnd hBFD 25 ≤ s.M.size) (hl : T.length = 65538) (hn : ∀ p ∈ T, p < 2^25)
    (hm : Subfield32.FD.LamOk 26 25 hBFD T s.M) (ht : table54 s.M) (hv : vals54 s.M V) :
    let t := semXIR I (.loopK shU0 shU1 2 pigeonCoordBody) s
    let r := decoded54 T (fun p => (V p).re)
    let i := decoded54 T (fun p => (V p).im)
    Inv t.M ∧ scratch54 t.M s.M ∧ vec54 t.M hCRe r ∧ vec54 t.M hCIm i ∧ enc54 t.M hERe r ∧ enc54 t.M hEIm i := by
  dsimp only
  rw [twice54 I _ s m (by decide) (by decide) (by decide) hU]
  let a : St := ⟨entryK shU0 shU1 2 s.M,s.o⟩
  have ma : Inv a.M := inv_entryK m (by decide)
  have fa : heap54 a.M s.M := regEntry54 _ (by decide)
  have la := lamMove54 hl hm (M:=a.M) (fun x hx _ => fa x (le_trans (by decide) hx))
  have va := (transfer54 (M:=a.M) (N:=s.M) (fun x hx _ => fa x hx))
  have ya : ∀ p < 2^25, rdK a.M (XGB.bfD 0 6+0+2*p) = (V p).re :=
    fun p hp => congrArg (fun e : E2 => e.re) (va.2.1 hv p hp)
  obtain ⟨mb,zb,jb,rb,eb,fb⟩ := coord54 (C:=hCRe) (E:=hERe) (j:=0) I a ma (by decide)
    ((entryK_frame _ (by decide) (by decide)).trans hJ) (by simpa only [a,size_entryK] using hz)
    hl hn la (va.1 ht) ya rfl rfl (by decide) (by decide) (by decide)
  generalize semXIR I pigeonCoordBody a = b at mb zb jb rb eb fb ⊢
  let d := decS shU0 b
  have md : Inv d.M := inv_decS mb (by decide)
  have fd : heap54 d.M b.M := regDec54 _ (by decide)
  have nb := narrow54 fb (by decide) (by decide) (by decide)
  have vd := transfer54 (M:=d.M) (N:=a.M) (fun x hx h => (fd x hx).trans (nb x hx (Or.inl h)))
  have ld := lamMove54 hl la (M:=d.M) (fun x hx h =>
    have hx' : regs ≤ x := le_trans (by decide) hx
    (fd x hx').trans (fb x hx' h (Or.inr (le_trans (by decide) hx)) (Or.inr (le_trans (by decide) hx))))
  have yd : ∀ p < 2^25, rdK d.M (XGB.bfD 0 6+1+2*p) = (V p).im := by
    intro p hp
    rw [Nat.add_right_comm]
    exact congrArg (fun e : E2 => e.im) (vd.2.1 (va.2.1 hv) p hp)
  have zd : fdEnd hBFD 25 ≤ d.M.size := by
    rw [show d = decS shU0 b by rfl,size_decS,zb]
    simpa only [a,size_entryK] using hz
  obtain ⟨me,_,_,ie,ee,fe⟩ := coord54 (C:=hCIm) (E:=hEIm) (j:=1) I d md (by decide)
    ((rd_decS (by decide) _).trans jb) zd hl hn ld (vd.1 (va.1 ht)) yd rfl rfl (by decide) (by decide) (by decide)
  generalize semXIR I pigeonCoordBody d = e at me ie ee fe ⊢
  have ne := narrow54 fe (by decide) (by decide) (by decide)
  have ff : heap54 (decS shU0 e).M e.M := regDec54 _ (by decide)
  refine ⟨inv_decS me (by decide),?_,?_,?_,?_,?_⟩
  · intro x hx h
    rw [ff x hx,ne x hx h,fd x hx,nb x hx h,fa x hx]
  · intro p hp
    have hx : regs ≤ hCRe+p := le_trans (by decide : regs ≤ hCRe) (Nat.le_add_right ..)
    have h : hCRe+p < hCIm := by unfold hCRe hCIm; omega
    rw [rdK_eq (ff _ hx),rdK_eq (fe _ hx (Or.inl (lt_of_lt_of_le h (by decide))) (Or.inl h)
      (Or.inl (lt_of_lt_of_le h (by decide)))),rdK_eq (fd _ hx),rb p hp]
  · intro p hp
    exact (rdK_eq (ff _ (le_trans (by decide : regs ≤ hCIm) (Nat.le_add_right ..)))).trans (ie p hp)
  · intro p hp
    have hx : regs ≤ hERe+p := le_trans (by decide : regs ≤ hERe) (Nat.le_add_right ..)
    have h : hERe+p < hEIm := by unfold hERe hEIm; omega
    rw [rdK_eq (ff _ hx),rdK_eq (fe _ hx (Or.inl (lt_of_lt_of_le h (by decide)))
      (Or.inr (le_trans (by decide : hCIm+2^25 ≤ hERe) (Nat.le_add_right ..))) (Or.inl h)),rdK_eq (fd _ hx),eb p hp]
  · intro p hp
    exact (rdK_eq (ff _ (le_trans (by decide : regs ≤ hEIm) (Nat.le_add_right ..)))).trans (ee p hp)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
private theorem lam54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {b : ℕ} {S : List ℕ}
    (hb : b < 10) (hBlk : rd s0.M shBlk = toWord b)
    (hz : fdEnd hBFD 25 ≤ s0.M.size) (hS : pos54 s0.M S)
    (hA : S.length = 1563868) (hn : ∀ p ∈ S, p < 2^25) :
    let t := semXIR I (Subfield32.FD.lamIR 26 25 65538 hBFD) (semXIR I (mcpLoop 65538)
      (semXIR I (.blk [.const yStr 1,.const yDs (toWord (sA hBFD))])
      (semXIR I (.blk [.const shT0 65538,.op .mul ySr shBlk shT0,.const shT0 (toWord hPass),.op .add ySr ySr shT0]) s0)))
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shBlk = toWord b ∧ scratch54 t.M s0.M ∧
    Subfield32.FD.LamOk 26 25 hBFD (sliceBlk S 65538 b) t.M := by
  dsimp only
  let b1 := XIR.blk [.const shT0 65538, .op .mul ySr shBlk shT0, .const shT0 (toWord hPass), .op .add ySr ySr shT0]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shT0 65538, .op .mul ySr shBlk shT0, .const shT0 (toWord hPass), .op .add ySr ySr shT0] (by decide)
  have r1ySr : rd (semXIR I b1 s0).M ySr = toWord (hPass+b*65538) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,XOp.eval,hBlk,show (65538 : Word) = toWord 65538 by rfl,toWord_mul',toWord_add,Nat.add_comm]
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shT0 65538, .op .mul ySr shBlk shT0, .const shT0 (toWord hPass), .op .add ySr ySr shT0] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1ySr fr1shBlk ⊢
  let b2 := XIR.blk [.const yStr 1, .const yDs (toWord (sA hBFD))]
  obtain ⟨m2,z2,f2⟩ := block54 I s1 m1 [.const yStr 1, .const yDs (toWord (sA hBFD))] (by decide)
  have r2yStr : rd (semXIR I b2 s1).M yStr = 1 := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r2yDs : rd (semXIR I b2 s1).M yDs = toWord (sA hBFD) := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have fr2shBlk : rd (semXIR I b2 s1).M shBlk = rd s1.M shBlk := rd_blk_of_not_dst I [.const yStr 1, .const yDs (toWord (sA hBFD))] s1 (by simp +decide)
  have fr2ySr : rd (semXIR I b2 s1).M ySr = rd s1.M ySr := rd_blk_of_not_dst I [.const yStr 1, .const yDs (toWord (sA hBFD))] s1 (by simp +decide)
  generalize semXIR I b2 s1 = s2 at m2 z2 f2 r2yStr r2yDs fr2shBlk fr2ySr ⊢
  obtain ⟨cp,f3,m3⟩ := mcpLoop_sem (n:=65538) (src:=hPass+b*65538) (str:=1) (dst:=sA hBFD) I s2 m2
    (by decide) (by unfold hPass; omega) (by decide) (by decide) (by rw [z2,z1]; exact le_trans (by decide) hz)
    (fun p hp => Or.inl (by unfold sA hBFD hPass; omega))
    (fun p _ => by unfold regs hPass; omega) (fr2ySr.trans r1ySr) r2yDs r2yStr
  have z3 := size_sem I (mcpLoop 65538) s2
  generalize semXIR I (mcpLoop 65538) s2 = s3 at cp f3 m3 z3 ⊢
  have j3 := (f3 shBlk (by unfold KeepC; decide) (by decide)).trans (fr2shBlk.trans (fr1shBlk.trans hBlk))
  let T := sliceBlk S 65538 b
  have hl : T.length = 65538 := sliceBlk_length (by omega)
  have hs : ∀ p < T.length, rd s3.M (sA hBFD+p) = toWord (T.getD p 0) := by
    intro p hp
    have hp' : p < 65538 := by omega
    have hx : regs ≤ hPass+b*65538+p := by unfold regs hPass; omega
    rw [cp p hp',one_mul,f2 _ hx,f1 _ hx,Nat.add_assoc,hS _ (by omega)]
    simp only [T,sliceBlk,List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,ite_eq_left hp']
  have lam := Subfield32.FD.lamIR_sem (N:=26) (ℓ:=25) (B:=hBFD) (S:=T) I s3 m3
    (by decide) (by decide) (by decide) (by rw [z3,z2,z1]; exact hz) (by decide) (by omega)
    (fun p hp => hn p (sliceBlk_subset hp)) hs
  rw [hl] at lam
  obtain ⟨hL,m4,_,f4⟩ := lam
  refine ⟨m4,(size_sem ..).trans (z3.trans (z2.trans z1)),?_,?_,hL⟩
  · exact (Lvm.X.frame I (Subfield32.FD.lamIR 26 25 65538 hBFD) s3
      (Subfield32.Frame.wf_lamIR 26 25 65538 hBFD) m3 shBlk (by decide)
      (Subfield32.Frame.nw_lamIR 26 25 65538 hBFD (by decide))).trans j3
  · intro x hx h
    rw [f4 x hx (h.imp (fun hh => lt_of_lt_of_le hh (by decide)) Or.inr),
      f3 x (keepC_of_regs hx) (h.imp (fun hh => lt_of_lt_of_le hh (by decide)) (fun hh => le_trans (by decide) hh)),
      f2 x hx,f1 x hx]

private theorem scratch54.low {M N : Mem} (f : scratch54 M N) : low54 M N :=
  fun x hx h => f x hx (Or.inl h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem decode54 (I : Array Word) (s0 : St) (m0 : Inv s0.M)
    {b : ℕ} {V : ℕ → E2} {S : List ℕ} (hBlk : rd s0.M shBlk = toWord b)
    (hz : fdEnd hBFD 25 ≤ s0.M.size) (ht : table54 s0.M) (hv : vals54 s0.M V)
    (hl : (sliceBlk S 65538 b).length = 65538) (hn : ∀ p ∈ S, p < 2^25)
    (hm : Subfield32.FD.LamOk 26 25 hBFD (sliceBlk S 65538 b) s0.M) :
    let t := semXIR I (.loopK shU0 shU1 2 pigeonCoordBody) (semXIR I (.blk [.const shJ 0,.const shU1 2]) s0)
    let r := cr54 S V b
    let i := ci54 S V b
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shBlk = toWord b ∧ scratch54 t.M s0.M ∧
    vec54 t.M hCRe r ∧ vec54 t.M hCIm i ∧ enc54 t.M hERe r ∧ enc54 t.M hEIm i := by
  dsimp only
  let b1 := XIR.blk [.const shJ 0, .const shU1 2]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shJ 0, .const shU1 2] (by decide)
  have r1shJ : rd (semXIR I b1 s0).M shJ = 0 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1shU1 : rd (semXIR I b1 s0).M shU1 = 2 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shJ 0, .const shU1 2] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shJ r1shU1 fr1shBlk ⊢
  have v := transfer54 (M:=s1.M) (N:=s0.M) (fun x hx _ => f1 x hx)
  have l := lamMove54 hl hm (M:=s1.M) (fun x hx _ => f1 x (le_trans (by decide) hx))
  obtain ⟨m2,f2,o2⟩ := both54 I s1 m1 r1shJ r1shU1 (by rw [z1]; exact hz) hl
    (fun p hp => hn p (sliceBlk_subset hp)) l (v.1 ht) (v.2.1 hv)
  refine ⟨m2,(size_sem ..).trans z1,?_,fun x hx h => (f2 x hx h).trans (f1 x hx),o2⟩
  have hcb_ab : Lvm6.FD.AllBelow 240 pigeonCoordBody := by
    refine ⟨by simp +decide [Lvm6.FD.AllBelow, Prim.dst, ySr, yStr, yDs],
      Lvm6.FD.allBelow_mono (by decide) (Lvm6.X.allBelow_mcpLoop _),
      Lvm6.FD.allBelow_mono (by decide) (Subfield32.Frame.allBelow_laneIR 26 25 65538 hBFD),
      by simp +decide [Lvm6.FD.AllBelow, Prim.dst, shT0, shBase, ySr, yStr, yDs],
      Lvm6.FD.allBelow_mono (by decide) (Lvm6.X.allBelow_mcpLoop _),
      by simp +decide [Lvm6.FD.AllBelow, Prim.dst, yV, shT0, yDs, yN],
      ⟨by decide, by decide, by simp +decide [Lvm6.FD.AllBelow, zeroBody, Prim.dst, cTmp, yDs]⟩,
      by simp +decide [Lvm6.FD.AllBelow, Prim.dst, shT0, shQ, ySr, yStr, yDs],
      Lvm6.FD.allBelow_mono (by decide) (Lvm6.X.allBelow_mcpLoop _),
      by simp +decide [Lvm6.FD.AllBelow, Prim.dst, rA0],
      Lvm6.FD.allBelow_mono (by decide) (Subfield32.Frame.allBelow_fwd2NIR 26 25 hTb),
      by simp +decide [Lvm6.FD.AllBelow, Prim.dst, shJ]⟩
  have hcb_wf : WF pigeonCoordBody :=
    ⟨by simp +decide [WF, Prim.dst, ySr, yStr, yDs, regs],
     Lvm6.X.wf_mcpLoop _,
     Subfield32.Frame.wf_laneIR 26 25 65538 hBFD,
     by simp +decide [WF, Prim.dst, shT0, shBase, ySr, yStr, yDs, regs],
     Lvm6.X.wf_mcpLoop _,
     by simp +decide [WF, Prim.dst, yV, shT0, yDs, yN, regs],
     ⟨⟨by decide, by decide, by decide⟩, by decide,
       by simp +decide [Writes, zeroBody, Prim.dst, yC, yDs, cTmp],
       by simp +decide [WF, zeroBody, Prim.dst, yDs, regs]⟩,
     by simp +decide [WF, Prim.dst, shT0, shQ, ySr, yStr, yDs, regs],
     Lvm6.X.wf_mcpLoop _,
     by simp +decide [WF, Prim.dst, rA0, regs],
     Subfield32.NTT.wf_fwd2NIR 26 25 hTb,
     by simp +decide [WF, Prim.dst, shJ, regs]⟩
  have hloop_wf : WF (.loopK shU0 shU1 2 pigeonCoordBody) :=
    ⟨⟨by decide, by decide, by decide⟩, by decide,
      Lvm6.FD.nw_of_allBelow (by decide : 240 ≤ shU0) hcb_ab, hcb_wf⟩
  refine (Lvm.X.frame I (.loopK shU0 shU1 2 pigeonCoordBody) s1 hloop_wf
    m1 shBlk (by decide) ?_).trans (fr1shBlk.trans hBlk)
  exact not_or.mpr ⟨by decide, not_or.mpr ⟨by decide, Lvm6.FD.nw_of_allBelow (by decide : 240 ≤ shBlk) hcb_ab⟩⟩

private theorem tally54 (I : Array Word) (s0 : St) (m0 : Inv s0.M)
    {b : ℕ} {V : ℕ → E2} {S : List ℕ} {r i : Co54} (hBlk : rd s0.M shBlk = toWord b)
    (hA : S.length = 1563868) (hn : ∀ p ∈ S, p < 2^25)
    (hv : vals54 s0.M V) (hs : pos54 s0.M S) (er : enc54 s0.M hERe r) (ei : enc54 s0.M hEIm i) :
    let t := semXIR I (.loopK shC1 shN1 1563868 agreeBody)
      (semXIR I (.blk [.const shAg 0,.const shJ 0,.const shN1 1563868]) s0)
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shBlk = toWord b ∧
    rd t.M shAg = toWord (cnt54 S V r i) ∧ heap54 t.M s0.M := by
  dsimp only
  let b1 := XIR.blk [.const shAg 0, .const shJ 0, .const shN1 1563868]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shAg 0, .const shJ 0, .const shN1 1563868] (by decide)
  have r1shAg : rd (semXIR I b1 s0).M shAg = 0 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1shJ : rd (semXIR I b1 s0).M shJ = 0 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1shN1 : rd (semXIR I b1 s0).M shN1 = 1563868 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shAg 0, .const shJ 0, .const shN1 1563868] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shAg r1shJ r1shN1 fr1shBlk ⊢
  have v := transfer54 (M:=s1.M) (N:=s0.M) (fun x hx _ => f1 x hx)
  obtain ⟨m2,a2,f2⟩ := agreeLoop54 (r:=r) (i:=i) I s1 m1 hA hn (v.2.1 hv) (v.2.2 hs)
    (fun p hp => (rdK_eq (f1 _ (le_trans (by decide : regs ≤ hERe) (Nat.le_add_right ..)))).trans (er p hp))
    (fun p hp => (rdK_eq (f1 _ (le_trans (by decide : regs ≤ hEIm) (Nat.le_add_right ..)))).trans (ei p hp))
    r1shJ r1shAg r1shN1
  refine ⟨m2,(size_sem ..).trans z1,?_,a2,fun x hx => (f2 x hx).trans (f1 x hx)⟩
  exact (Lvm.X.frame I (.loopK shC1 shN1 1563868 agreeBody) s1 ((wellFormed_iff _).1 (by decide))
    m1 shBlk (by decide) (by simp +decide [Writes,agreeBody,Prim.dst])).trans (fr1shBlk.trans hBlk)

private theorem vecMove54 {M N : Mem} {c : Co54} {C : ℕ} (f : heap54 M N) (h : regs ≤ C)
    (v : vec54 N C c) : vec54 M C c :=
  fun x hx => (rdK_eq (f _ (le_trans h (Nat.le_add_right ..)))).trans (v x hx)

private theorem colsMove54 {M N : Mem} {r i : Co54} (f : low54 M N) (h : cols54 N r i) : cols54 M r i := by
  constructor
  · intro p hp
    exact (rdK_eq (f _ (by change 256 ≤ 11000000000+p; omega)
      (by change 11000000000+p < 14180000000; omega))).trans (h.1 p hp)
  · intro p hp
    exact (rdK_eq (f _ (by change 256 ≤ 11000000000+33554432+p; omega)
      (by change 11000000000+33554432+p < 14180000000; omega))).trans (h.2 p hp)

private theorem choose54 (I : Array Word) (s0 : St) (m0 : Inv s0.M)
    {b : ℕ} {V : ℕ → E2} {S : List ℕ} {r i : Co54}
    (hBlk : rd s0.M shBlk = toWord b) (hz : fdEnd hBFD 25 ≤ s0.M.size)
    (hA : S.length = 1563868) (ha : rd s0.M shAg = toWord (cnt54 S V r i))
    (hr : vec54 s0.M hCRe r) (hi : vec54 s0.M hCIm i) :
    let t := semXIR I (.ite shT1 (.blk []) writeCol0IR)
      (semXIR I (.blk [.const shT0 1563850,.op .ltu shT1 shAg shT0]) s0)
    Inv t.M ∧ rd t.M shBlk = toWord b ∧ outFrame54 t.M s0.M ∧
    (win54 S V r i → cols54 t.M r i) ∧ (¬win54 S V r i → heap54 t.M s0.M) := by
  dsimp only
  let b1 := XIR.blk [.const shT0 1563850, .op .ltu shT1 shAg shT0]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shT0 1563850, .op .ltu shT1 shAg shT0] (by decide)
  have r1shT1 : rd (semXIR I b1 s0).M shT1 = XOp.ltu.eval (toWord (cnt54 S V r i)) (toWord 1563850) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [ha]; rfl
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shT0 1563850, .op .ltu shT1 shAg shT0] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shT1 fr1shBlk ⊢
  have hcnt : cnt54 S V r i < 2^64 :=
    lt_of_le_of_lt (List.length_filter_le ..) (by rw [hA]; decide)
  have test : rd s1.M shT1 = 0 ↔ win54 S V r i := by
    rw [r1shT1]
    exact ltu54 hcnt (by decide)
  rw [semXIR_ite]
  split
  · next h =>
    obtain ⟨m,c,f⟩ := write54 I s1 m1 (by rw [z1]; exact hz)
      (vecMove54 f1 (by decide) hr) (vecMove54 f1 (by decide) hi)
    refine ⟨m,?_,fun x hx h1 h2 => (f x hx h1 h2).trans (f1 x hx),fun _ => c,
      fun h' => False.elim (h' (test.mp h))⟩
    exact (frame_of_writesRegLT I writeCol0IR s1 ((wellFormed_iff _).1 (by decide))
      m1 (bound:=208) (by decide) (by decide) (by decide)).trans (fr1shBlk.trans hBlk)
  · next h =>
    exact ⟨m1,fr1shBlk.trans hBlk,fun x hx _ _ => f1 x hx,
      fun h' => False.elim (h (test.mpr h')),fun _ => f1⟩

private def finalFrame54 (M N : Mem) :=
  ∀ x, regs ≤ x → (x < hCRe ∨ fdEnd hBFD 25 ≤ x) →
    (x < XGB.colBD 0 ∨ XGB.colBD 0 + 65542 ≤ x) →
    (x < XGB.colBD 0 + XGB.strD 0 ∨ XGB.colBD 0 + XGB.strD 0 + 65542 ≤ x) →
    rd M x = rd N x

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem attempt54 (I : Array Word) (s : St) (m : Inv s.M)
    {b : ℕ} {V : ℕ → E2} {S : List ℕ}
    (hb : b < 10) (hBlk : rd s.M shBlk = toWord b) (hz : fdEnd hBFD 25 ≤ s.M.size)
    (ht : table54 s.M) (hv : vals54 s.M V) (hs : pos54 s.M S)
    (hA : S.length = 1563868) (hn : ∀ p ∈ S, p < 2^25) :
    let t := semXIR I pigeonBlockBody s
    let r := cr54 S V b
    let i := ci54 S V b
    Inv t.M ∧ rd t.M shBlk = toWord (b+1) ∧ finalFrame54 t.M s.M ∧
    (win54 S V r i → cols54 t.M r i) ∧ (¬win54 S V r i → low54 t.M s.M) := by
  dsimp only
  have sp := splitBlk54 I [.const shT0 65538,.op .mul ySr shBlk shT0,.const shT0 (toWord hPass),.op .add ySr ySr shT0]
    [.const yStr 1,.const yDs (toWord (sA hBFD))]
  simp only [List.cons_append,List.nil_append] at sp
  rw [pigeonBlockBody,semXIR_seq,sp,semXIR_seq,semXIR_seq]
  obtain ⟨ma,za,ja,fa,la⟩ := lam54 I s m hb hBlk hz hs hA hn
  generalize semXIR I (Subfield32.FD.lamIR 26 25 65538 hBFD) _ = a at ma za ja fa la ⊢
  have va := transfer54 fa.low
  rw [semXIR_seq,semXIR_seq]
  obtain ⟨mb,zb,jb,fb,rb,ib,er,ei⟩ := decode54 I a ma ja (by rw [za]; exact hz) (va.1 ht)
    (va.2.1 hv) (sliceBlk_length (by omega)) hn la
  generalize semXIR I (.loopK shU0 shU1 2 pigeonCoordBody) _ = d at mb zb jb fb rb ib er ei ⊢
  have vb := transfer54 fb.low
  rw [semXIR_seq,semXIR_seq]
  obtain ⟨mc,zc,jc,ac,fc⟩ := tally54 I d mb jb hA hn (vb.2.1 (va.2.1 hv)) (vb.2.2 (va.2.2 hs)) er ei
  generalize semXIR I (.loopK shC1 shN1 1563868 agreeBody) _ = c at mc zc jc ac fc ⊢
  rw [semXIR_seq,semXIR_seq]
  obtain ⟨me,je,fe,yes,no⟩ := choose54 I c mc jc (by rw [zc,zb,za]; exact hz) hA ac
    (vecMove54 fc (by decide) rb) (vecMove54 fc (by decide) ib)
  generalize semXIR I (.ite shT1 (.blk []) writeCol0IR) _ = e at me je fe yes no ⊢
  obtain ⟨mf,_,ff⟩ := block54 I e me [.op .add shBlk shBlk cOne] (by decide)
  refine ⟨mf,?_,?_,fun w => colsMove54 (fun x hx _ => ff x hx) (yes w),?_⟩
  · simp only [sem_blk,runPrims,List.foldl,Prim.run]
    rw [rd_set_self (reg54 me (by decide)),XOp.eval,je,one54 me,toWord_add]
  · intro x hx h h1 h2
    rw [ff x hx,fe x hx h1 h2,fc x hx,fb x hx h,fa x hx h]
  · intro w x hx h
    rw [ff x hx,no w x hx,fc x hx,fb.low x hx h,fa.low x hx h]

private theorem input54 {M N : Mem} {S : List ℕ} {V : ℕ → E2} (f : finalFrame54 M N)
    (ht : table54 N) (hv : vals54 N V) (hs : pos54 N S) :
    table54 M ∧ vals54 M V ∧ pos54 M S := by
  have high : ∀ x, hTb ≤ x → x < hCRe → rd M x = rd N x := fun x hx h =>
    f x (le_trans (by decide) hx) (Or.inl h) (Or.inr (le_trans (by decide) hx)) (Or.inr (le_trans (by decide) hx))
  have low : ∀ x, regs ≤ x → x < XGB.colBD 0 → rd M x = rd N x := fun x hx h =>
    f x hx (Or.inl (lt_of_lt_of_le h (by decide))) (Or.inl h) (Or.inl (lt_of_lt_of_le h (by decide)))
  refine ⟨fun v hv i hi => (rdK_eq (high _ (by omega) (by unfold hTb hCRe; omega))).trans (ht v hv i hi),
    ?_,fun p hp => (high _ (by unfold hTb hPass; omega) (by unfold hPass hCRe; omega)).trans (hs p hp)⟩
  intro p hp
  refine Eq.trans ?_ (hv p hp)
  unfold rdE2
  rw [rdK_eq (low (XGB.bfD 0 6 + 2*p) (by change 256 ≤ 10536091648+2*p; omega)
    (by change 10536091648+2*p < 11000000000; omega)),
    rdK_eq (low (XGB.bfD 0 6 + 2*p+1) (by change 256 ≤ 10536091648+2*p+1; omega)
    (by change 10536091648+2*p+1 < 11000000000; omega))]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
private theorem pigeonFD1IR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {S : List ℕ} {V : ℕ → E2} {cRe cIm : Fin 65536 → BF64}
    (hsz : fdEnd hBFD 25 ≤ s.M.size)
    (hTbV : ∀ v < 26, ∀ i < 26, rdK s.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0)
    (hV : ∀ j < 2^25, rdE2 s.M (XGB.bfD 0 6 + 2*j) = V j)
    (hS : ∀ i < 1563868, rd s.M (hPass + i) = toWord (S.getD i 0))
    (hnd : S.Nodup) (hA : S.length = 1563868) (hSn : ∀ j ∈ S, j < 2^25)
    (herr : ((S.take 1563868).toFinset.filter fun j => (V j).re ≠ encN point cRe j ∨ (V j).im ≠ encN point cIm j).card ≤ 18) :
    let t := semXIR I pigeonFD1IR s
    (∀ x < 65542, rdK t.M (XGB.colBD 0 + x) = if hx : x < 65536 then cRe ⟨x,hx⟩ else 0) ∧
    (∀ x < 65542, rdK t.M (XGB.colBD 0 + XGB.strD 0 + x) = if hx : x < 65536 then cIm ⟨x,hx⟩ else 0) ∧
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hCRe ∨ fdEnd hBFD 25 ≤ x) →
      (x < XGB.colBD 0 ∨ XGB.colBD 0 + 65542 ≤ x) →
      (x < XGB.colBD 0 + XGB.strD 0 ∨ XGB.colBD 0 + XGB.strD 0 + 65542 ≤ x) →
      rd t.M x = rd s.M x := by
  dsimp only
  have ho := Lvm6.FD.sem_oF I pigeonFD1IR s (by
    have h0 := stepHGlueIR_wf_fixed_out.2.2.2.2.2.2
    simp only [stepHGlueIR, hasOutF, Bool.or_eq_false_iff] at h0
    exact h0.2.2.2.2)
  have hz := size_sem I pigeonFD1IR s
  obtain ⟨ex,unique⟩ := winners54 hnd hA hSn herr
  rw [pigeonFD1IR,semXIR_seq] at ho hz ⊢
  let b1 := XIR.blk [.const shBlk 0, .const shBlkN 10]
  obtain ⟨m1,z1,f1⟩ := block54 I s hM [.const shBlk 0, .const shBlkN 10] (by decide)
  have r1shBlk : rd (semXIR I b1 s).M shBlk = 0 := by
    have hs := hM.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1shBlkN : rd (semXIR I b1 s).M shBlkN = 10 := by
    have hs := hM.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  generalize semXIR I b1 s = s1 at m1 z1 f1 r1shBlk r1shBlkN  ho hz ⊢
  let P := fun (k : ℕ) (u : St) =>
    Inv u.M ∧ u.M.size = s.M.size ∧ rd u.M shBlk = toWord k ∧ finalFrame54 u.M s.M ∧
    ((∃ b < k, win54 S V (cr54 S V b) (ci54 S V b)) → cols54 u.M cRe cIm)
  have h0 : P 0 ⟨entryK shBlkC shBlkN 10 s1.M,s1.o⟩ := by
    refine ⟨inv_entryK m1 (by decide),(size_entryK ..).trans z1,(entryK_frame _ (by decide) (by decide)).trans r1shBlk,
      fun x hx _ _ _ => (regEntry54 _ (by decide) x hx).trans (f1 x hx),?_⟩
    rintro ⟨b,hb,_⟩
    omega
  have step : ∀ b u, b < 10 → P b u → P (b+1) (decS shBlkC (semXIR I pigeonBlockBody u)) := by
    intro b u hb ⟨mu,zu,ju,fu,cu⟩
    obtain ⟨ht,hv,hs⟩ := input54 fu hTbV hV hS
    obtain ⟨mv,jv,fv,yes,no⟩ := attempt54 I u mu hb ju (by rw [zu]; exact hsz) ht hv hs hA hSn
    have zv := size_sem I pigeonBlockBody u
    generalize semXIR I pigeonBlockBody u = v at mv jv fv yes no zv ⊢
    refine ⟨inv_decS mv (by decide),(size_decS ..).trans (zv.trans zu),(rd_decS (by decide) _).trans jv,
      fun x hx h h1 h2 => (regDec54 _ (by decide) x hx).trans ((fv x hx h h1 h2).trans (fu x hx h h1 h2)),?_⟩
    rintro ⟨a,ha,wa⟩
    apply colsMove54 (N:=v.M) (fun x hx _ => regDec54 _ (by decide) x hx)
    by_cases w : win54 S V (cr54 S V b) (ci54 S V b)
    · obtain ⟨e1,e2⟩ := unique _ _ w
      rw [← e1,← e2]
      exact yes w
    · have ne : a ≠ b := fun e => w (e ▸ wa)
      exact colsMove54 (no w) (cu ⟨a,by omega,wa⟩)
  obtain ⟨mt,_,_,ft,ct⟩ := loopK_run (K:=10) I pigeonBlockBody P s1 m1 (by decide) (by decide) (by decide)
    r1shBlkN (by decide) h0 step
  exact ⟨(ct ex).1,(ct ex).2,mt,ho,hz,ft⟩


/- Stage 4. Each half reads one extension coordinate and adds two basis products. -/
private def psi54 (M : Mem) (ψ : ℕ → ℕ → BF64) :=
  ∀ a < 4, ∀ j < 2^25, rdK M (hPsi a + j) = ψ a j
private def goal54 (M : Mem) (g : ℕ → BF64) :=
  ∀ j < 2^25, rdK M (hG+j) = g j
private def mask54 (M : Mem) :=
  rd M shMask = toWord (2^32-1) ∧ rd M sh32 = toWord 32
private noncomputable def term54 (ψ : ℕ → ℕ → BF64) (V : ℕ → E2) (p a : ℕ) :=
  ψ a p * coordE2 (V p) a
private noncomputable def sum54 (ψ : ℕ → ℕ → BF64) (V : ℕ → E2) (p : ℕ) :=
  ∑ a ∈ Finset.range 4, term54 ψ V p a
private def matches54 (ψ : ℕ → ℕ → BF64) (V : ℕ → E2) (g : ℕ → BF64) (p : ℕ) :=
  sum54 ψ V p = g p
private noncomputable instance decMatches54 (ψ : ℕ → ℕ → BF64) (V : ℕ → E2) (g : ℕ → BF64) (p : ℕ) :
    Decidable (matches54 ψ V g p) := inferInstanceAs (Decidable (sum54 ψ V p = g p))

private theorem mul54 (I : Array Word) (s : St) (m : Inv s.M) {r : ℕ} (h : 9 ≤ r) :
    let t := semXIR I (mulK shT0 shT0 r) s
    Inv t.M ∧ rdK t.M shT0 = rdK s.M shT0 * rdK s.M r ∧
    ∀ x, 9 ≤ x → x ≠ shT0 → rd t.M x = rd s.M x := by
  refine ⟨inv_sem I (P:=mulK shT0 shT0 r) ?_ m,mulK_sem m (by decide) (by decide) (by decide) h,?_⟩
  · exact wf_mulK _ _ _ (by decide)
  · intro x hx hd
    rw [mulK,sem_blk]
    exact mulKC_frame _ _ _ (Or.inr hx) hd s.M

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
private theorem half54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {j p : ℕ} {V : ℕ → E2} {ψ : ℕ → ℕ → BF64}
    (hp : p < 2^25) (hj : j < 2) (hBlk : rd s0.M shBlk = toWord p) (hJ : rd s0.M shJ = toWord j)
    (hm : mask54 s0.M) (hv : vals54 s0.M V) (hψ : psi54 s0.M ψ) :
    let t := semXIR I scanHalfBody s0
    Inv t.M ∧ rd t.M shBlk = toWord p ∧ rd t.M shJ = toWord (j+1) ∧
    rdK t.M shAcc = rdK s0.M shAcc + term54 ψ V p (2*j) + term54 ψ V p (2*j+1) ∧
    mask54 t.M ∧ rd t.M shCnt = rd s0.M shCnt ∧ heap54 t.M s0.M := by
  dsimp only
  have splitP := splitBlk54 I [.op .add shT2 shJ shJ,.const shT0 (toWord hPsiStr),.op .mul shP shT2 shT0]
    [.const shT0 (toWord hPsi0),.op .add shP shP shT0,.op .add shP shP shBlk]
  simp only [List.cons_append,List.nil_append] at splitP
  rw [scanHalfBody,semXIR_seq,semXIR_seq,semXIR_seq]
  let b1 := XIR.blk [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] (by decide)
  have r1shP : rd (semXIR I b1 s0).M shP = toWord (XGB.bfD 0 6+2*p+j) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    simp only [XOp.eval,hBlk,hJ,toWord_add]; exact congrArg toWord (by omega)
  have fr1shMask : rd (semXIR I b1 s0).M shMask = rd s0.M shMask := rd_blk_of_not_dst I [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] s0 (by simp +decide)
  have fr1sh32 : rd (semXIR I b1 s0).M sh32 = rd s0.M sh32 := rd_blk_of_not_dst I [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] s0 (by simp +decide)
  have fr1shCnt : rd (semXIR I b1 s0).M shCnt = rd s0.M shCnt := rd_blk_of_not_dst I [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] s0 (by simp +decide)
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] s0 (by simp +decide)
  have fr1shJ : rd (semXIR I b1 s0).M shJ = rd s0.M shJ := rd_blk_of_not_dst I [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] s0 (by simp +decide)
  have fr1shAcc : rd (semXIR I b1 s0).M shAcc = rd s0.M shAcc := rd_blk_of_not_dst I [.op .add shP shBlk shBlk, .op .add shP shP shJ, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shP shP shT0] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shP fr1shMask fr1sh32 fr1shCnt fr1shBlk fr1shJ fr1shAcc ⊢
  obtain ⟨r2shT1,g2,m2⟩ := load_sem (d := shT1) (x := XGB.bfD 0 6+2*p+j) I s1 m1 (by decide) (by decide) (r1shP) (by change 10536091648+2*p+j < 2^64; omega)
  have z2 := size_sem I (.load shT1 shP) s1
  have f2 : ∀ x, regs ≤ x → rd (semXIR I (.load shT1 shP) s1).M x = rd s1.M x := fun _ hx => g2 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shT1 shP) s1 = s2 at r2shT1 g2 m2 z2 f2 ⊢
  have v2shT1 : rd s2.M shT1 = rd s0.M (XGB.bfD 0 6+2*p+j) := by
    have hx : regs ≤ XGB.bfD 0 6+2*p+j := by change 256 ≤ 10536091648+2*p+j; omega
    exact r2shT1 |>.trans (f1 (XGB.bfD 0 6+2*p+j) hx)
  obtain ⟨lo,hi,m3,_,_,g3⟩ := splitBF64IR_sem (dLo:=shV0) (dHi:=shV1) (src:=shT1) I s2 m2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ((g2 shMask (by decide)).trans ((fr1shMask).trans (hm.1))) ((g2 sh32 (by decide)).trans ((fr1sh32).trans (hm.2)))
  generalize semXIR I (splitBF64IR shV0 shV1 shT1) s2 = s3 at lo hi m3 g3 ⊢
  have f3 : heap54 s3.M s2.M := fun x hx => g3 _ (le_trans (by decide) hx)
    (ne_of_gt (lt_of_lt_of_le (by decide) hx)) (ne_of_gt (lt_of_lt_of_le (by decide) hx)) (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  have coords : rdK s3.M shV0 = coordE2 (V p) (2*j) ∧ rdK s3.M shV1 = coordE2 (V p) (2*j+1) := by
    rw [lo,hi,rdK_eq v2shT1,← hv p hp]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> exact ⟨rfl,rfl⟩
  rw [semXIR_seq,splitP,semXIR_seq,semXIR_seq]
  have w3shMask : rd s3.M shMask = toWord (2^32-1) := (g3 shMask (by decide) (by decide) (by decide) (by decide)).trans ((g2 shMask (by decide)).trans ((fr1shMask).trans (hm.1)))
  have w3sh32 : rd s3.M sh32 = toWord 32 := (g3 sh32 (by decide) (by decide) (by decide) (by decide)).trans ((g2 sh32 (by decide)).trans ((fr1sh32).trans (hm.2)))
  have w3shCnt : rd s3.M shCnt = rd s0.M shCnt := (g3 shCnt (by decide) (by decide) (by decide) (by decide)).trans ((g2 shCnt (by decide)).trans ((fr1shCnt).trans (rfl)))
  have w3shBlk : rd s3.M shBlk = toWord p := (g3 shBlk (by decide) (by decide) (by decide) (by decide)).trans ((g2 shBlk (by decide)).trans ((fr1shBlk).trans (hBlk)))
  have w3shJ : rd s3.M shJ = toWord j := (g3 shJ (by decide) (by decide) (by decide) (by decide)).trans ((g2 shJ (by decide)).trans ((fr1shJ).trans (hJ)))
  have w3shAcc : rd s3.M shAcc = rd s0.M shAcc := (g3 shAcc (by decide) (by decide) (by decide) (by decide)).trans ((g2 shAcc (by decide)).trans ((fr1shAcc).trans (rfl)))
  let b4 := XIR.blk [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0]
  obtain ⟨m4,z4,f4⟩ := block54 I s3 m3 [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] (by decide)
  have r4shP : rd (semXIR I b4 s3).M shP = toWord (2*j*hPsiStr) := by
    have hs := m3.1
    simp only [b4, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,XOp.eval,w3shJ,toWord_add,toWord_mul',two_mul]
  have fr4shMask : rd (semXIR I b4 s3).M shMask = rd s3.M shMask := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4sh32 : rd (semXIR I b4 s3).M sh32 = rd s3.M sh32 := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4shCnt : rd (semXIR I b4 s3).M shCnt = rd s3.M shCnt := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4shBlk : rd (semXIR I b4 s3).M shBlk = rd s3.M shBlk := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4shJ : rd (semXIR I b4 s3).M shJ = rd s3.M shJ := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4shAcc : rd (semXIR I b4 s3).M shAcc = rd s3.M shAcc := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4shV0 : rd (semXIR I b4 s3).M shV0 = rd s3.M shV0 := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  have fr4shV1 : rd (semXIR I b4 s3).M shV1 = rd s3.M shV1 := rd_blk_of_not_dst I [.op .add shT2 shJ shJ, .const shT0 (toWord hPsiStr), .op .mul shP shT2 shT0] s3 (by simp +decide)
  generalize semXIR I b4 s3 = s4 at m4 z4 f4 r4shP fr4shMask fr4sh32 fr4shCnt fr4shBlk fr4shJ fr4shAcc fr4shV0 fr4shV1 ⊢
  let b5 := XIR.blk [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk]
  obtain ⟨m5,z5,f5⟩ := block54 I s4 m4 [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] (by decide)
  have r5shP : rd (semXIR I b5 s4).M shP = toWord (hPsi (2*j)+p) := by
    have hs := m4.1
    simp only [b5, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,XOp.eval,r4shP,(fr4shBlk).trans (w3shBlk),toWord_add,toWord_add,Nat.add_comm (2*j*hPsiStr)]; rfl
  have fr5shMask : rd (semXIR I b5 s4).M shMask = rd s4.M shMask := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5sh32 : rd (semXIR I b5 s4).M sh32 = rd s4.M sh32 := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5shCnt : rd (semXIR I b5 s4).M shCnt = rd s4.M shCnt := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5shBlk : rd (semXIR I b5 s4).M shBlk = rd s4.M shBlk := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5shJ : rd (semXIR I b5 s4).M shJ = rd s4.M shJ := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5shAcc : rd (semXIR I b5 s4).M shAcc = rd s4.M shAcc := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5shV0 : rd (semXIR I b5 s4).M shV0 = rd s4.M shV0 := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  have fr5shV1 : rd (semXIR I b5 s4).M shV1 = rd s4.M shV1 := rd_blk_of_not_dst I [.const shT0 (toWord hPsi0), .op .add shP shP shT0, .op .add shP shP shBlk] s4 (by simp +decide)
  generalize semXIR I b5 s4 = s5 at m5 z5 f5 r5shP fr5shMask fr5sh32 fr5shCnt fr5shBlk fr5shJ fr5shAcc fr5shV0 fr5shV1 ⊢
  obtain ⟨r6shT0,g6,m6⟩ := load_sem (d := shT0) (x := hPsi (2*j)+p) I s5 m5 (by decide) (by decide) (r5shP) (by unfold hPsi hPsi0 hPsiStr; omega)
  have z6 := size_sem I (.load shT0 shP) s5
  have f6 : ∀ x, regs ≤ x → rd (semXIR I (.load shT0 shP) s5).M x = rd s5.M x := fun _ hx => g6 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shT0 shP) s5 = s6 at r6shT0 g6 m6 z6 f6 ⊢
  have v6shT0 : rd s6.M shT0 = rd s0.M (hPsi (2*j)+p) := by
    have hx : regs ≤ hPsi (2*j)+p := by unfold regs hPsi hPsi0; omega
    exact r6shT0 |>.trans (f5 (hPsi (2*j)+p) hx) |>.trans (f4 (hPsi (2*j)+p) hx) |>.trans (f3 (hPsi (2*j)+p) hx) |>.trans (f2 (hPsi (2*j)+p) hx) |>.trans (f1 (hPsi (2*j)+p) hx)
  obtain ⟨m7,pr7,g7⟩ := mul54 (r:=shV0) I s6 m6 (by decide)
  generalize semXIR I (mulK shT0 shT0 shV0) s6 = s7 at m7 pr7 g7 ⊢
  have f7 : heap54 s7.M s6.M := fun x hx => g7 _ (le_trans (by decide) hx) (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  have prod7 : rdK s7.M shT0 = term54 ψ V p (2*j) := by
    rw [pr7,rdK_eq v6shT0,hψ _ (by omega) p hp,(rdK_eq (g6 shV0 (by decide))).trans ((rdK_eq (fr5shV0)).trans ((rdK_eq (fr4shV0)).trans (coords.1)))]
    rfl
  rw [semXIR_seq,semXIR_seq,semXIR_seq,semXIR_seq]
  have w7shMask : rd s7.M shMask = toWord (2^32-1) := (g7 shMask (by decide) (by decide)).trans ((g6 shMask (by decide)).trans ((fr5shMask).trans ((fr4shMask).trans (w3shMask))))
  have w7sh32 : rd s7.M sh32 = toWord 32 := (g7 sh32 (by decide) (by decide)).trans ((g6 sh32 (by decide)).trans ((fr5sh32).trans ((fr4sh32).trans (w3sh32))))
  have w7shCnt : rd s7.M shCnt = rd s0.M shCnt := (g7 shCnt (by decide) (by decide)).trans ((g6 shCnt (by decide)).trans ((fr5shCnt).trans ((fr4shCnt).trans (w3shCnt))))
  have w7shBlk : rd s7.M shBlk = toWord p := (g7 shBlk (by decide) (by decide)).trans ((g6 shBlk (by decide)).trans ((fr5shBlk).trans ((fr4shBlk).trans (w3shBlk))))
  have w7shJ : rd s7.M shJ = toWord j := (g7 shJ (by decide) (by decide)).trans ((g6 shJ (by decide)).trans ((fr5shJ).trans ((fr4shJ).trans (w3shJ))))
  have w7shAcc : rd s7.M shAcc = rd s0.M shAcc := (g7 shAcc (by decide) (by decide)).trans ((g6 shAcc (by decide)).trans ((fr5shAcc).trans ((fr4shAcc).trans (w3shAcc))))
  let b8 := XIR.blk [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0]
  obtain ⟨m8,z8,f8⟩ := block54 I s7 m7 [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] (by decide)
  have r8shAcc : rd (semXIR I b8 s7).M shAcc = rd s7.M shAcc ^^^ rd s7.M shT0 := by
    have hs := m7.1
    simp only [b8, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rfl
  have r8shP : rd (semXIR I b8 s7).M shP = toWord (hPsi (2*j+1)+p) := by
    have hs := m7.1
    simp only [b8, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,(g7 shP (by decide) (by decide)).trans ((g6 shP (by decide)).trans (r5shP)),toWord_add]; unfold hPsi; exact congrArg toWord (by unfold hPsiStr; omega)
  have fr8shMask : rd (semXIR I b8 s7).M shMask = rd s7.M shMask := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] s7 (by simp +decide)
  have fr8sh32 : rd (semXIR I b8 s7).M sh32 = rd s7.M sh32 := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] s7 (by simp +decide)
  have fr8shCnt : rd (semXIR I b8 s7).M shCnt = rd s7.M shCnt := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] s7 (by simp +decide)
  have fr8shBlk : rd (semXIR I b8 s7).M shBlk = rd s7.M shBlk := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] s7 (by simp +decide)
  have fr8shJ : rd (semXIR I b8 s7).M shJ = rd s7.M shJ := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] s7 (by simp +decide)
  have fr8shV1 : rd (semXIR I b8 s7).M shV1 = rd s7.M shV1 := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0, .const shT0 (toWord hPsiStr), .op .add shP shP shT0] s7 (by simp +decide)
  generalize semXIR I b8 s7 = s8 at m8 z8 f8 r8shAcc r8shP fr8shMask fr8sh32 fr8shCnt fr8shBlk fr8shJ fr8shV1 ⊢
  have acc8 : rdK s8.M shAcc = rdK s0.M shAcc + term54 ψ V p (2*j) := by
    rw [rdK,r8shAcc,wK_xor]
    exact congrArg₂ (· + ·) (rdK_eq w7shAcc) prod7
  obtain ⟨r9shT0,g9,m9⟩ := load_sem (d := shT0) (x := hPsi (2*j+1)+p) I s8 m8 (by decide) (by decide) (r8shP) (by unfold hPsi hPsi0 hPsiStr; omega)
  have z9 := size_sem I (.load shT0 shP) s8
  have f9 : ∀ x, regs ≤ x → rd (semXIR I (.load shT0 shP) s8).M x = rd s8.M x := fun _ hx => g9 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shT0 shP) s8 = s9 at r9shT0 g9 m9 z9 f9 ⊢
  have v9shT0 : rd s9.M shT0 = rd s0.M (hPsi (2*j+1)+p) := by
    have hx : regs ≤ hPsi (2*j+1)+p := by unfold regs hPsi hPsi0; omega
    exact r9shT0 |>.trans (f8 (hPsi (2*j+1)+p) hx) |>.trans (f7 (hPsi (2*j+1)+p) hx) |>.trans (f6 (hPsi (2*j+1)+p) hx) |>.trans (f5 (hPsi (2*j+1)+p) hx) |>.trans (f4 (hPsi (2*j+1)+p) hx) |>.trans (f3 (hPsi (2*j+1)+p) hx) |>.trans (f2 (hPsi (2*j+1)+p) hx) |>.trans (f1 (hPsi (2*j+1)+p) hx)
  obtain ⟨m10,pr10,g10⟩ := mul54 (r:=shV1) I s9 m9 (by decide)
  generalize semXIR I (mulK shT0 shT0 shV1) s9 = s10 at m10 pr10 g10 ⊢
  have f10 : heap54 s10.M s9.M := fun x hx => g10 _ (le_trans (by decide) hx) (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  have prod10 : rdK s10.M shT0 = term54 ψ V p (2*j+1) := by
    rw [pr10,rdK_eq v9shT0,hψ _ (by omega) p hp,(rdK_eq (g9 shV1 (by decide))).trans ((rdK_eq (fr8shV1)).trans ((rdK_eq (g7 shV1 (by decide) (by decide))).trans ((rdK_eq (g6 shV1 (by decide))).trans ((rdK_eq (fr5shV1)).trans ((rdK_eq (fr4shV1)).trans (coords.2))))))]
    rfl
  let b11 := XIR.blk [.op .xor shAcc shAcc shT0]
  obtain ⟨m11,z11,f11⟩ := block54 I s10 m10 [.op .xor shAcc shAcc shT0] (by decide)
  have r11shAcc : rd (semXIR I b11 s10).M shAcc = rd s10.M shAcc ^^^ rd s10.M shT0 := by
    have hs := m10.1
    simp only [b11, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self]
    rfl
  have fr11shMask : rd (semXIR I b11 s10).M shMask = rd s10.M shMask := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0] s10 (by simp +decide)
  have fr11sh32 : rd (semXIR I b11 s10).M sh32 = rd s10.M sh32 := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0] s10 (by simp +decide)
  have fr11shCnt : rd (semXIR I b11 s10).M shCnt = rd s10.M shCnt := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0] s10 (by simp +decide)
  have fr11shBlk : rd (semXIR I b11 s10).M shBlk = rd s10.M shBlk := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0] s10 (by simp +decide)
  have fr11shJ : rd (semXIR I b11 s10).M shJ = rd s10.M shJ := rd_blk_of_not_dst I [.op .xor shAcc shAcc shT0] s10 (by simp +decide)
  generalize semXIR I b11 s10 = s11 at m11 z11 f11 r11shAcc fr11shMask fr11sh32 fr11shCnt fr11shBlk fr11shJ ⊢
  have acc11 : rdK s11.M shAcc = rdK s0.M shAcc + term54 ψ V p (2*j) + term54 ψ V p (2*j+1) := by
    rw [rdK,r11shAcc,wK_xor]
    exact congrArg₂ (· + ·) ((rdK_eq (g10 shAcc (by decide) (by decide))).trans ((rdK_eq (g9 shAcc (by decide))).trans (acc8))) prod10
  let b12 := XIR.blk [.op .add shJ shJ cOne]
  obtain ⟨m12,z12,f12⟩ := block54 I s11 m11 [.op .add shJ shJ cOne] (by decide)
  have r12shJ : rd (semXIR I b12 s11).M shJ = toWord (j+1) := by
    have hs := m11.1
    simp only [b12, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self]
    rw [XOp.eval,(fr11shJ).trans ((g10 shJ (by decide) (by decide)).trans ((g9 shJ (by decide)).trans ((fr8shJ).trans (w7shJ)))),one54 m11,toWord_add]
  have fr12shMask : rd (semXIR I b12 s11).M shMask = rd s11.M shMask := rd_blk_of_not_dst I [.op .add shJ shJ cOne] s11 (by simp +decide)
  have fr12sh32 : rd (semXIR I b12 s11).M sh32 = rd s11.M sh32 := rd_blk_of_not_dst I [.op .add shJ shJ cOne] s11 (by simp +decide)
  have fr12shCnt : rd (semXIR I b12 s11).M shCnt = rd s11.M shCnt := rd_blk_of_not_dst I [.op .add shJ shJ cOne] s11 (by simp +decide)
  have fr12shBlk : rd (semXIR I b12 s11).M shBlk = rd s11.M shBlk := rd_blk_of_not_dst I [.op .add shJ shJ cOne] s11 (by simp +decide)
  have fr12shAcc : rd (semXIR I b12 s11).M shAcc = rd s11.M shAcc := rd_blk_of_not_dst I [.op .add shJ shJ cOne] s11 (by simp +decide)
  generalize semXIR I b12 s11 = s12 at m12 z12 f12 r12shJ fr12shMask fr12sh32 fr12shCnt fr12shBlk fr12shAcc ⊢
  exact ⟨m12,(fr12shBlk).trans ((fr11shBlk).trans ((g10 shBlk (by decide) (by decide)).trans ((g9 shBlk (by decide)).trans ((fr8shBlk).trans (w7shBlk))))),r12shJ,(rdK_eq fr12shAcc).trans acc11,
    ⟨(fr12shMask).trans ((fr11shMask).trans ((g10 shMask (by decide) (by decide)).trans ((g9 shMask (by decide)).trans ((fr8shMask).trans (w7shMask))))),(fr12sh32).trans ((fr11sh32).trans ((g10 sh32 (by decide) (by decide)).trans ((g9 sh32 (by decide)).trans ((fr8sh32).trans (w7sh32)))))⟩,(fr12shCnt).trans ((fr11shCnt).trans ((g10 shCnt (by decide) (by decide)).trans ((g9 shCnt (by decide)).trans ((fr8shCnt).trans (w7shCnt))))),fun x hx => (f12 x hx).trans ((f11 x hx).trans ((f10 x hx).trans ((f9 x hx).trans ((f8 x hx).trans ((f7 x hx).trans ((f6 x hx).trans ((f5 x hx).trans ((f4 x hx).trans ((f3 x hx).trans ((f2 x hx).trans (f1 x hx)))))))))))⟩


private theorem scanInput54 {M N : Mem} {V : ℕ → E2} {ψ : ℕ → ℕ → BF64}
    (f : ∀ x, regs ≤ x → x < hPass → rd M x = rd N x)
    (hv : vals54 N V) (hψ : psi54 N ψ) : vals54 M V ∧ psi54 M ψ := by
  constructor
  · intro p hp
    refine Eq.trans ?_ (hv p hp)
    unfold rdE2
    rw [rdK_eq (f (XGB.bfD 0 6 + 2*p) (by change 256 ≤ 10536091648+2*p; omega)
      (by change 10536091648+2*p < 14140000000; omega)),
      rdK_eq (f (XGB.bfD 0 6 + 2*p+1) (by change 256 ≤ 10536091648+2*p+1; omega)
      (by change 10536091648+2*p+1 < 14140000000; omega))]
  · intro a ha p hp
    exact (rdK_eq (f _ (by unfold regs hPsi hPsi0; omega) (by unfold hPsi hPsi0 hPsiStr hPass; omega))).trans (hψ a ha p hp)

private theorem score54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {p : ℕ} {V : ℕ → E2} {ψ : ℕ → ℕ → BF64}
    (hp : p < 2^25) (hBlk : rd s0.M shBlk = toWord p)
    (hm : mask54 s0.M) (hv : vals54 s0.M V) (hψ : psi54 s0.M ψ) :
    let t := semXIR I (.loopK shC1 shN1 2 scanHalfBody)
      (semXIR I (.blk [.const shAcc 0,.const shJ 0,.const shN1 2]) s0)
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shBlk = toWord p ∧
    rdK t.M shAcc = sum54 ψ V p ∧ mask54 t.M ∧ rd t.M shCnt = rd s0.M shCnt ∧ heap54 t.M s0.M := by
  dsimp only
  let b1 := XIR.blk [.const shAcc 0, .const shJ 0, .const shN1 2]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shAcc 0, .const shJ 0, .const shN1 2] (by decide)
  have r1shAcc : rd (semXIR I b1 s0).M shAcc = 0 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1shJ : rd (semXIR I b1 s0).M shJ = 0 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1shN1 : rd (semXIR I b1 s0).M shN1 = 2 := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self]
  have fr1shMask : rd (semXIR I b1 s0).M shMask = rd s0.M shMask := rd_blk_of_not_dst I [.const shAcc 0, .const shJ 0, .const shN1 2] s0 (by simp +decide)
  have fr1sh32 : rd (semXIR I b1 s0).M sh32 = rd s0.M sh32 := rd_blk_of_not_dst I [.const shAcc 0, .const shJ 0, .const shN1 2] s0 (by simp +decide)
  have fr1shCnt : rd (semXIR I b1 s0).M shCnt = rd s0.M shCnt := rd_blk_of_not_dst I [.const shAcc 0, .const shJ 0, .const shN1 2] s0 (by simp +decide)
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shAcc 0, .const shJ 0, .const shN1 2] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shAcc r1shJ r1shN1 fr1shMask fr1sh32 fr1shCnt fr1shBlk ⊢
  let P := fun (j : ℕ) (t : St) => Inv t.M ∧ rd t.M shBlk = toWord p ∧ rd t.M shJ = toWord j ∧
    rdK t.M shAcc = ∑ a ∈ Finset.range (2*j), term54 ψ V p a ∧ mask54 t.M ∧
    rd t.M shCnt = rd s0.M shCnt ∧ heap54 t.M s0.M
  have init : P 0 ⟨entryK shC1 shN1 2 s1.M,s1.o⟩ := by
    refine ⟨inv_entryK m1 (by decide),(entryK_frame _ (by decide) (by decide)).trans (fr1shBlk.trans hBlk),
      (entryK_frame _ (by decide) (by decide)).trans r1shJ,?_,
      ⟨(entryK_frame _ (by decide) (by decide)).trans (fr1shMask.trans hm.1),
       (entryK_frame _ (by decide) (by decide)).trans (fr1sh32.trans hm.2)⟩,
      (entryK_frame _ (by decide) (by decide)).trans fr1shCnt,fun x hx => (regEntry54 _ (by decide) x hx).trans (f1 x hx)⟩
    simp only [rdK,entryK_frame _ (by decide : shC1 ≠ shAcc) (by decide),r1shAcc,Nat.mul_zero,Finset.range_zero,Finset.sum_empty]
    rfl
  have step : ∀ j t, j < 2 → P j t → P (j+1) (decS shC1 (semXIR I scanHalfBody t)) := by
    intro j t hj ⟨mt,bt,jt,at',mt',ct,ft⟩
    obtain ⟨vt,pt⟩ := scanInput54 (M:=t.M) (fun x hx _ => ft x hx) hv hψ
    obtain ⟨mu,bu,ju,au,mu',cu,fu⟩ := half54 I t mt hp hj bt jt mt' vt pt
    generalize semXIR I scanHalfBody t = u at mu bu ju au mu' cu fu ⊢
    refine ⟨inv_decS mu (by decide),(rd_decS (by decide) _).trans bu,(rd_decS (by decide) _).trans ju,?_,
      ⟨(rd_decS (by decide) _).trans mu'.1,(rd_decS (by decide) _).trans mu'.2⟩,
      (rd_decS (by decide) _).trans (cu.trans ct),fun x hx => (regDec54 _ (by decide) x hx).trans ((fu x hx).trans (ft x hx))⟩
    rw [rdK_eq (rd_decS (by decide : shC1 ≠ shAcc) _),au,at',Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  obtain ⟨mt,bt,_,at',ft⟩ := loopK_run (K:=2) I scanHalfBody P s1 m1 (by decide) (by decide) (by decide)
    r1shN1 (by decide) init step
  exact ⟨mt,(size_sem ..).trans z1,bt,at',ft⟩


private theorem test54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {p k : ℕ}
    {V : ℕ → E2} {ψ : ℕ → ℕ → BF64} {g : ℕ → BF64} (hp : p < 2^25)
    (hb : rd s0.M shBlk = toWord p) (hk : rd s0.M shCnt = toWord k)
    (hm : mask54 s0.M) (ha : rdK s0.M shAcc = sum54 ψ V p) (hg : goal54 s0.M g) :
    let t := semXIR I (.blk [.op .xor shT0 shAcc shT0]) (semXIR I (.load shT0 shP)
      (semXIR I (.blk [.const shP (toWord hG),.op .add shP shP shBlk]) s0))
    Inv t.M ∧ t.M.size = s0.M.size ∧ rd t.M shBlk = toWord p ∧ rd t.M shCnt = toWord k ∧
    mask54 t.M ∧ heap54 t.M s0.M ∧ (rd t.M shT0 = 0 ↔ matches54 ψ V g p) := by
  dsimp only
  let b1 := XIR.blk [.const shP (toWord hG), .op .add shP shP shBlk]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shP (toWord hG), .op .add shP shP shBlk] (by decide)
  have r1shP : rd (semXIR I b1 s0).M shP = toWord (hG+p) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,hb,toWord_add]
  have fr1shMask : rd (semXIR I b1 s0).M shMask = rd s0.M shMask := rd_blk_of_not_dst I [.const shP (toWord hG), .op .add shP shP shBlk] s0 (by simp +decide)
  have fr1sh32 : rd (semXIR I b1 s0).M sh32 = rd s0.M sh32 := rd_blk_of_not_dst I [.const shP (toWord hG), .op .add shP shP shBlk] s0 (by simp +decide)
  have fr1shCnt : rd (semXIR I b1 s0).M shCnt = rd s0.M shCnt := rd_blk_of_not_dst I [.const shP (toWord hG), .op .add shP shP shBlk] s0 (by simp +decide)
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shP (toWord hG), .op .add shP shP shBlk] s0 (by simp +decide)
  have fr1shAcc : rd (semXIR I b1 s0).M shAcc = rd s0.M shAcc := rd_blk_of_not_dst I [.const shP (toWord hG), .op .add shP shP shBlk] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shP fr1shMask fr1sh32 fr1shCnt fr1shBlk fr1shAcc ⊢
  obtain ⟨r2shT0,g2,m2⟩ := load_sem (d := shT0) (x := hG+p) I s1 m1 (by decide) (by decide) (r1shP) (by unfold hG; omega)
  have z2 := size_sem I (.load shT0 shP) s1
  have f2 : ∀ x, regs ≤ x → rd (semXIR I (.load shT0 shP) s1).M x = rd s1.M x := fun _ hx => g2 _ (ne_of_gt (lt_of_lt_of_le (by decide) hx))
  generalize semXIR I (.load shT0 shP) s1 = s2 at r2shT0 g2 m2 z2 f2 ⊢
  have v2shT0 : rd s2.M shT0 = rd s0.M (hG+p) := by
    have hx : regs ≤ hG+p := by unfold regs hG; omega
    exact r2shT0 |>.trans (f1 (hG+p) hx)
  let b3 := XIR.blk [.op .xor shT0 shAcc shT0]
  obtain ⟨m3,z3,f3⟩ := block54 I s2 m2 [.op .xor shT0 shAcc shT0] (by decide)
  have r3shT0 : rd (semXIR I b3 s2).M shT0 = rd s0.M shAcc ^^^ rd s0.M (hG+p) := by
    have hs := m2.1
    simp only [b3, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self]
    rw [eval_xor,g2 _ (by decide),fr1shAcc,v2shT0]
  have fr3shMask : rd (semXIR I b3 s2).M shMask = rd s2.M shMask := rd_blk_of_not_dst I [.op .xor shT0 shAcc shT0] s2 (by simp +decide)
  have fr3sh32 : rd (semXIR I b3 s2).M sh32 = rd s2.M sh32 := rd_blk_of_not_dst I [.op .xor shT0 shAcc shT0] s2 (by simp +decide)
  have fr3shCnt : rd (semXIR I b3 s2).M shCnt = rd s2.M shCnt := rd_blk_of_not_dst I [.op .xor shT0 shAcc shT0] s2 (by simp +decide)
  have fr3shBlk : rd (semXIR I b3 s2).M shBlk = rd s2.M shBlk := rd_blk_of_not_dst I [.op .xor shT0 shAcc shT0] s2 (by simp +decide)
  generalize semXIR I b3 s2 = s3 at m3 z3 f3 r3shT0 fr3shMask fr3sh32 fr3shCnt fr3shBlk ⊢
  refine ⟨m3,z3.trans (z2.trans (z1)),(fr3shBlk).trans ((g2 shBlk (by decide)).trans ((fr1shBlk).trans (hb))),(fr3shCnt).trans ((g2 shCnt (by decide)).trans ((fr1shCnt).trans (hk))),
    ⟨(fr3shMask).trans ((g2 shMask (by decide)).trans ((fr1shMask).trans (hm.1))),(fr3sh32).trans ((g2 sh32 (by decide)).trans ((fr1sh32).trans (hm.2)))⟩,fun x hx => (f3 x hx).trans ((f2 x hx).trans (f1 x hx)),?_⟩
  rw [r3shT0,eq54]
  change rdK s0.M shAcc = rdK s0.M (hG+p) ↔ _
  rw [ha,hg p hp]
  rfl


private def append54 (M N : Mem) (p k : ℕ) :=
  rd M shCnt = toWord (k+1) ∧ rd M (hPass+k) = toWord p ∧
    ∀ x, regs ≤ x → x ≠ hPass+k → rd M x = rd N x

private theorem store54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {p k : ℕ}
    (hz : hPass + 1563868 ≤ s0.M.size) (h : k < 1563868)
    (hb : rd s0.M shBlk = toWord p) (hk : rd s0.M shCnt = toWord k) (hm : mask54 s0.M) :
    let t := semXIR I (.blk [.op .add shCnt shCnt cOne]) (semXIR I (.store shQ shBlk)
      (semXIR I (.blk [.const shQ (toWord hPass),.op .add shQ shQ shCnt]) s0))
    Inv t.M ∧ rd t.M shBlk = toWord p ∧ mask54 t.M ∧ append54 t.M s0.M p k := by
  dsimp only
  let b1 := XIR.blk [.const shQ (toWord hPass), .op .add shQ shQ shCnt]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shQ (toWord hPass), .op .add shQ shQ shCnt] (by decide)
  have r1shQ : rd (semXIR I b1 s0).M shQ = toWord (hPass+k) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [XOp.eval,hk,toWord_add]
  have fr1shMask : rd (semXIR I b1 s0).M shMask = rd s0.M shMask := rd_blk_of_not_dst I [.const shQ (toWord hPass), .op .add shQ shQ shCnt] s0 (by simp +decide)
  have fr1sh32 : rd (semXIR I b1 s0).M sh32 = rd s0.M sh32 := rd_blk_of_not_dst I [.const shQ (toWord hPass), .op .add shQ shQ shCnt] s0 (by simp +decide)
  have fr1shCnt : rd (semXIR I b1 s0).M shCnt = rd s0.M shCnt := rd_blk_of_not_dst I [.const shQ (toWord hPass), .op .add shQ shQ shCnt] s0 (by simp +decide)
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shQ (toWord hPass), .op .add shQ shQ shCnt] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shQ fr1shMask fr1sh32 fr1shCnt fr1shBlk ⊢
  have hx : regs ≤ hPass+k := by unfold regs hPass; omega
  obtain ⟨w,f2,m2⟩ := store_sem (v:=shBlk) I s1 m1 (by decide) (by decide) r1shQ hx
    (by unfold hPass; omega) (by omega)
  generalize semXIR I (.store shQ shBlk) s1 = s2 at w f2 m2 ⊢
  have g2 : ∀ r, 4 < r → r < regs → rd s2.M r = rd s1.M r :=
    fun r hr hr' => f2 _ (ne_of_lt (lt_of_lt_of_le hr' hx)) (ne_of_gt hr)
  obtain ⟨m3,_,f3⟩ := block54 I s2 m2 [.op .add shCnt shCnt cOne] (by decide)
  refine ⟨m3,?_,⟨?_,?_⟩,?_,(f3 _ hx).trans (w.trans (fr1shBlk.trans hb)),
    fun x hxr hn => (f3 _ hxr).trans ((f2 _ hn (ne_of_gt (lt_of_lt_of_le (by decide) hxr))).trans (f1 x hxr))⟩
  all_goals simp only [sem_blk,runPrims,List.foldl,Prim.run]
  · rw [rd_set_ne (by decide),g2 _ (by decide) (by decide),fr1shBlk,hb]
  · rw [rd_set_ne (by decide),g2 _ (by decide) (by decide),fr1shMask,hm.1]
  · rw [rd_set_ne (by decide),g2 _ (by decide) (by decide),fr1sh32,hm.2]
  · rw [rd_set_self (reg54 m2 (by decide)),XOp.eval,g2 shCnt (by decide) (by decide),fr1shCnt,hk,one54 m2,toWord_add]


private theorem gate54 (I : Array Word) (s0 : St) (m0 : Inv s0.M) {p k : ℕ} {ok : Prop}
    (hz : hPass + 1563868 ≤ s0.M.size) (h : k ≤ 1563868)
    (hb : rd s0.M shBlk = toWord p) (hk : rd s0.M shCnt = toWord k) (hm : mask54 s0.M)
    (ho : rd s0.M shT0 = 0 ↔ ok) :
    let t := semXIR I (.ite shT0 (.blk [])
      (.seq (.blk [.const shT1 1563868,.op .ltu shT2 shCnt shT1])
        (.ite shT2 (.seq (.blk [.const shQ (toWord hPass),.op .add shQ shQ shCnt])
          (.seq (.store shQ shBlk) (.blk [.op .add shCnt shCnt cOne]))) (.blk [])))) s0
    Inv t.M ∧ rd t.M shBlk = toWord p ∧ mask54 t.M ∧
    ((ok ∧ k < 1563868) → append54 t.M s0.M p k) ∧
    (¬(ok ∧ k < 1563868) → rd t.M shCnt = toWord k ∧ heap54 t.M s0.M) := by
  dsimp only
  rw [semXIR_ite]
  split
  case isFalse hn => exact ⟨m0,hb,hm,fun w => False.elim (hn (ho.mpr w.1)),fun _ => ⟨hk,fun _ _ => rfl⟩⟩
  rename_i hy
  rw [semXIR_seq]
  let b1 := XIR.blk [.const shT1 1563868, .op .ltu shT2 shCnt shT1]
  obtain ⟨m1,z1,f1⟩ := block54 I s0 m0 [.const shT1 1563868, .op .ltu shT2 shCnt shT1] (by decide)
  have r1shT2 : rd (semXIR I b1 s0).M shT2 = XOp.ltu.eval (toWord k) (toWord 1563868) := by
    have hs := m0.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
    rw [hk]; rfl
  have fr1shMask : rd (semXIR I b1 s0).M shMask = rd s0.M shMask := rd_blk_of_not_dst I [.const shT1 1563868, .op .ltu shT2 shCnt shT1] s0 (by simp +decide)
  have fr1sh32 : rd (semXIR I b1 s0).M sh32 = rd s0.M sh32 := rd_blk_of_not_dst I [.const shT1 1563868, .op .ltu shT2 shCnt shT1] s0 (by simp +decide)
  have fr1shCnt : rd (semXIR I b1 s0).M shCnt = rd s0.M shCnt := rd_blk_of_not_dst I [.const shT1 1563868, .op .ltu shT2 shCnt shT1] s0 (by simp +decide)
  have fr1shBlk : rd (semXIR I b1 s0).M shBlk = rd s0.M shBlk := rd_blk_of_not_dst I [.const shT1 1563868, .op .ltu shT2 shCnt shT1] s0 (by simp +decide)
  generalize semXIR I b1 s0 = s1 at m1 z1 f1 r1shT2 fr1shMask fr1sh32 fr1shCnt fr1shBlk ⊢
  have hlt : rd s1.M shT2 = 0 ↔ 1563868 ≤ k := by
    rw [r1shT2]
    exact ltu54 (by omega) (by decide)
  have b1' := fr1shBlk.trans hb
  have k1 := fr1shCnt.trans hk
  have mask1 : mask54 s1.M := ⟨fr1shMask.trans hm.1,fr1sh32.trans hm.2⟩
  rw [semXIR_ite]
  split
  · next hn => exact ⟨m1,b1',mask1,fun w => False.elim (Nat.not_lt_of_ge (hlt.mp hn) w.2),fun _ => ⟨k1,f1⟩⟩
  · next hn =>
    have h' := Nat.lt_of_not_ge (mt hlt.mpr hn)
    rw [semXIR_seq,semXIR_seq]
    obtain ⟨m2,b2,ms2,c2,w2,f2⟩ := store54 I s1 m1 (by omega) h' b1' k1 mask1
    exact ⟨m2,b2,ms2,fun _ => ⟨c2,w2,fun x hx ne => (f2 x hx ne).trans (f1 x hx)⟩,
      fun w => False.elim (w ⟨ho.mp hy,h'⟩)⟩


private def prefix54 (ok : ℕ → Prop) [DecidablePred ok] (p : ℕ) :=
  ((List.range p).filter fun j => decide (ok j)).take 1563868
private theorem prefBound54 (ok : ℕ → Prop) [DecidablePred ok] (p : ℕ) :
    (prefix54 ok p).length ≤ 1563868 := by
  rw [prefix54,List.length_take]
  exact min_le_left ..

private theorem prefStep54 (ok : ℕ → Prop) [DecidablePred ok] (p : ℕ) :
    prefix54 ok (p+1) = if ok p ∧ (prefix54 ok p).length < 1563868 then
      prefix54 ok p ++ [p] else prefix54 ok p := by
  unfold prefix54
  rw [List.range_succ,List.filter_append,List.length_take]
  let L := (List.range p).filter fun j => decide (ok j)
  by_cases hp : ok p
  · simp only [List.filter_cons,decide_eq_true_eq,hp,ite_true,List.filter_nil,true_and]
    change (L ++ [p]).take 1563868 = if min 1563868 L.length < 1563868 then L.take 1563868 ++ [p] else L.take 1563868
    split
    · rw [List.take_of_length_le (by rw [List.length_append,List.length_singleton]; omega),List.take_of_length_le (by omega)]
    · exact List.take_append_of_le_length (by omega)
  · simp [hp]

private def records54 (M : Mem) (L : List ℕ) :=
  rd M shCnt = toWord L.length ∧ ∀ i < L.length, rd M (hPass+i) = toWord (L.getD i 0)
private def scanFrame54 (M N : Mem) :=
  ∀ x, regs ≤ x → (x < hPass ∨ hPass+1563868 ≤ x) → rd M x = rd N x

private theorem recMove54 {M N : Mem} {L : List ℕ} (f : heap54 M N)
    (hc : rd M shCnt = rd N shCnt) (h : records54 N L) : records54 M L :=
  ⟨hc.trans h.1,fun i hi => (f _ (le_trans (by decide : regs ≤ hPass) (Nat.le_add_right ..))).trans (h.2 i hi)⟩

private theorem recStep54 {M N : Mem} {p : ℕ} {ok : ℕ → Prop} [DecidablePred ok]
    (h : records54 N (prefix54 ok p))
    (yes : (ok p ∧ (prefix54 ok p).length < 1563868) → append54 M N p (prefix54 ok p).length)
    (no : ¬(ok p ∧ (prefix54 ok p).length < 1563868) →
      rd M shCnt = toWord (prefix54 ok p).length ∧ heap54 M N) :
    records54 M (prefix54 ok (p+1)) ∧ scanFrame54 M N := by
  rw [prefStep54]
  split
  · next hh =>
    obtain ⟨cnt,w,f⟩ := yes hh
    refine ⟨⟨?_,?_⟩,fun x hx he => f x hx (by omega)⟩
    · simpa only [List.length_append,List.length_singleton] using cnt
    · intro i hi
      rw [List.length_append,List.length_singleton] at hi
      by_cases hl : i < (prefix54 ok p).length
      · rw [f _ (le_trans (by decide : regs ≤ hPass) (Nat.le_add_right ..)) (by omega),h.2 i hl,List.getD_append _ _ _ _ hl]
      · have eq : i = (prefix54 ok p).length := by omega
        rw [eq,w,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
        rfl
  · next hh =>
    obtain ⟨cnt,f⟩ := no hh
    exact ⟨recMove54 f (cnt.trans h.1.symm) h,fun x hx _ => f x hx⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 600000 in
private theorem scanStep54 (I : Array Word) (s : St) (m : Inv s.M)
    {p : ℕ} {V : ℕ → E2} {ψ : ℕ → ℕ → BF64} {g : ℕ → BF64}
    (hp : p < 2^25) (hz : hPass+1563868 ≤ s.M.size) (hb : rd s.M shBlk = toWord p)
    (hm : mask54 s.M) (hv : vals54 s.M V) (hψ : psi54 s.M ψ) (hg : goal54 s.M g)
    (hr : records54 s.M (prefix54 (matches54 ψ V g) p)) :
    let t := semXIR I scanPassBody s
    Inv t.M ∧ rd t.M shBlk = toWord (p+1) ∧ mask54 t.M ∧
    records54 t.M (prefix54 (matches54 ψ V g) (p+1)) ∧ scanFrame54 t.M s.M := by
  dsimp only
  rw [scanPassBody,semXIR_seq,semXIR_seq]
  obtain ⟨ma,za,ba,aa,msa,ca,fa⟩ := score54 I s m hp hb hm hv hψ
  generalize semXIR I (.loopK shC1 shN1 2 scanHalfBody) _ = a at ma za ba aa msa ca fa ⊢
  have ga : goal54 a.M g := fun j hj =>
    (rdK_eq (fa _ (le_trans (by decide : regs ≤ hG) (Nat.le_add_right ..)))).trans (hg j hj)
  rw [semXIR_seq,semXIR_seq,semXIR_seq]
  obtain ⟨mb,zb,bb,cb,msb,fb,ob⟩ := test54 I a ma hp ba (ca.trans hr.1) msa aa ga
  generalize semXIR I (.blk [.op .xor shT0 shAcc shT0]) _ = b at mb zb bb cb msb fb ob ⊢
  have rb := recMove54 (M:=b.M) (fun x hx => (fb x hx).trans (fa x hx)) (cb.trans hr.1.symm) hr
  rw [semXIR_seq]
  obtain ⟨mc,bc,msc,yes,no⟩ := gate54 I b mb (by rw [zb,za]; exact hz) (prefBound54 _ _) bb cb msb ob
  generalize semXIR I (.ite shT0 (.blk []) _) b = c at mc bc msc yes no ⊢
  obtain ⟨rc,fc⟩ := recStep54 rb yes no
  obtain ⟨md,_,fd⟩ := block54 I c mc [.op .add shBlk shBlk cOne] (by decide)
  refine ⟨md,?_,⟨?_,?_⟩,recMove54 fd ?_ rc,fun x hx h =>
    (fd x hx).trans ((fc x hx h).trans ((fb x hx).trans (fa x hx)))⟩
  all_goals simp only [sem_blk,runPrims,List.foldl,Prim.run]
  · rw [rd_set_self (reg54 mc (by decide)),XOp.eval,bc,one54 mc,toWord_add]
  · rw [rd_set_ne (by decide),msc.1]
  · rw [rd_set_ne (by decide),msc.2]
  · rw [rd_set_ne (by decide)]


private theorem scanPure54 (ok : ℕ → Prop) [DecidablePred ok] (n : ℕ) :
    (prefix54 ok n).Nodup ∧ (∀ j ∈ prefix54 ok n, j < n ∧ ok j) ∧
      (1563868 ≤ ((Finset.range n).filter ok).card → (prefix54 ok n).length = 1563868) := by
  unfold prefix54
  have nd := (List.nodup_range (n:=n)).filter (fun j => decide (ok j))
  refine ⟨nd.take,?_,?_⟩
  · intro j hj
    simpa using List.mem_of_mem_take hj
  · intro h
    have e : ((List.range n).filter fun j => decide (ok j)).length = ((Finset.range n).filter ok).card := by
      rw [← List.toFinset_card_of_nodup nd]
      congr 1
      ext j
      simp
    rw [List.length_take,e,min_eq_left h]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem scanPassIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {V : ℕ → E2} {psiVal : ℕ → ℕ → BF64} {gVal : ℕ → BF64}
    (hsz : hPass + 1563868 ≤ s.M.size)
    (hV : ∀ j < 2^25, rdE2 s.M (XGB.bfD 0 6 + 2*j) = V j)
    (hΨ : ∀ a < 4, ∀ j < 2^25, rdK s.M (hPsi a + j) = psiVal a j)
    (hGv : ∀ j < 2^25, rdK s.M (hG + j) = gVal j) :
    let passAt := fun p => (∑ a ∈ Finset.range 4, psiVal a p * coordE2 (V p) a) = gVal p
    let S := ((List.range (2^25)).filter fun p => decide (passAt p)).take 1563868
    let t := semXIR I scanPassIR s
    S.Nodup ∧ (∀ j ∈ S, j < 2^25 ∧ passAt j) ∧
    (1563868 ≤ ((Finset.range (2^25)).filter passAt).card →
      S.length = 1563868 ∧ ∀ i < 1563868, rd t.M (hPass + i) = toWord (S.getD i 0)) ∧
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hPass ∨ hPass + 1563868 ≤ x) → rd t.M x = rd s.M x := by
  dsimp only
  let ok := matches54 psiVal V gVal
  obtain ⟨nd,mem,len⟩ := scanPure54 ok (2^25)
  have ho := Lvm6.FD.sem_oF I scanPassIR s (by
    have h0 := stepHGlueIR_wf_fixed_out.2.2.2.2.2.2
    simp only [stepHGlueIR, hasOutF, Bool.or_eq_false_iff] at h0
    exact h0.2.2.2.1)
  have hz := size_sem I scanPassIR s
  have sp := splitBlk54 I [.const shMask (toWord (2 ^ 32 - 1)),.const sh32 32]
    [.const shCnt 0,.const shBlk 0,.const shBlkN (toWord (2 ^ 25))]
  simp only [List.cons_append,List.nil_append] at sp
  rw [scanPassIR,semXIR_seq,sp] at ho hz ⊢
  let b1 := XIR.blk [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32]
  obtain ⟨m1,z1,f1⟩ := block54 I s hM [.const shMask (toWord (2 ^ 32 - 1)), .const sh32 32] (by decide)
  have r1shMask : rd (semXIR I b1 s).M shMask = toWord (2^32-1) := by
    have hs := hM.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r1sh32 : rd (semXIR I b1 s).M sh32 = 32 := by
    have hs := hM.1
    simp only [b1, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self]
  generalize semXIR I b1 s = s1 at m1 z1 f1 r1shMask r1sh32  ho hz ⊢
  let b2 := XIR.blk [.const shCnt 0, .const shBlk 0, .const shBlkN (toWord (2 ^ 25))]
  obtain ⟨m2,z2,f2⟩ := block54 I s1 m1 [.const shCnt 0, .const shBlk 0, .const shBlkN (toWord (2 ^ 25))] (by decide)
  have r2shCnt : rd (semXIR I b2 s1).M shCnt = 0 := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r2shBlk : rd (semXIR I b2 s1).M shBlk = 0 := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self, rd_set_ne]
  have r2shBlkN : rd (semXIR I b2 s1).M shBlkN = toWord (2^25) := by
    have hs := m1.1
    simp only [b2, sem_blk, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs)) only [rd_set_self]
  have fr2shMask : rd (semXIR I b2 s1).M shMask = rd s1.M shMask := rd_blk_of_not_dst I [.const shCnt 0, .const shBlk 0, .const shBlkN (toWord (2 ^ 25))] s1 (by simp +decide)
  have fr2sh32 : rd (semXIR I b2 s1).M sh32 = rd s1.M sh32 := rd_blk_of_not_dst I [.const shCnt 0, .const shBlk 0, .const shBlkN (toWord (2 ^ 25))] s1 (by simp +decide)
  generalize semXIR I b2 s1 = s2 at m2 z2 f2 r2shCnt r2shBlk r2shBlkN fr2shMask fr2sh32 ho hz ⊢
  let P := fun (p : ℕ) (u : St) => Inv u.M ∧ u.M.size = s.M.size ∧ rd u.M shBlk = toWord p ∧
    mask54 u.M ∧ records54 u.M (prefix54 ok p) ∧ scanFrame54 u.M s.M
  have init : P 0 ⟨entryK shBlkC shBlkN (toWord (2^25)) s2.M,s2.o⟩ := by
    refine ⟨inv_entryK m2 (by decide),(size_entryK ..).trans (z2.trans z1),
      (entryK_frame _ (by decide) (by decide)).trans r2shBlk,
      ⟨(entryK_frame _ (by decide) (by decide)).trans (fr2shMask.trans r1shMask),
       (entryK_frame _ (by decide) (by decide)).trans (fr2sh32.trans r1sh32)⟩,
      ⟨(entryK_frame _ (by decide) (by decide)).trans r2shCnt,?_⟩,
      fun x hx _ => (regEntry54 _ (by decide) x hx).trans ((f2 x hx).trans (f1 x hx))⟩
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  have step : ∀ p u, p < 2^25 → P p u → P (p+1) (decS shBlkC (semXIR I scanPassBody u)) := by
    intro p u hp ⟨mu,zu,bu,msu,ru,fu⟩
    obtain ⟨vu,pu⟩ := scanInput54 (M:=u.M) (fun x hx h => fu x hx (Or.inl h)) hV hΨ
    have gu : goal54 u.M gVal := fun j hj =>
      (rdK_eq (fu _ (le_trans (by decide : regs ≤ hG) (Nat.le_add_right ..))
        (Or.inl (by unfold hG hPass; omega)))).trans (hGv j hj)
    obtain ⟨mv,bv,msv,rv,fv⟩ := scanStep54 I u mu hp (by rw [zu]; exact hsz) bu msu vu pu gu ru
    have zv := size_sem I scanPassBody u
    generalize semXIR I scanPassBody u = v at mv bv msv rv fv zv ⊢
    refine ⟨inv_decS mv (by decide),(size_decS ..).trans (zv.trans zu),(rd_decS (by decide) _).trans bv,
      ⟨(rd_decS (by decide) _).trans msv.1,(rd_decS (by decide) _).trans msv.2⟩,
      recMove54 (regDec54 _ (by decide)) (rd_decS (by decide) _) rv,
      fun x hx h => (regDec54 _ (by decide) x hx).trans ((fv x hx h).trans (fu x hx h))⟩
  obtain ⟨mt,_,_,_,rt,ft⟩ := loopK_run (K:=2^25) I scanPassBody P s2 m2 (by decide) (by decide)
    (by decide) r2shBlkN (by decide) init step
  refine ⟨nd,mem,?_,mt,ho,hz,ft⟩
  intro h
  have hl := len h
  exact ⟨hl,fun i hi => rt.2 i (by rw [hl]; exact hi)⟩


/-! ### Stage 6: `hi` subtraction / restoration (`xorHighIR`, `copyHiIR`) and complete `stepHFullGlueIR` -/

def hiReVec (hi : List E2) : Fin (2 ^ 25) → BF64 := fun x =>
  if 65536 ≤ x.val ∧ x.val < 65542 then (hi.getD (x.val - 65536) 0).re else 0

def hiImVec (hi : List E2) : Fin (2 ^ 25) → BF64 := fun x =>
  if 65536 ≤ x.val ∧ x.val < 65542 then (hi.getD (x.val - 65536) 0).im else 0

noncomputable def hiEval (hi : List E2) (p : ℕ) : E2 :=
  ⟨encN point (hiReVec hi) p, encN point (hiImVec hi) p⟩

def evalHighCoordIR (src dst : ℕ) : XIR :=
  .seq (zeroIR (2 ^ 25) dst)
  (.seq (mcpIR 6 src 2 (dst + 65536))
  (.seq (.blk [.const rA0 (toWord dst)])
        (fwd2NIR 26 25 hTb)))

def xorHighBody : XIR :=
  .seq (.blk [.const shP (toWord hERe), .op .add shP shP shBlk])
  (.seq (.load shV0 shP)
  (.seq (.blk [.const shP (toWord hEIm), .op .add shP shP shBlk])
  (.seq (.load shV1 shP)
  (.seq (.blk [.op .add shQ shBlk shBlk, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shQ shQ shT0])
  (.seq (.load shV2 shQ)
  (.seq (.blk [.op .xor shV2 shV2 shV0])
  (.seq (.store shQ shV2)
  (.seq (.blk [.op .add shQ shQ cOne])
  (.seq (.load shV3 shQ)
  (.seq (.blk [.op .xor shV3 shV3 shV1])
  (.seq (.store shQ shV3)
        (.blk [.op .add shBlk shBlk cOne]))))))))))))

def xorHighIR (hiAddr : ℕ) : XIR :=
  .seq (evalHighCoordIR hiAddr hERe)
  (.seq (evalHighCoordIR (hiAddr + 1) hEIm)
  (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
        (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)))

def copyHiIR (hiAddr : ℕ) : XIR :=
  .seq (mcpIR 6 hiAddr 2 (XGB.colBD 0 + 65536))
       (mcpIR 6 (hiAddr + 1) 2 (XGB.colBD 0 + XGB.strD 0 + 65536))

/-- **Complete Step H L0 glue XIR with `hi` handling**: unpacks `G` (building `hTb`), precomputes projection,
evaluates `ψ_0..3`, subtracts `highF 16 6 hi` from `bfD 0 6`, scans `S_pass`, runs 8-block Pigeonhole `FD1`,
restores `bfD 0 6` bit-exactly via self-inverse XOR, and copies `hi[0..5]` into `colBD 0 + 65536..65541`
and `colBD 0 + strD 0 + 65536..65541`. -/
def stepHFullGlueIR (zetaAddr zAddr hiAddr : ℕ) : XIR :=
  .seq unpackGIR
  (.seq (prepProjIR zetaAddr zAddr)
  (.seq evalPsiIR
  (.seq (xorHighIR hiAddr)
  (.seq scanPassIR
  (.seq pigeonFD1IR
  (.seq (xorHighIR hiAddr)
        (copyHiIR hiAddr)))))))

private theorem evalHighCoordIR_static_eq (src dst : ℕ) :
    wellFormed (evalHighCoordIR src dst) = wellFormed (evalHighCoordIR 0 0) ∧
    fixed (evalHighCoordIR src dst) = fixed (evalHighCoordIR 0 0) ∧
    hasOutF (evalHighCoordIR src dst) = hasOutF (evalHighCoordIR 0 0) ∧
    cost (evalHighCoordIR src dst) 0 = cost (evalHighCoordIR 0 0) 0 ∧
    sizeIR (evalHighCoordIR src dst) = sizeIR (evalHighCoordIR 0 0) := by
  have hz : ∀ a, wellFormed (zeroIR (2 ^ 25) a) = wellFormed (zeroIR (2 ^ 25) 0) ∧
      fixed (zeroIR (2 ^ 25) a) = fixed (zeroIR (2 ^ 25) 0) ∧
      hasOutF (zeroIR (2 ^ 25) a) = hasOutF (zeroIR (2 ^ 25) 0) ∧
      cost (zeroIR (2 ^ 25) a) 0 = cost (zeroIR (2 ^ 25) 0) 0 ∧
      sizeIR (zeroIR (2 ^ 25) a) = sizeIR (zeroIR (2 ^ 25) 0) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hm : ∀ a b, wellFormed (mcpIR 6 a 2 b) = wellFormed (mcpIR 6 0 2 0) ∧
      fixed (mcpIR 6 a 2 b) = fixed (mcpIR 6 0 2 0) ∧
      hasOutF (mcpIR 6 a 2 b) = hasOutF (mcpIR 6 0 2 0) ∧
      cost (mcpIR 6 a 2 b) 0 = cost (mcpIR 6 0 2 0) 0 ∧
      sizeIR (mcpIR 6 a 2 b) = sizeIR (mcpIR 6 0 2 0) := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold evalHighCoordIR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wellFormed, fixed, hasOutF, cost, sizeIR, (hz dst).1, (hz dst).2.1, (hz dst).2.2.1,
      (hz dst).2.2.2.1, (hz dst).2.2.2.2, (hm src (dst + 65536)).1, (hm src (dst + 65536)).2.1,
      (hm src (dst + 65536)).2.2.1, (hm src (dst + 65536)).2.2.2.1, (hm src (dst + 65536)).2.2.2.2] <;> rfl

private theorem xorHighIR_static_eq (hiAddr : ℕ) :
    wellFormed (xorHighIR hiAddr) = wellFormed (xorHighIR 0) ∧
    fixed (xorHighIR hiAddr) = fixed (xorHighIR 0) ∧
    hasOutF (xorHighIR hiAddr) = hasOutF (xorHighIR 0) ∧
    cost (xorHighIR hiAddr) 0 = cost (xorHighIR 0) 0 ∧
    sizeIR (xorHighIR hiAddr) = sizeIR (xorHighIR 0) := by
  have h1 := evalHighCoordIR_static_eq hiAddr hERe
  have h2 := evalHighCoordIR_static_eq (hiAddr + 1) hEIm
  have h1' := evalHighCoordIR_static_eq 0 hERe
  have h2' := evalHighCoordIR_static_eq (0 + 1) hEIm
  unfold xorHighIR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wellFormed, fixed, hasOutF, cost, sizeIR,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
      h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2.1, h1'.2.2.2.2,
      h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1, h2'.2.2.2.2]

private theorem copyHiIR_static_eq (hiAddr : ℕ) :
    wellFormed (copyHiIR hiAddr) = wellFormed (copyHiIR 0) ∧
    fixed (copyHiIR hiAddr) = fixed (copyHiIR 0) ∧
    hasOutF (copyHiIR hiAddr) = hasOutF (copyHiIR 0) ∧
    cost (copyHiIR hiAddr) 0 = cost (copyHiIR 0) 0 ∧
    sizeIR (copyHiIR hiAddr) = sizeIR (copyHiIR 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem stepHFullGlueIR_static_eq (zetaAddr zAddr hiAddr : ℕ) :
    wellFormed (stepHFullGlueIR zetaAddr zAddr hiAddr) = wellFormed (stepHFullGlueIR 0 0 0) ∧
    fixed (stepHFullGlueIR zetaAddr zAddr hiAddr) = fixed (stepHFullGlueIR 0 0 0) ∧
    hasOutF (stepHFullGlueIR zetaAddr zAddr hiAddr) = hasOutF (stepHFullGlueIR 0 0 0) ∧
    cost (stepHFullGlueIR zetaAddr zAddr hiAddr) 0 = cost (stepHFullGlueIR 0 0 0) 0 ∧
    sizeIR (stepHFullGlueIR zetaAddr zAddr hiAddr) = sizeIR (stepHFullGlueIR 0 0 0) := by
  have hp := prepProjIR_static_eq zetaAddr zAddr
  have hx := xorHighIR_static_eq hiAddr
  have hc := copyHiIR_static_eq hiAddr
  unfold stepHFullGlueIR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wellFormed, fixed, hasOutF, cost, sizeIR,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
      hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]

private theorem xorHigh_copyHi_static :
    wellFormed (evalHighCoordIR 0 0) = true ∧ fixed (evalHighCoordIR 0 0) = true ∧
    hasOutF (evalHighCoordIR 0 0) = false ∧ cost (evalHighCoordIR 0 0) 0 ≤ 450000000000 ∧
    sizeIR (evalHighCoordIR 0 0) ≤ 1000 ∧
    wellFormed (copyHiIR 0) = true ∧ fixed (copyHiIR 0) = true ∧ hasOutF (copyHiIR 0) = false ∧
    cost (copyHiIR 0) 0 ≤ 10000 ∧ sizeIR (copyHiIR 0) ≤ 100 ∧
    wellFormed (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) = true ∧
    fixed (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) = true ∧
    hasOutF (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) = false ∧
    cost (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) 0 ≤ 10000000000 ∧
    sizeIR (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) ≤ 100 := by
  decide +kernel

theorem stepHFullGlueIR_static :
    wellFormed (xorHighIR 0) = true ∧
    wellFormed (copyHiIR 0) = true ∧
    fixed (xorHighIR 0) = true ∧
    fixed (copyHiIR 0) = true ∧
    hasOutF (xorHighIR 0) = false ∧
    hasOutF (copyHiIR 0) = false ∧
    cost (stepHFullGlueIR 0 0 0) 0 ≤ 90000000000000 ∧
    sizeIR (stepHFullGlueIR 0 0 0) ≤ 65000 := by
  obtain ⟨ew, ef, eo, ec, es, cw, cf, co, cc, cs, bw, bf, bo, bc, bs⟩ := xorHigh_copyHi_static
  have h1 := evalHighCoordIR_static_eq 0 hERe
  have h2 := evalHighCoordIR_static_eq (0 + 1) hEIm
  have sw : ∀ a b, wellFormed (.seq a b) = (wellFormed a && wellFormed b) := fun _ _ => rfl
  have sf : ∀ a b, fixed (.seq a b) = (fixed a && fixed b) := fun _ _ => rfl
  have so : ∀ a b, hasOutF (.seq a b) = (hasOutF a || hasOutF b) := fun _ _ => rfl
  have sc : ∀ a b, cost (.seq a b) 0 = cost a 0 + cost b 0 + 1 := fun _ _ => rfl
  have ss : ∀ a b, sizeIR (.seq a b) = sizeIR a + sizeIR b + 1 := fun _ _ => rfl
  have hxw : wellFormed (xorHighIR 0) = true := by
    rw [xorHighIR, sw, sw, h1.1, h2.1, ew, bw]; rfl
  have hxf : fixed (xorHighIR 0) = true := by
    rw [xorHighIR, sf, sf, h1.2.1, h2.2.1, ef, bf]; rfl
  have hxo : hasOutF (xorHighIR 0) = false := by
    rw [xorHighIR, so, so, h1.2.2.1, h2.2.2.1, eo, bo]; rfl
  have hxc : cost (xorHighIR 0) 0 ≤ 990000000000 := by
    rw [xorHighIR, sc, sc, h1.2.2.2.1, h2.2.2.2.1]
    generalize cost (evalHighCoordIR 0 0) 0 = xe at ec ⊢
    generalize cost (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) 0 = xb at bc ⊢
    omega
  have hxs : sizeIR (xorHighIR 0) ≤ 2110 := by
    rw [xorHighIR, ss, ss, h1.2.2.2.2, h2.2.2.2.2]
    generalize sizeIR (evalHighCoordIR 0 0) = xe at es ⊢
    generalize sizeIR (.seq (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))])
      (.loopK shBlkC shBlkN (toWord (2 ^ 25)) xorHighBody)) = xb at bs ⊢
    omega
  have hgc := stepHGlueIR_cost_tight
  have hgs := stepHGlueIR_size_le.2.2.2.2.2
  have hfc : cost (stepHFullGlueIR 0 0 0) 0 ≤ 90000000000000 := by
    rw [stepHFullGlueIR, sc, sc, sc, sc, sc, sc, sc]
    rw [stepHGlueIR, sc, sc, sc, sc] at hgc
    generalize cost unpackGIR 0 = x1 at hgc ⊢
    generalize cost (prepProjIR 0 0) 0 = x2 at hgc ⊢
    generalize cost evalPsiIR 0 = x3 at hgc ⊢
    generalize cost (xorHighIR 0) 0 = x4 at hxc ⊢
    generalize cost scanPassIR 0 = x5 at hgc ⊢
    generalize cost pigeonFD1IR 0 = x6 at hgc ⊢
    generalize cost (copyHiIR 0) 0 = x7 at cc ⊢
    omega
  have hfs : sizeIR (stepHFullGlueIR 0 0 0) ≤ 65000 := by
    rw [stepHFullGlueIR, ss, ss, ss, ss, ss, ss, ss]
    rw [stepHGlueIR, ss, ss, ss, ss] at hgs
    generalize sizeIR unpackGIR = x1 at hgs ⊢
    generalize sizeIR (prepProjIR 0 0) = x2 at hgs ⊢
    generalize sizeIR evalPsiIR = x3 at hgs ⊢
    generalize sizeIR (xorHighIR 0) = x4 at hxs ⊢
    generalize sizeIR scanPassIR = x5 at hgs ⊢
    generalize sizeIR pigeonFD1IR = x6 at hgs ⊢
    generalize sizeIR (copyHiIR 0) = x7 at cs ⊢
    omega
  exact ⟨hxw, cw, hxf, cf, hxo, co, hfc, hfs⟩

theorem stepHFullGlueIR_wf (zetaAddr zAddr hiAddr : ℕ) : WF (stepHFullGlueIR zetaAddr zAddr hiAddr) := by
  have h1 := stepHGlueIR_wf_fixed_out
  have h2 := stepHFullGlueIR_static
  have h0 : wellFormed (stepHFullGlueIR 0 0 0) = true := by
    simp [stepHFullGlueIR, wellFormed, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2.1, h2.2.1]
  exact (wellFormed_iff _).1 ((stepHFullGlueIR_static_eq zetaAddr zAddr hiAddr).1.trans h0)

theorem stepHFullGlueIR_noLoopT (zetaAddr zAddr hiAddr : ℕ) : NoLoopT (stepHFullGlueIR zetaAddr zAddr hiAddr) := by
  have h1 := stepHGlueIR_wf_fixed_out.2.2.2.2.2.1
  have h2 := stepHFullGlueIR_static
  have h0 : fixed (stepHFullGlueIR 0 0 0) = true := by
    simp only [stepHGlueIR, fixed, Bool.and_eq_true] at h1
    simp [stepHFullGlueIR, fixed, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1]
  exact (fixed_iff _).1 ((stepHFullGlueIR_static_eq zetaAddr zAddr hiAddr).2.1.trans h0)

theorem stepHFullGlueIR_hasOutF (zetaAddr zAddr hiAddr : ℕ) : hasOutF (stepHFullGlueIR zetaAddr zAddr hiAddr) = false := by
  have h1 := stepHGlueIR_wf_fixed_out.2.2.2.2.2.2
  have h2 := stepHFullGlueIR_static
  have h0 : hasOutF (stepHFullGlueIR 0 0 0) = false := by
    simp only [stepHGlueIR, hasOutF, Bool.or_eq_false_iff] at h1
    simp [stepHFullGlueIR, hasOutF, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.2.2.1, h2.2.2.2.2.2.1]
  exact (stepHFullGlueIR_static_eq zetaAddr zAddr hiAddr).2.2.1.trans h0

theorem stepHFullGlueIR_outs (zetaAddr zAddr hiAddr t : ℕ) : outs (stepHFullGlueIR zetaAddr zAddr hiAddr) t = 0 :=
  outs_zero _ t (stepHFullGlueIR_hasOutF zetaAddr zAddr hiAddr)

theorem stepHFullGlueIR_cost (zetaAddr zAddr hiAddr t : ℕ) :
    cost (stepHFullGlueIR zetaAddr zAddr hiAddr) t ≤ 90000000000000 := by
  rw [cost_fixed _ t (stepHFullGlueIR_noLoopT zetaAddr zAddr hiAddr),
    (stepHFullGlueIR_static_eq zetaAddr zAddr hiAddr).2.2.2.1]
  exact stepHFullGlueIR_static.2.2.2.2.2.2.1

theorem stepHFullGlueIR_size (zetaAddr zAddr hiAddr : ℕ) :
    sizeIR (stepHFullGlueIR zetaAddr zAddr hiAddr) ≤ 65000 := by
  rw [(stepHFullGlueIR_static_eq zetaAddr zAddr hiAddr).2.2.2.2]
  exact stepHFullGlueIR_static.2.2.2.2.2.2.2

private theorem rd_eq_of_rdK_eq {M₁ M₂ : Mem} {a₁ a₂ : ℕ} (h : rdK M₁ a₁ = rdK M₂ a₂) :
    rd M₁ a₁ = rd M₂ a₂ :=
  (BF64.toBitVec_ofBitVec _).symm.trans ((congrArg BF64.toBitVec h).trans (BF64.toBitVec_ofBitVec _))

private theorem evalHighCoordIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {src dst : ℕ} {v : ℕ → BF64}
    (hsrc : regs ≤ src ∧ src + 12 ≤ dst)
    (hdst : hERe ≤ dst ∧ dst + 2 ^ 25 ≤ hBFD)
    (hsz : dst + 2 ^ 25 ≤ s.M.size)
    (hTbV : ∀ r < 26, ∀ i < 26, rdK s.M (hTb + 26 * r + i) = (wRow point 26 r).getD i 0)
    (hv : ∀ k < 6, rdK s.M (src + 2 * k) = v k) :
    let vec : Fin (2 ^ 25) → BF64 := fun x => if 65536 ≤ x.val ∧ x.val < 65542 then v (x.val - 65536) else 0
    let t := semXIR I (evalHighCoordIR src dst) s
    (∀ p < 2 ^ 25, rdK t.M (dst + p) = encN point vec p) ∧
    Inv t.M ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < dst ∨ dst + 2 ^ 25 ≤ x) → rd t.M x = rd s.M x := by
  dsimp only
  have hRegERe : regs ≤ hERe := by decide +kernel
  have hTbERe : hTb + 26 * 26 ≤ hERe := by decide +kernel
  have hBFD64 : hBFD < 2 ^ 64 := by decide +kernel
  have hRegTb : regs ≤ hTb := by decide +kernel
  have hdst_ge : regs ≤ dst := le_trans hRegERe hdst.1
  have hdst_lt64 : dst + 2 ^ 25 < 2 ^ 64 := by clear * - hdst hBFD64; omega
  rw [evalHighCoordIR, semXIR_seq, semXIR_seq, semXIR_seq]
  obtain ⟨z1, f1, m1⟩ := zeroIR_sem (n := 2 ^ 25) (dst := dst) I s hM (by decide +kernel) hdst_ge hdst_lt64 hsz
  have sz1 : (semXIR I (zeroIR (2 ^ 25) dst) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (zeroIR (2 ^ 25) dst) s = s1 at z1 f1 m1 sz1 ⊢
  obtain ⟨c2, f2, m2⟩ := mcpIR_sem (n := 6) (src := src) (str := 2) (dst := dst + 65536) I s1 m1
    (by decide +kernel) (by clear * - hsrc hdst_lt64; omega) (by decide +kernel) (by clear * - hdst_ge; omega)
    (by clear * - hdst_lt64; omega) (by rw [sz1]; clear * - hsz; omega)
    (fun j hj => Or.inl (by clear * - hsrc hj; omega)) (fun j hj => by clear * - hsrc hj; omega)
  have sz2 : (semXIR I (mcpIR 6 src 2 (dst + 65536)) s1).M.size = s.M.size := (size_sem ..).trans sz1
  generalize semXIR I (mcpIR 6 src 2 (dst + 65536)) s1 = s2 at c2 f2 m2 sz2 ⊢
  let b3 := XIR.blk [.const rA0 (toWord dst)]
  have m3 := inv_sem (P := b3) I (wf_blk_of (by simp [rA0, Prim.dst])) m2
  have sz3 : (semXIR I b3 s2).M.size = s.M.size := (size_sem ..).trans sz2
  have hr3 : rd (semXIR I b3 s2).M rA0 = toWord dst := by
    have hs2 := m2.1
    simp only [b3, sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_self (lt_of_lt_of_le (by decide +kernel) hs2)
  have f3 : ∀ x, regs ≤ x → rd (semXIR I b3 s2).M x = rd s2.M x := fun x hx => by
    simp only [b3, sem_blk, runPrims, List.foldl, Prim.run]
    exact rd_set_ne (by clear * - hx; unfold rA0 regs at *; omega)
  generalize semXIR I b3 s2 = s3 at m3 sz3 hr3 f3 ⊢
  let Y : ℕ → BF64 := fun x => if 65536 ≤ x ∧ x < 65542 then v (x - 65536) else 0
  have hY3 : ∀ x < 2 ^ 25, rdK s3.M (dst + x) = Y x := fun x hx => by
    rw [rdK_eq (f3 _ (by clear * - hdst_ge; omega))]
    by_cases hhi : 65536 ≤ x ∧ x < 65542
    · have heq : dst + x = dst + 65536 + (x - 65536) := by clear * - hhi; omega
      rw [heq, rdK_eq (c2 (x - 65536) (by clear * - hhi; omega)),
        rdK_eq (f1 _ (by clear * - hsrc hhi; omega) (Or.inl (by clear * - hsrc hhi; omega))),
        hv (x - 65536) (by clear * - hhi; omega)]
      simp only [Y, hhi, and_self, ↓reduceIte]
    · rw [rdK_eq (f2 _ (by clear * - hdst_ge; omega) (by clear * - hhi; omega))]
      change wK (rd s1.M (dst + x)) = Y x
      rw [z1 x hx]
      simp only [Y, hhi, ↓reduceIte]
      rfl
  have hTb3 : ∀ r < 26, ∀ i < 26, rdK s3.M (hTb + 26 * r + i) = (wRow point 26 r).getD i 0 := fun r hr i hi => by
    have hreg : regs ≤ hTb + 26 * r + i := by clear * - hRegTb; omega
    have hlt : hTb + 26 * r + i < dst := by clear * - hTbERe hdst hr hi; omega
    rw [rdK_eq (f3 _ hreg), rdK_eq (f2 _ hreg (Or.inl (by clear * - hlt; omega))),
      rdK_eq (f1 _ hreg (Or.inl hlt)), hTbV r hr i hi]
  obtain ⟨fw4, f4, m4⟩ := NTT.fwd2NIR_sem (N := 26) (A := dst) (tb := hTb) (ℓ := 25) (Y := Y)
    I s3 m3 (by norm_num) (by norm_num) hdst_ge hdst_lt64
    (by rw [sz3]; exact hsz) (by decide +kernel) (by decide +kernel)
    (Or.inl (by clear * - hTbERe hdst; omega)) hr3 hTb3 hY3
  refine ⟨fun p hp => ?_, m4, (size_sem ..).trans sz3, fun x hx hout => ?_⟩
  · rw [fw4 p hp]
    exact fwdRun_enc point_xor (point_injOn_N (by norm_num)) le_rfl (by norm_num) _ Y
      (fun x => by dsimp only [Y]; split_ifs <;> first | rfl | omega) hp
  · rw [f4 x hx hout, f3 x hx, f2 x hx (by clear * - hout; omega), f1 x hx hout]

private theorem xorHighBody_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {p : ℕ} (hp : p < 2 ^ 25) (hsz : hEIm + 2 ^ 25 ≤ s.M.size)
    (hBlk : rd s.M shBlk = toWord p) :
    let t := semXIR I xorHighBody s
    rdE2 t.M (XGB.bfD 0 6 + 2 * p) = rdE2 s.M (XGB.bfD 0 6 + 2 * p) + ⟨rdK s.M (hERe + p), rdK s.M (hEIm + p)⟩ ∧
    rd t.M shBlk = toWord (p + 1) ∧
    Inv t.M ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → x ≠ XGB.bfD 0 6 + 2 * p → x ≠ XGB.bfD 0 6 + 2 * p + 1 → rd t.M x = rd s.M x := by
  dsimp only
  have hbf_lt : XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hERe := by decide +kernel
  have hbf_ge : regs ≤ XGB.bfD 0 6 := by decide +kernel
  have hreg_re : regs ≤ hERe := by decide +kernel
  have hreg_im : regs ≤ hEIm := by decide +kernel
  have hre_lt : hERe + 2 ^ 25 ≤ hEIm := by decide +kernel
  have him_lt : hEIm + 2 ^ 25 < 2 ^ 64 := by decide +kernel
  have hv0_lt : shV0 < regs := by decide +kernel
  have hv1_lt : shV1 < regs := by decide +kernel
  have hv2_lt : shV2 < regs := by decide +kernel
  have hv3_lt : shV3 < regs := by decide +kernel
  have htmp_lt : cTmp < regs := by decide +kernel
  have hq_lt : shQ < regs := by decide +kernel
  have hblk_lt : shBlk < regs := by decide +kernel
  rw [xorHighBody, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
    semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- 1. shP = hERe + p
  obtain ⟨m1, z1, f1⟩ := block54 I s hM [.const shP (toWord hERe), .op .add shP shP shBlk] (by decide +kernel)
  have hp1 : rd (semXIR I (.blk [.const shP (toWord hERe), .op .add shP shP shBlk]) s).M shP = toWord (hERe + p) := by
    have hs := hM.1
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide +kernel) hs),
      rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), rd_set_ne (by decide +kernel : shP ≠ shBlk), hBlk, toWord_add]
  have hb1 : rd (semXIR I (.blk [.const shP (toWord hERe), .op .add shP shP shBlk]) s).M shBlk = toWord p :=
    (rd_blk_of_not_dst I _ s (by simp +decide)).trans hBlk
  generalize semXIR I (.blk [.const shP (toWord hERe), .op .add shP shP shBlk]) s = s1 at m1 z1 f1 hp1 hb1 ⊢
  -- 2. load shV0 [hERe + p]
  obtain ⟨l2, f2, m2⟩ := load_sem (d := shV0) (p := shP) (x := hERe + p) I s1 m1 (by decide +kernel) (by decide +kernel) hp1
    (by clear * - hp hre_lt him_lt; omega)
  have z2 : (semXIR I (.load shV0 shP) s1).M.size = s.M.size := (size_sem ..).trans z1
  have v0_2 : rd (semXIR I (.load shV0 shP) s1).M shV0 = rd s.M (hERe + p) :=
    l2.trans (f1 _ (by clear * - hreg_re; omega))
  have hb2 : rd (semXIR I (.load shV0 shP) s1).M shBlk = toWord p := (f2 shBlk (by decide +kernel)).trans hb1
  generalize semXIR I (.load shV0 shP) s1 = s2 at l2 f2 m2 z2 v0_2 hb2 ⊢
  -- 3. shP = hEIm + p
  obtain ⟨m3, z3, f3⟩ := block54 I s2 m2 [.const shP (toWord hEIm), .op .add shP shP shBlk] (by decide +kernel)
  have hp3 : rd (semXIR I (.blk [.const shP (toWord hEIm), .op .add shP shP shBlk]) s2).M shP = toWord (hEIm + p) := by
    have hs := m2.1
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide +kernel) hs),
      rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), rd_set_ne (by decide +kernel : shP ≠ shBlk), hb2, toWord_add]
  have hb3 : rd (semXIR I (.blk [.const shP (toWord hEIm), .op .add shP shP shBlk]) s2).M shBlk = toWord p :=
    (rd_blk_of_not_dst I _ s2 (by simp +decide)).trans hb2
  have v0_3 : rd (semXIR I (.blk [.const shP (toWord hEIm), .op .add shP shP shBlk]) s2).M shV0 = rd s.M (hERe + p) :=
    (rd_blk_of_not_dst I _ s2 (by simp +decide)).trans v0_2
  have z3' := z3.trans z2
  generalize semXIR I (.blk [.const shP (toWord hEIm), .op .add shP shP shBlk]) s2 = s3 at m3 z3' f3 hp3 hb3 v0_3 ⊢
  -- 4. load shV1 [hEIm + p]
  obtain ⟨l4, f4, m4⟩ := load_sem (d := shV1) (p := shP) (x := hEIm + p) I s3 m3 (by decide +kernel) (by decide +kernel) hp3
    (by clear * - hp him_lt; omega)
  have z4 : (semXIR I (.load shV1 shP) s3).M.size = s.M.size := (size_sem ..).trans z3'
  have v1_4 : rd (semXIR I (.load shV1 shP) s3).M shV1 = rd s.M (hEIm + p) :=
    l4.trans ((f3 _ (by clear * - hreg_im; omega)).trans
      ((f2 _ (by clear * - hv0_lt hreg_im; omega)).trans (f1 _ (by clear * - hreg_im; omega))))
  have v0_4 : rd (semXIR I (.load shV1 shP) s3).M shV0 = rd s.M (hERe + p) := (f4 shV0 (by decide +kernel)).trans v0_3
  have hb4 : rd (semXIR I (.load shV1 shP) s3).M shBlk = toWord p := (f4 shBlk (by decide +kernel)).trans hb3
  have fr4 : ∀ x, regs ≤ x → rd (semXIR I (.load shV1 shP) s3).M x = rd s.M x := fun x hx =>
    (f4 x (by clear * - hx hv1_lt; omega)).trans ((f3 x hx).trans ((f2 x (by clear * - hx hv0_lt; omega)).trans (f1 x hx)))
  generalize semXIR I (.load shV1 shP) s3 = s4 at l4 f4 m4 z4 v1_4 v0_4 hb4 fr4 ⊢
  -- 5. shQ = bfD 0 6 + 2 * p
  let b5 := XIR.blk [.op .add shQ shBlk shBlk, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shQ shQ shT0]
  obtain ⟨m5, z5, f5⟩ := block54 I s4 m4 [.op .add shQ shBlk shBlk, .const shT0 (toWord (XGB.bfD 0 6)), .op .add shQ shQ shT0] (by decide +kernel)
  have hq5 : rd (semXIR I b5 s4).M shQ = toWord (XGB.bfD 0 6 + 2 * p) := by
    have hs := m4.1
    simp only [b5, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide +kernel) hs),
      rd_set_self (by simp only [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide +kernel) hs),
      rd_set_ne (by decide +kernel : shT0 ≠ shQ),
      rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), hb4, toWord_add, toWord_add,
      show p + p + XGB.bfD 0 6 = XGB.bfD 0 6 + 2 * p by omega]
  have v0_5 : rd (semXIR I b5 s4).M shV0 = rd s.M (hERe + p) := (rd_blk_of_not_dst I _ s4 (by simp +decide)).trans v0_4
  have v1_5 : rd (semXIR I b5 s4).M shV1 = rd s.M (hEIm + p) := (rd_blk_of_not_dst I _ s4 (by simp +decide)).trans v1_4
  have hb5 : rd (semXIR I b5 s4).M shBlk = toWord p := (rd_blk_of_not_dst I _ s4 (by simp +decide)).trans hb4
  have z5' := z5.trans z4
  generalize semXIR I b5 s4 = s5 at m5 z5' f5 hq5 v0_5 v1_5 hb5 ⊢
  -- 6. load shV2 [bfD 0 6 + 2 * p]
  obtain ⟨l6, f6, m6⟩ := load_sem (d := shV2) (p := shQ) (x := XGB.bfD 0 6 + 2 * p) I s5 m5 (by decide +kernel) (by decide +kernel) hq5
    (by clear * - hp hbf_lt hre_lt him_lt; omega)
  have z6 : (semXIR I (.load shV2 shQ) s5).M.size = s.M.size := (size_sem ..).trans z5'
  have v2_6 : rd (semXIR I (.load shV2 shQ) s5).M shV2 = rd s.M (XGB.bfD 0 6 + 2 * p) :=
    l6.trans ((f5 _ (by clear * - hbf_ge; omega)).trans (fr4 _ (by clear * - hbf_ge; omega)))
  have hq6 : rd (semXIR I (.load shV2 shQ) s5).M shQ = toWord (XGB.bfD 0 6 + 2 * p) := (f6 shQ (by decide +kernel)).trans hq5
  have v0_6 : rd (semXIR I (.load shV2 shQ) s5).M shV0 = rd s.M (hERe + p) := (f6 shV0 (by decide +kernel)).trans v0_5
  have v1_6 : rd (semXIR I (.load shV2 shQ) s5).M shV1 = rd s.M (hEIm + p) := (f6 shV1 (by decide +kernel)).trans v1_5
  have hb6 : rd (semXIR I (.load shV2 shQ) s5).M shBlk = toWord p := (f6 shBlk (by decide +kernel)).trans hb5
  generalize semXIR I (.load shV2 shQ) s5 = s6 at l6 f6 m6 z6 v2_6 hq6 v0_6 v1_6 hb6 ⊢
  -- 7. shV2 := shV2 ^^^ shV0
  obtain ⟨m7, z7, f7⟩ := block54 I s6 m6 [.op .xor shV2 shV2 shV0] (by decide +kernel)
  have v2_7 : rdK (semXIR I (.blk [.op .xor shV2 shV2 shV0]) s6).M shV2 =
      rdK s.M (XGB.bfD 0 6 + 2 * p) + rdK s.M (hERe + p) := by
    have hs := m6.1
    simp only [rdK, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), v2_6, v0_6, wK_xor]
  have hq7 : rd (semXIR I (.blk [.op .xor shV2 shV2 shV0]) s6).M shQ = toWord (XGB.bfD 0 6 + 2 * p) :=
    (rd_blk_of_not_dst I _ s6 (by simp +decide)).trans hq6
  have v1_7 : rd (semXIR I (.blk [.op .xor shV2 shV2 shV0]) s6).M shV1 = rd s.M (hEIm + p) :=
    (rd_blk_of_not_dst I _ s6 (by simp +decide)).trans v1_6
  have hb7 : rd (semXIR I (.blk [.op .xor shV2 shV2 shV0]) s6).M shBlk = toWord p :=
    (rd_blk_of_not_dst I _ s6 (by simp +decide)).trans hb6
  have z7' := z7.trans z6
  generalize semXIR I (.blk [.op .xor shV2 shV2 shV0]) s6 = s7 at m7 z7' f7 v2_7 hq7 v1_7 hb7 ⊢
  -- 8. store [bfD 0 6 + 2 * p] shV2
  obtain ⟨st8, f8, m8⟩ := store_sem (p := shQ) (v := shV2) (x := XGB.bfD 0 6 + 2 * p) I s7 m7
    (by decide +kernel) (by decide +kernel) hq7 (by clear * - hbf_ge; omega) (by clear * - hp hbf_lt hre_lt him_lt; omega)
    (by rw [z7']; clear * - hp hbf_lt hre_lt hsz; omega)
  have z8 : (semXIR I (.store shQ shV2) s7).M.size = s.M.size := (size_sem ..).trans z7'
  have re8 : rdK (semXIR I (.store shQ shV2) s7).M (XGB.bfD 0 6 + 2 * p) =
      rdK s.M (XGB.bfD 0 6 + 2 * p) + rdK s.M (hERe + p) := (rdK_eq st8).trans v2_7
  have hq8 : rd (semXIR I (.store shQ shV2) s7).M shQ = toWord (XGB.bfD 0 6 + 2 * p) :=
    (f8 shQ (by clear * - hq_lt hbf_ge; omega) (by decide +kernel)).trans hq7
  have v1_8 : rd (semXIR I (.store shQ shV2) s7).M shV1 = rd s.M (hEIm + p) :=
    (f8 shV1 (by clear * - hv1_lt hbf_ge; omega) (by decide +kernel)).trans v1_7
  have hb8 : rd (semXIR I (.store shQ shV2) s7).M shBlk = toWord p :=
    (f8 shBlk (by clear * - hblk_lt hbf_ge; omega) (by decide +kernel)).trans hb7
  have fr8 : ∀ x, regs ≤ x → x ≠ XGB.bfD 0 6 + 2 * p → rd (semXIR I (.store shQ shV2) s7).M x = rd s.M x :=
    fun x hx hne => (f8 x hne (by clear * - hx htmp_lt; omega)).trans
      ((f7 x hx).trans ((f6 x (by clear * - hx hv2_lt; omega)).trans ((f5 x hx).trans (fr4 x hx))))
  generalize semXIR I (.store shQ shV2) s7 = s8 at st8 f8 m8 z8 re8 hq8 v1_8 hb8 fr8 ⊢
  -- 9. shQ := shQ + 1
  obtain ⟨m9, z9, f9⟩ := block54 I s8 m8 [.op .add shQ shQ cOne] (by decide +kernel)
  have hq9 : rd (semXIR I (.blk [.op .add shQ shQ cOne]) s8).M shQ = toWord (XGB.bfD 0 6 + 2 * p + 1) := by
    have hs := m8.1
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), hq8, show rd s8.M cOne = toWord 1 from m8.2 0 (by decide +kernel), toWord_add]
  have v1_9 : rd (semXIR I (.blk [.op .add shQ shQ cOne]) s8).M shV1 = rd s.M (hEIm + p) :=
    (rd_blk_of_not_dst I _ s8 (by simp +decide)).trans v1_8
  have hb9 : rd (semXIR I (.blk [.op .add shQ shQ cOne]) s8).M shBlk = toWord p :=
    (rd_blk_of_not_dst I _ s8 (by simp +decide)).trans hb8
  have z9' := z9.trans z8
  generalize semXIR I (.blk [.op .add shQ shQ cOne]) s8 = s9 at m9 z9' f9 hq9 v1_9 hb9 ⊢
  -- 10. load shV3 [bfD 0 6 + 2 * p + 1]
  obtain ⟨l10, f10, m10⟩ := load_sem (d := shV3) (p := shQ) (x := XGB.bfD 0 6 + 2 * p + 1) I s9 m9 (by decide +kernel) (by decide +kernel) hq9
    (by clear * - hp hbf_lt hre_lt him_lt; omega)
  have z10 : (semXIR I (.load shV3 shQ) s9).M.size = s.M.size := (size_sem ..).trans z9'
  have v3_10 : rd (semXIR I (.load shV3 shQ) s9).M shV3 = rd s.M (XGB.bfD 0 6 + 2 * p + 1) :=
    l10.trans ((f9 _ (by clear * - hbf_ge; omega)).trans (fr8 _ (by clear * - hbf_ge; omega) (by omega)))
  have hq10 : rd (semXIR I (.load shV3 shQ) s9).M shQ = toWord (XGB.bfD 0 6 + 2 * p + 1) := (f10 shQ (by decide +kernel)).trans hq9
  have v1_10 : rd (semXIR I (.load shV3 shQ) s9).M shV1 = rd s.M (hEIm + p) := (f10 shV1 (by decide +kernel)).trans v1_9
  have hb10 : rd (semXIR I (.load shV3 shQ) s9).M shBlk = toWord p := (f10 shBlk (by decide +kernel)).trans hb9
  generalize semXIR I (.load shV3 shQ) s9 = s10 at l10 f10 m10 z10 v3_10 hq10 v1_10 hb10 ⊢
  -- 11. shV3 := shV3 ^^^ shV1
  obtain ⟨m11, z11, f11⟩ := block54 I s10 m10 [.op .xor shV3 shV3 shV1] (by decide +kernel)
  have v3_11 : rdK (semXIR I (.blk [.op .xor shV3 shV3 shV1]) s10).M shV3 =
      rdK s.M (XGB.bfD 0 6 + 2 * p + 1) + rdK s.M (hEIm + p) := by
    have hs := m10.1
    simp only [rdK, sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), v3_10, v1_10, wK_xor]
  have hq11 : rd (semXIR I (.blk [.op .xor shV3 shV3 shV1]) s10).M shQ = toWord (XGB.bfD 0 6 + 2 * p + 1) :=
    (rd_blk_of_not_dst I _ s10 (by simp +decide)).trans hq10
  have hb11 : rd (semXIR I (.blk [.op .xor shV3 shV3 shV1]) s10).M shBlk = toWord p :=
    (rd_blk_of_not_dst I _ s10 (by simp +decide)).trans hb10
  have z11' := z11.trans z10
  generalize semXIR I (.blk [.op .xor shV3 shV3 shV1]) s10 = s11 at m11 z11' f11 v3_11 hq11 hb11 ⊢
  -- 12. store [bfD 0 6 + 2 * p + 1] shV3
  obtain ⟨st12, f12, m12⟩ := store_sem (p := shQ) (v := shV3) (x := XGB.bfD 0 6 + 2 * p + 1) I s11 m11
    (by decide +kernel) (by decide +kernel) hq11 (by clear * - hbf_ge; omega) (by clear * - hp hbf_lt hre_lt him_lt; omega)
    (by rw [z11']; clear * - hp hbf_lt hre_lt hsz; omega)
  have z12 : (semXIR I (.store shQ shV3) s11).M.size = s.M.size := (size_sem ..).trans z11'
  have im12 : rdK (semXIR I (.store shQ shV3) s11).M (XGB.bfD 0 6 + 2 * p + 1) =
      rdK s.M (XGB.bfD 0 6 + 2 * p + 1) + rdK s.M (hEIm + p) := (rdK_eq st12).trans v3_11
  have re12 : rdK (semXIR I (.store shQ shV3) s11).M (XGB.bfD 0 6 + 2 * p) =
      rdK s.M (XGB.bfD 0 6 + 2 * p) + rdK s.M (hERe + p) :=
    (rdK_eq ((f12 _ (by omega) (by clear * - hbf_ge htmp_lt; omega)).trans
      ((f11 _ (by clear * - hbf_ge; omega)).trans ((f10 _ (by clear * - hbf_ge hv3_lt; omega)).trans
        (f9 _ (by clear * - hbf_ge; omega)))))).trans re8
  have hb12 : rd (semXIR I (.store shQ shV3) s11).M shBlk = toWord p :=
    (f12 shBlk (by clear * - hblk_lt hbf_ge; omega) (by decide +kernel)).trans hb11
  have fr12 : ∀ x, regs ≤ x → x ≠ XGB.bfD 0 6 + 2 * p → x ≠ XGB.bfD 0 6 + 2 * p + 1 →
      rd (semXIR I (.store shQ shV3) s11).M x = rd s.M x :=
    fun x hx h1 h2 => (f12 x h2 (by clear * - hx htmp_lt; omega)).trans
      ((f11 x hx).trans ((f10 x (by clear * - hx hv3_lt; omega)).trans ((f9 x hx).trans (fr8 x hx h1))))
  generalize semXIR I (.store shQ shV3) s11 = s12 at st12 f12 m12 z12 im12 re12 hb12 fr12 ⊢
  -- 13. shBlk := shBlk + 1
  obtain ⟨m13, z13, f13⟩ := block54 I s12 m12 [.op .add shBlk shBlk cOne] (by decide +kernel)
  have hb13 : rd (semXIR I (.blk [.op .add shBlk shBlk cOne]) s12).M shBlk = toWord (p + 1) := by
    have hs := m12.1
    simp only [sem_blk, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (lt_of_lt_of_le (by decide +kernel) hs), hb12, show rd s12.M cOne = toWord 1 from m12.2 0 (by decide +kernel), toWord_add]
  refine ⟨QuadraticAlgebra.ext ((rdK_eq (f13 _ (by clear * - hbf_ge; omega))).trans re12)
      ((rdK_eq (f13 _ (by clear * - hbf_ge; omega))).trans im12),
    hb13, m13, z13.trans z12, fun x hx h1 h2 => (f13 x hx).trans (fr12 x hx h1 h2)⟩

private theorem out_sub {x a b c d : ℕ} (h : x < a ∨ d ≤ x) (ha : a ≤ b) (hd : c ≤ d) : x < b ∨ c ≤ x :=
  h.imp (fun hl => lt_of_lt_of_le hl ha) (fun hr => le_trans hd hr)

private theorem le_add2 {a b c d : ℕ} (h : a ≤ b) : a ≤ b + c + d := by omega
private theorem le_add1 {a b c : ℕ} (h : a ≤ b) : a ≤ b + c := Nat.le_trans h (Nat.le_add_right _ _)

private theorem xorHighIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {hiAddr : ℕ} {hi : List E2} {V : ℕ → E2}
    (hhiA : regs ≤ hiAddr ∧ hiAddr + 12 ≤ XGB.bfD 0 6)
    (hsz : hEIm + 2 ^ 25 ≤ s.M.size)
    (hTbV : ∀ r < 26, ∀ i < 26, rdK s.M (hTb + 26 * r + i) = (wRow point 26 r).getD i 0)
    (hHiV : ∀ k < 6, rdE2 s.M (hiAddr + 2 * k) = hi.getD k 0)
    (hV : ∀ p < 2 ^ 25, rdE2 s.M (XGB.bfD 0 6 + 2 * p) = V p) :
    let t := semXIR I (xorHighIR hiAddr) s
    (∀ p < 2 ^ 25, rdE2 t.M (XGB.bfD 0 6 + 2 * p) = V p + hiEval hi p) ∧
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < XGB.bfD 0 6 ∨ XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ x) →
      (x < hERe ∨ hEIm + 2 ^ 25 ≤ x) → rd t.M x = rd s.M x := by
  dsimp only
  have ho : (semXIR I (xorHighIR hiAddr) s).o = s.o := sem_oF I _ s (by
    change hasOutF (xorHighIR 0) = false
    exact stepHFullGlueIR_static.2.2.2.2.1)
  have hreg_bf : regs ≤ XGB.bfD 0 6 := by decide +kernel
  have hreg_tb : regs ≤ hTb := by decide +kernel
  have hreg_re : regs ≤ hERe := by decide +kernel
  have hreg_im : regs ≤ hEIm := by decide +kernel
  have hbf_re : XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hERe := by decide +kernel
  have hbf_im : XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hEIm := by decide +kernel
  have hre_im : hERe + 2 ^ 25 ≤ hEIm := by decide +kernel
  have hre_bfd : hERe + 2 ^ 25 ≤ hBFD := by decide +kernel
  have him_bfd : hEIm + 2 ^ 25 ≤ hBFD := by decide +kernel
  have hre_sz : hERe + 2 ^ 25 ≤ s.M.size := le_trans (by decide +kernel : hERe + 2 ^ 25 ≤ hEIm + 2 ^ 25) hsz
  have hhi_re : hiAddr + 12 ≤ hERe := le_trans hhiA.2 (by decide +kernel)
  have hhi1_im : hiAddr + 1 + 12 ≤ hEIm := le_trans (Nat.add_le_add_right (Nat.add_le_add_right hhiA.2 1) 0) (by decide +kernel)
  rw [xorHighIR, semXIR_seq, semXIR_seq, semXIR_seq] at ho ⊢
  obtain ⟨e1, m1, z1, f1⟩ := evalHighCoordIR_sem (src := hiAddr) (dst := hERe) (v := fun k => (hi.getD k 0).re)
    I s hM ⟨hhiA.1, hhi_re⟩ ⟨le_rfl, hre_bfd⟩
    hre_sz hTbV (fun k hk => congrArg QuadraticAlgebra.re (hHiV k hk))
  generalize semXIR I (evalHighCoordIR hiAddr hERe) s = s1 at e1 m1 z1 f1 ho ⊢
  obtain ⟨e2, m2, z2, f2⟩ := evalHighCoordIR_sem (src := hiAddr + 1) (dst := hEIm) (v := fun k => (hi.getD k 0).im)
    I s1 m1 ⟨le_trans hhiA.1 (Nat.le_add_right _ _), by
      have : hiAddr + 1 + 12 ≤ XGB.bfD 0 6 + 1 := by clear * - hhiA; omega
      exact le_trans this (by decide +kernel)⟩
    ⟨by decide +kernel, him_bfd⟩ (by rw [z1]; exact hsz)
    (fun r hr i hi => (rdK_eq (f1 _ (le_add2 hreg_tb)
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * r + i < hTb + 26 * 26 by clear * - hr hi; omega) (by decide +kernel : hTb + 26 * 26 ≤ hERe))))).trans (hTbV r hr i hi))
    (fun k hk => by
      have hlt : hiAddr + 2 * k + 1 < hERe :=
        lt_of_lt_of_le (show hiAddr + 2 * k + 1 < hiAddr + 12 by clear * - hk; omega) hhi_re
      rw [show hiAddr + 1 + 2 * k = hiAddr + 2 * k + 1 by omega,
        rdK_eq (f1 _ (le_trans hhiA.1 (by omega)) (Or.inl hlt))]
      exact congrArg QuadraticAlgebra.im (hHiV k hk))
  have z2' := z2.trans z1
  generalize semXIR I (evalHighCoordIR (hiAddr + 1) hEIm) s1 = s2 at e2 m2 z2' f2 ho ⊢
  have hRe2 : ∀ p < 2 ^ 25, rdK s2.M (hERe + p) = encN point (hiReVec hi) p := fun p hp =>
    (rdK_eq (f2 _ (le_trans hreg_re (Nat.le_add_right _ _))
      (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hp hERe) hre_im)))).trans (e1 p hp)
  have hV2 : ∀ p < 2 ^ 25, rdE2 s2.M (XGB.bfD 0 6 + 2 * p) = V p := fun p hp => by
    have hlt0 : XGB.bfD 0 6 + 2 * p < hERe :=
      lt_of_lt_of_le (show XGB.bfD 0 6 + 2 * p < XGB.bfD 0 6 + 2 * 2 ^ 25 by clear * - hp; omega) hbf_re
    have hlt1 : XGB.bfD 0 6 + 2 * p + 1 < hERe :=
      lt_of_lt_of_le (show XGB.bfD 0 6 + 2 * p + 1 < XGB.bfD 0 6 + 2 * 2 ^ 25 by clear * - hp; omega) hbf_re
    have hre_le_im : hERe ≤ hEIm := by decide +kernel
    exact (rdE2_eq_of_rd
      ((f2 _ (le_trans hreg_bf (Nat.le_add_right _ _)) (Or.inl (lt_of_lt_of_le hlt0 hre_le_im))).trans
        (f1 _ (le_trans hreg_bf (Nat.le_add_right _ _)) (Or.inl hlt0)))
      ((f2 _ (le_add2 hreg_bf) (Or.inl (lt_of_lt_of_le hlt1 hre_le_im))).trans
        (f1 _ (le_add2 hreg_bf) (Or.inl hlt1)))).trans (hV p hp)
  obtain ⟨m3, z3, f3⟩ := block54 I s2 m2 [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))] (by decide +kernel)
  have hBlk3 : rd (semXIR I (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))]) s2).M shBlk = toWord 0 := by
    have hs := m2.1
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide +kernel : shBlkN ≠ shBlk), rd_set_self (lt_of_lt_of_le (by decide +kernel) hs)]; rfl
  have hN3 : rd (semXIR I (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))]) s2).M shBlkN = toWord (2 ^ 25) := by
    have hs := m2.1
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide +kernel) hs)]
  have z3' := z3.trans z2'
  generalize semXIR I (.blk [.const shBlk 0, .const shBlkN (toWord (2 ^ 25))]) s2 = s3 at m3 z3' f3 hBlk3 hN3 ho ⊢
  let P : ℕ → St → Prop := fun p u =>
    Inv u.M ∧ u.M.size = s.M.size ∧ rd u.M shBlk = toWord p ∧
    (∀ j < p, rdE2 u.M (XGB.bfD 0 6 + 2 * j) = V j + hiEval hi j) ∧
    (∀ j, p ≤ j → j < 2 ^ 25 → rdE2 u.M (XGB.bfD 0 6 + 2 * j) = V j) ∧
    (∀ x, regs ≤ x → (x < XGB.bfD 0 6 ∨ XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ x) → rd u.M x = rd s2.M x)
  have h0 : P 0 ⟨entryK shBlkC shBlkN (toWord (2 ^ 25)) s3.M, s3.o⟩ := by
    refine ⟨inv_entryK m3 (by decide +kernel), (size_entryK ..).trans z3',
      (entryK_frame _ (by decide +kernel) (by decide +kernel)).trans hBlk3, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j _ hj => (rdE2_eq_of_rd
        ((regEntry54 _ (by decide +kernel) _ (le_trans hreg_bf (Nat.le_add_right _ _))).trans (f3 _ (le_trans hreg_bf (Nat.le_add_right _ _))))
        ((regEntry54 _ (by decide +kernel) _ (le_add2 hreg_bf)).trans (f3 _ (le_add2 hreg_bf)))).trans (hV2 j hj),
      fun x hx _ => (regEntry54 _ (by decide +kernel) x hx).trans (f3 x hx)⟩
  have step : ∀ p u, p < 2 ^ 25 → P p u → P (p + 1) (decS shBlkC (semXIR I xorHighBody u)) := by
    intro p u hp ⟨mu, zu, hbu, hdone, htodo, hfr⟩
    obtain ⟨hv, hbv, mv, zv, fv⟩ := xorHighBody_sem I u mu hp (by rw [zu]; exact hsz) hbu
    have hre_u : rdK u.M (hERe + p) = encN point (hiReVec hi) p :=
      (rdK_eq (hfr _ (le_trans hreg_re (Nat.le_add_right _ _)) (Or.inr (le_trans hbf_re (Nat.le_add_right _ _))))).trans (hRe2 p hp)
    have him_u : rdK u.M (hEIm + p) = encN point (hiImVec hi) p :=
      (rdK_eq (hfr _ (le_trans hreg_im (Nat.le_add_right _ _)) (Or.inr (le_trans hbf_im (Nat.le_add_right _ _))))).trans (e2 p hp)
    rw [htodo p le_rfl hp, hre_u, him_u] at hv
    generalize semXIR I xorHighBody u = v at hv hbv mv zv fv ⊢
    refine ⟨inv_decS mv (by decide +kernel), (size_decS ..).trans (zv.trans zu), (rd_decS (by decide +kernel) _).trans hbv,
      fun j hj => ?_, fun j hj1 hj2 => ?_, fun x hx hout => ?_⟩
    · have hreg : regs ≤ XGB.bfD 0 6 + 2 * j := le_trans hreg_bf (Nat.le_add_right _ _)
      rw [rdE2_eq_of_rd (regDec54 _ (by decide +kernel) _ hreg) (regDec54 _ (by decide +kernel) _ (le_trans hreg (Nat.le_add_right _ _)))]
      by_cases hjp : j = p
      · subst hjp; exact hv
      · rw [rdE2_eq_of_rd (fv _ hreg (by omega) (by omega)) (fv _ (le_trans hreg (Nat.le_add_right _ _)) (by omega) (by omega))]
        exact hdone j (by omega)
    · have hreg : regs ≤ XGB.bfD 0 6 + 2 * j := le_trans hreg_bf (Nat.le_add_right _ _)
      rw [rdE2_eq_of_rd (regDec54 _ (by decide +kernel) _ hreg) (regDec54 _ (by decide +kernel) _ (le_trans hreg (Nat.le_add_right _ _))),
        rdE2_eq_of_rd (fv _ hreg (by omega) (by omega)) (fv _ (le_trans hreg (Nat.le_add_right _ _)) (by omega) (by omega))]
      exact htodo j (by omega) hj2
    · exact (regDec54 _ (by decide +kernel) x hx).trans
        ((fv x hx (by clear * - hout hp; omega) (by clear * - hout hp; omega)).trans (hfr x hx hout))
  obtain ⟨mt, zt, _, hdone, _, hfr⟩ := loopK_run (K := 2 ^ 25) I xorHighBody P s3 m3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hN3 (by decide +kernel) h0 step
  refine ⟨hdone, mt, ho, zt, fun x hx hbfOut hscrOut => ?_⟩
  exact (hfr x hx hbfOut).trans
    ((f2 x hx (out_sub hscrOut (by decide +kernel) le_rfl)).trans
      (f1 x hx (out_sub hscrOut le_rfl (by decide +kernel))))

private theorem copyHiIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {hiAddr : ℕ} {hi : List E2}
    (hhiA : regs ≤ hiAddr ∧ hiAddr + 12 ≤ XGB.colBD 0)
    (hsz : XGB.colBD 0 + XGB.strD 0 + 65542 ≤ s.M.size)
    (hHiV : ∀ k < 6, rdE2 s.M (hiAddr + 2 * k) = hi.getD k 0) :
    let t := semXIR I (copyHiIR hiAddr) s
    (∀ k < 6, rdK t.M (XGB.colBD 0 + 65536 + k) = (hi.getD k 0).re) ∧
    (∀ k < 6, rdK t.M (XGB.colBD 0 + XGB.strD 0 + 65536 + k) = (hi.getD k 0).im) ∧
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < XGB.colBD 0 + 65536 ∨ XGB.colBD 0 + 65542 ≤ x) →
      (x < XGB.colBD 0 + XGB.strD 0 + 65536 ∨ XGB.colBD 0 + XGB.strD 0 + 65542 ≤ x) →
      rd t.M x = rd s.M x := by
  dsimp only
  have ho : (semXIR I (copyHiIR hiAddr) s).o = s.o := sem_oF I _ s (by
    change hasOutF (copyHiIR 0) = false
    exact stepHFullGlueIR_static.2.2.2.2.2.1)
  have hcol0_ge : regs ≤ XGB.colBD 0 + 65536 := by decide +kernel
  have hcol1_ge : regs ≤ XGB.colBD 0 + XGB.strD 0 + 65536 := by decide +kernel
  have hcol0_lt64 : XGB.colBD 0 + 65536 + 6 < 2 ^ 64 := by decide +kernel
  have hcol1_lt64 : XGB.colBD 0 + XGB.strD 0 + 65536 + 6 < 2 ^ 64 := by decide +kernel
  have hcol0_sz : XGB.colBD 0 + 65536 + 6 ≤ s.M.size := le_trans (by decide +kernel) hsz
  have hhi_lt64 : hiAddr + 12 < 2 ^ 64 := lt_of_le_of_lt hhiA.2 (by decide +kernel)
  have hhi1_lt64 : hiAddr + 1 + 12 < 2 ^ 64 := lt_of_le_of_lt (Nat.add_le_add_right hhiA.2 1) (by decide +kernel)
  have hcol0_c1 : XGB.colBD 0 + 65542 ≤ XGB.colBD 0 + XGB.strD 0 + 65536 := by decide +kernel
  have hhi_c1 : hiAddr + 1 + 12 ≤ XGB.colBD 0 + XGB.strD 0 + 65536 :=
    le_trans (show hiAddr + 1 + 12 ≤ XGB.colBD 0 + 1 by clear * - hhiA; omega) (by decide +kernel)
  rw [copyHiIR, semXIR_seq] at ho ⊢
  obtain ⟨c1, f1, m1⟩ := mcpIR_sem (n := 6) (src := hiAddr) (str := 2) (dst := XGB.colBD 0 + 65536) I s hM
    (by decide +kernel) (by clear * - hhi_lt64; omega) (by decide +kernel) hcol0_ge
    hcol0_lt64 hcol0_sz
    (fun j hj => Or.inl (lt_of_lt_of_le (show hiAddr + 2 * j < hiAddr + 12 by clear * - hj; omega)
      (le_trans hhiA.2 (Nat.le_add_right _ _))))
    (fun j _ => le_trans hhiA.1 (Nat.le_add_right _ _))
  have z1 : (semXIR I (mcpIR 6 hiAddr 2 (XGB.colBD 0 + 65536)) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (mcpIR 6 hiAddr 2 (XGB.colBD 0 + 65536)) s = s1 at c1 f1 m1 z1 ho ⊢
  obtain ⟨c2, f2, m2⟩ := mcpIR_sem (n := 6) (src := hiAddr + 1) (str := 2) (dst := XGB.colBD 0 + XGB.strD 0 + 65536) I s1 m1
    (by decide +kernel) (by clear * - hhi1_lt64; omega) (by decide +kernel) hcol1_ge
    hcol1_lt64 (by rw [z1]; exact hsz)
    (fun j hj => Or.inl (lt_of_lt_of_le (show hiAddr + 1 + 2 * j < hiAddr + 1 + 12 by clear * - hj; omega) hhi_c1))
    (fun j _ => le_trans hhiA.1 (by omega))
  refine ⟨fun k hk => ?_, fun k hk => ?_, m2, ho, (size_sem ..).trans z1,
    fun x hx h1 h2 => (f2 x hx h2).trans (f1 x hx h1)⟩
  · have hlt : XGB.colBD 0 + 65536 + k < XGB.colBD 0 + XGB.strD 0 + 65536 :=
      lt_of_lt_of_le (show XGB.colBD 0 + 65536 + k < XGB.colBD 0 + 65542 by clear * - hk; omega) hcol0_c1
    rw [rdK_eq (f2 _ (le_trans hcol0_ge (Nat.le_add_right _ _)) (Or.inl hlt)), rdK_eq (c1 k hk)]
    exact congrArg QuadraticAlgebra.re (hHiV k hk)
  · have hlt : hiAddr + 2 * k + 1 < XGB.colBD 0 + 65536 :=
      lt_of_lt_of_le (show hiAddr + 2 * k + 1 < hiAddr + 12 by clear * - hk; omega)
        (le_trans hhiA.2 (Nat.le_add_right _ _))
    rw [rdK_eq (c2 k hk), show hiAddr + 1 + 2 * k = hiAddr + 2 * k + 1 by omega,
      rdK_eq (f1 _ (le_trans hhiA.1 (by omega)) (Or.inl hlt))]
    exact congrArg QuadraticAlgebra.im (hHiV k hk)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- **Complete end-to-end semantics of `stepHFullGlueIR`**: decodes `(cRe, cIm)` on `V = f6 - hiEval hi` into
`colBD 0 + 0..65535` and `colBD 0 + strD 0 + 0..65535`, places `hi[0..5]` at `65536..65541`, and restores
`bfD 0 6` bit-exactly to `f6` (zero net change outside `[hTb, fdEnd hBFD 25)` and the two level-0 columns). -/
theorem stepHFullGlueIR_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {zetaAddr zAddr hiAddr : ℕ} {Gcols : ℕ → ℕ → BF64} {ζ : E2} {Z : ℕ → E2} {hi : List E2}
    {f6 : ℕ → E2} {psiP : ℕ → Polynomial BF64} {cRe cIm : Fin 65536 → BF64}
    (hsz : fdEnd hBFD 25 ≤ s.M.size)
    (hzeta : regs ≤ zetaAddr ∧ zetaAddr + 2 ≤ XGB.bfD 0 6)
    (hzA : regs ≤ zAddr ∧ zAddr + 38 ≤ XGB.bfD 0 6)
    (hhiA : regs ≤ hiAddr ∧ hiAddr + 12 ≤ XGB.bfD 0 6)
    (hGcols : ∀ q < 64, ∀ c < 546, rdK s.M (XGB.colBD 2 + q * XGB.strD 2 + c) = Gcols q c)
    (hZetaVal : rdE2 s.M zetaAddr = ζ)
    (hZVals : ∀ l < 19, rdE2 s.M (zAddr + 2 * l) = Z l)
    (hHiVals : ∀ k < 6, rdE2 s.M (hiAddr + 2 * k) = hi.getD k 0)
    (hf6 : ∀ p < 2 ^ 25, rdE2 s.M (XGB.bfD 0 6 + 2 * p) = f6 p)
    (hPsiDeg : ∀ a < 4, (psiP a).degree < (8192 : ℕ))
    (hPsiPt : ∀ a < 4, ∀ j < 8192, (psiP a).eval (point j) =
      psiPointFormula ζ a ((novelX point 1024).eval (point j)) (encN point (fun l : Fin 19 => maskCoeff Z a l.val) j))
    (hPassCard : 1563868 ≤ ((Finset.range (2 ^ 25)).filter fun p =>
      (∑ a ∈ Finset.range 4, (psiP a).eval (point p) * coordE2 (f6 p + hiEval hi p) a) =
        encN point (unpackGVec Gcols) p).card)
    (hErr : ((((List.range (2 ^ 25)).filter fun p => decide (
        (∑ a ∈ Finset.range 4, (psiP a).eval (point p) * coordE2 (f6 p + hiEval hi p) a) =
          encN point (unpackGVec Gcols) p)).take 1563868).toFinset.filter fun j =>
        (f6 j + hiEval hi j).re ≠ encN point cRe j ∨
        (f6 j + hiEval hi j).im ≠ encN point cIm j).card ≤ 18) :
    let t := semXIR I (stepHFullGlueIR zetaAddr zAddr hiAddr) s
    (∀ x < 65542, rdK t.M (XGB.colBD 0 + x) = if hx : x < 65536 then cRe ⟨x, hx⟩ else (hi.getD (x - 65536) 0).re) ∧
    (∀ x < 65542, rdK t.M (XGB.colBD 0 + XGB.strD 0 + x) = if hx : x < 65536 then cIm ⟨x, hx⟩ else (hi.getD (x - 65536) 0).im) ∧
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < hTb ∨ fdEnd hBFD 25 ≤ x) →
      (x < XGB.colBD 0 ∨ XGB.colBD 0 + 65542 ≤ x) →
      (x < XGB.colBD 0 + XGB.strD 0 ∨ XGB.colBD 0 + XGB.strD 0 + 65542 ≤ x) →
      rd t.M x = rd s.M x := by
  dsimp only
  have hE2 := @rdE2_eq_of_rd
  have hreg_bf : regs ≤ XGB.bfD 0 6 := by decide +kernel
  have hreg_tb : regs ≤ hTb := by decide +kernel
  have hreg_c0 : regs ≤ XGB.colBD 0 := by decide +kernel
  have hreg_c1 : regs ≤ XGB.colBD 0 + XGB.strD 0 := by decide +kernel
  have hreg_g : regs ≤ hG := by decide +kernel
  have hpsi_rng : ∀ a < 4, regs ≤ hPsi a ∧ XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hPsi a ∧ hPsi a + 2 ^ 25 ≤ hERe := fun a ha => by
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [stepHFullGlueIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- 1. unpackGIR
  have h1 := unpackGIR_sem I s hM Gcols
    (le_trans (by decide +kernel) hsz) hGcols
  generalize semXIR I unpackGIR s = s1 at h1 ⊢
  obtain ⟨uG, uTb, m1, o1, z1, f1⟩ := h1
  -- 2. prepProjIR
  have h2 := prepProjIR_sem I s1 m1 ζ Z
    (by rw [z1]; exact le_trans (by decide +kernel) hsz)
    ⟨hzeta.1, lt_of_lt_of_le (show zetaAddr + 1 < XGB.bfD 0 6 by clear * - hzeta; omega) (by decide +kernel : XGB.bfD 0 6 ≤ 2 ^ 64), Or.inl (lt_of_lt_of_le (show zetaAddr + 1 < XGB.bfD 0 6 by clear * - hzeta; omega) (by decide +kernel : XGB.bfD 0 6 ≤ hZ))⟩
    ⟨hzA.1, lt_of_le_of_lt hzA.2 (by decide +kernel : XGB.bfD 0 6 < 2 ^ 64), Or.inl (le_trans hzA.2 (by decide +kernel : XGB.bfD 0 6 ≤ hZ))⟩
    ((hE2 (f1 _ hzeta.1 (Or.inl (lt_of_lt_of_le (show zetaAddr < zetaAddr + 2 by omega) (le_trans hzeta.2 (by decide +kernel))))
                        (Or.inl (lt_of_lt_of_le (show zetaAddr < zetaAddr + 2 by omega) (le_trans hzeta.2 (by decide +kernel)))))
          (f1 _ (le_trans hzeta.1 (Nat.le_add_right _ _))
                        (Or.inl (lt_of_lt_of_le (show zetaAddr + 1 < zetaAddr + 2 by omega) (le_trans hzeta.2 (by decide +kernel))))
                        (Or.inl (lt_of_lt_of_le (show zetaAddr + 1 < zetaAddr + 2 by omega) (le_trans hzeta.2 (by decide +kernel)))))).trans hZetaVal)
    (fun l hl => (hE2 (f1 _ (le_trans hzA.1 (Nat.le_add_right _ _))
                          (Or.inl (lt_of_lt_of_le (show zAddr + 2 * l < zAddr + 38 by omega) (le_trans hzA.2 (by decide +kernel))))
                          (Or.inl (lt_of_lt_of_le (show zAddr + 2 * l < zAddr + 38 by omega) (le_trans hzA.2 (by decide +kernel)))))
                      (f1 _ (le_add2 hzA.1)
                          (Or.inl (lt_of_lt_of_le (show zAddr + 2 * l + 1 < zAddr + 38 by omega) (le_trans hzA.2 (by decide +kernel))))
                          (Or.inl (lt_of_lt_of_le (show zAddr + 2 * l + 1 < zAddr + 38 by omega) (le_trans hzA.2 (by decide +kernel)))))).trans (hZVals l hl))
  generalize semXIR I (prepProjIR zetaAddr zAddr) s1 = s2 at h2 ⊢
  obtain ⟨pOrb, _, pW, pMask, m2, o2, z2, f2⟩ := h2
  have z2' := z2.trans z1; have o2' := o2.trans o1
  have tb2 : ∀ v < 26, ∀ i < 26, rdK s2.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0 := fun v hv i hi =>
    (rdK_eq (f2 _ (le_add2 hreg_tb)
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel))))).trans (uTb v hv i hi)
  -- 3. evalPsiIR
  have h3 := evalPsiIR_sem I s2 m2
    (by rw [z2']; exact le_trans (by decide +kernel) hsz) tb2 pOrb pW pMask
  generalize semXIR I evalPsiIR s2 = s3 at h3 ⊢
  obtain ⟨ePsi, m3, o3, z3, f3⟩ := h3
  have z3' := z3.trans z2'; have o3' := o3.trans o2'
  have fr3 : ∀ x, regs ≤ x → (x < hTb ∨ fdEnd hBFD 25 ≤ x) → rd s3.M x = rd s.M x := fun x hx hout =>
    (f3 x hx (out_sub hout (by decide +kernel) (by decide +kernel))
      (out_sub hout (by decide +kernel) (by decide +kernel))
      (out_sub hout (by decide +kernel) (by decide +kernel))).trans
    ((f2 x hx (out_sub hout (by decide +kernel) (by decide +kernel))).trans
      (f1 x hx (out_sub hout le_rfl (by decide +kernel))
        (out_sub hout (by decide +kernel) (by decide +kernel))))
  have tb3 : ∀ v < 26, ∀ i < 26, rdK s3.M (hTb + 26 * v + i) = (wRow point 26 v).getD i 0 := fun v hv i hi =>
    (rdK_eq (f3 _ (le_add2 hreg_tb)
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel))))).trans (tb2 v hv i hi)
  -- 4. first xorHighIR: bfD 0 6 becomes V := fun p => f6 p + hiEval hi p
  let V : ℕ → E2 := fun p => f6 p + hiEval hi p
  have h4 := xorHighIR_sem I s3 m3 hhiA (by rw [z3']; exact le_trans (by decide +kernel) hsz) tb3
    (fun k hk => (hE2 (fr3 _ (le_trans hhiA.1 (Nat.le_add_right _ _))
                          (Or.inl (lt_of_lt_of_le (show hiAddr + 2 * k < hiAddr + 12 by omega) (le_trans hhiA.2 (by decide +kernel)))))
                      (fr3 _ (le_add2 hhiA.1)
                          (Or.inl (lt_of_lt_of_le (show hiAddr + 2 * k + 1 < hiAddr + 12 by omega) (le_trans hhiA.2 (by decide +kernel)))))).trans (hHiVals k hk))
    (fun p hp => (hE2 (fr3 _ (le_trans hreg_bf (Nat.le_add_right _ _))
                          (Or.inl (lt_of_lt_of_le (show XGB.bfD 0 6 + 2 * p < XGB.bfD 0 6 + 2 * 2 ^ 25 by omega) (by decide +kernel))))
                      (fr3 _ (le_add2 hreg_bf)
                          (Or.inl (lt_of_lt_of_le (show XGB.bfD 0 6 + 2 * p + 1 < XGB.bfD 0 6 + 2 * 2 ^ 25 by omega) (by decide +kernel))))).trans (hf6 p hp))
  generalize semXIR I (xorHighIR hiAddr) s3 = s4 at h4 ⊢
  obtain ⟨xV4, m4, o4, z4, f4⟩ := h4
  have z4' := z4.trans z3'; have o4' := o4.trans o3'
  -- 5. scanPassIR
  have h5 := scanPassIR_sem
    (V := V) (psiVal := fun a p => (psiP a).eval (point p)) (gVal := encN point (unpackGVec Gcols))
    I s4 m4 (by rw [z4']; exact le_trans (by decide +kernel) hsz) xV4
    (fun a ha p hp => by
      obtain ⟨hpa_reg, hpa_bf, hpa_ere⟩ := hpsi_rng a ha
      exact (rdK_eq (f4 _ (le_trans hpa_reg (Nat.le_add_right _ _))
        (Or.inr (le_trans hpa_bf (Nat.le_add_right _ _)))
        (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hp _) hpa_ere)))).trans
        (ePsi a ha (psiP a) (hPsiDeg a ha) (hPsiPt a ha) p hp))
    (fun p hp => (rdK_eq ((f4 _ (le_trans hreg_g (Nat.le_add_right _ _))
      (Or.inr (le_add1 (by decide +kernel : XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hG)))
      (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hp hG) (by decide +kernel : hG + 2 ^ 25 ≤ hERe)))).trans
      ((f3 _ (le_add1 hreg_g)
        (Or.inr (le_add1 (by decide +kernel : hSg + 8192 ≤ hG)))
        (Or.inr (le_add1 (by decide +kernel : hTmp + 8192 ≤ hG)))
        (Or.inr (le_add1 (by decide +kernel : hPsi 3 + 2 ^ 25 ≤ hG)))).trans
        (f2 _ (le_add1 hreg_g)
          (Or.inr (le_add1 (by decide +kernel : hZ + 136 ≤ hG))))))).trans (uG p hp))
  generalize semXIR I scanPassIR s4 = s5 at h5 ⊢
  obtain ⟨sNd, sMem, sLen, m5, o5, z5, f5⟩ := h5
  have z5' := z5.trans z4'; have o5' := o5.trans o4'
  obtain ⟨hSlen, hSrd⟩ := sLen hPassCard
  -- 6. pigeonFD1IR
  let S := ((List.range (2 ^ 25)).filter fun p => decide (
    (∑ a ∈ Finset.range 4, (psiP a).eval (point p) * coordE2 (V p) a) = encN point (unpackGVec Gcols) p)).take 1563868
  have h6 := pigeonFD1IR_sem (S := S) (V := V) (cRe := cRe) (cIm := cIm)
    I s5 m5 (by rw [z5']; exact hsz)
    (fun v hv i hi => (rdK_eq ((f5 _ (le_add2 hreg_tb)
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel)))).trans
      (f4 _ (le_add2 hreg_tb)
        (Or.inr (le_add2 (by decide +kernel : XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hTb)))
        (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel)))))).trans (tb3 v hv i hi))
    (fun j hj => (hE2 (f5 _ (le_trans hreg_bf (Nat.le_add_right _ _))
                          (Or.inl (lt_of_lt_of_le (show XGB.bfD 0 6 + 2 * j < XGB.bfD 0 6 + 2 * 2 ^ 25 by omega) (by decide +kernel))))
                      (f5 _ (le_add2 hreg_bf)
                          (Or.inl (lt_of_lt_of_le (show XGB.bfD 0 6 + 2 * j + 1 < XGB.bfD 0 6 + 2 * 2 ^ 25 by omega) (by decide +kernel))))).trans (xV4 j hj))
    hSrd sNd hSlen (fun j hj => (sMem j hj).1)
    ((List.take_of_length_le hSlen.le).symm ▸ hErr)
  generalize semXIR I pigeonFD1IR s5 = s6 at h6 ⊢
  obtain ⟨pRe, pIm, m6, o6, z6, f6m⟩ := h6
  have z6' := z6.trans z5'; have o6' := o6.trans o5'
  have fr6_low : ∀ x, regs ≤ x → x < XGB.bfD 0 6 → rd s6.M x = rd s.M x := fun x hx hlt =>
    (f6m x hx (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))).trans
    ((f5 x hx (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))).trans
      ((f4 x hx (Or.inl hlt) (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))).trans
        (fr3 x hx (Or.inl (lt_of_lt_of_le hlt (by decide +kernel))))))
  -- 7. second xorHighIR: restores bfD 0 6 bit-exactly to f6!
  have h7 := xorHighIR_sem (V := V) I s6 m6 hhiA (by rw [z6']; exact le_trans (by decide +kernel) hsz)
    (fun v hv i hi => (rdK_eq ((f6m _ (le_add2 hreg_tb)
      (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel)))
      (Or.inr (le_add2 (by decide +kernel : XGB.colBD 0 + 65542 ≤ hTb)))
      (Or.inr (le_add2 (by decide +kernel : XGB.colBD 0 + XGB.strD 0 + 65542 ≤ hTb)))).trans
      ((f5 _ (le_add2 hreg_tb)
        (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel)))).trans
      (f4 _ (le_add2 hreg_tb)
        (Or.inr (le_add2 (by decide +kernel : XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ hTb)))
        (Or.inl (lt_of_lt_of_le (show hTb + 26 * v + i < hTb + 26 * 26 by omega) (by decide +kernel))))))).trans (tb3 v hv i hi))
    (fun k hk => (hE2 (fr6_low _ (le_trans hhiA.1 (Nat.le_add_right _ _)) (lt_of_lt_of_le (show hiAddr + 2 * k < hiAddr + 12 by omega) hhiA.2))
                      (fr6_low _ (le_add2 hhiA.1) (lt_of_lt_of_le (show hiAddr + 2 * k + 1 < hiAddr + 12 by omega) hhiA.2))).trans (hHiVals k hk))
    (fun j hj =>
      have h0 : XGB.bfD 0 6 + 2 * j < XGB.bfD 0 6 + 2 * 2 ^ 25 := by omega
      have h1 : XGB.bfD 0 6 + 2 * j + 1 < XGB.bfD 0 6 + 2 * 2 ^ 25 := by omega
      (hE2 ((f6m _ (le_trans hreg_bf (Nat.le_add_right _ _))
              (Or.inl (lt_of_lt_of_le h0 (by decide +kernel)))
              (Or.inl (lt_of_lt_of_le h0 (by decide +kernel)))
              (Or.inl (lt_of_lt_of_le h0 (by decide +kernel)))).trans
            (f5 _ (le_trans hreg_bf (Nat.le_add_right _ _)) (Or.inl (lt_of_lt_of_le h0 (by decide +kernel)))))
           ((f6m _ (le_add2 hreg_bf)
              (Or.inl (lt_of_lt_of_le h1 (by decide +kernel)))
              (Or.inl (lt_of_lt_of_le h1 (by decide +kernel)))
              (Or.inl (lt_of_lt_of_le h1 (by decide +kernel)))).trans
            (f5 _ (le_add2 hreg_bf) (Or.inl (lt_of_lt_of_le h1 (by decide +kernel)))))).trans (xV4 j hj))
  generalize semXIR I (xorHighIR hiAddr) s6 = s7 at h7 ⊢
  obtain ⟨xV7, m7, o7, z7, f7⟩ := h7
  have z7' := z7.trans z6'; have o7' := o7.trans o6'
  -- 8. copyHiIR: writes hi[0..5] into colBD 0 + 65536..65541 and colBD 0 + strD 0 + 65536..65541
  have h8 := copyHiIR_sem (hi := hi) I s7 m7
    ⟨hhiA.1, le_trans hhiA.2 (by decide +kernel)⟩
    (by rw [z7']; exact le_trans (by decide +kernel) hsz)
    (fun k hk =>
      have hk0 : hiAddr + 2 * k < XGB.bfD 0 6 := lt_of_lt_of_le (show hiAddr + 2 * k < hiAddr + 12 by omega) hhiA.2
      have hk1 : hiAddr + 2 * k + 1 < XGB.bfD 0 6 := lt_of_lt_of_le (show hiAddr + 2 * k + 1 < hiAddr + 12 by omega) hhiA.2
      (hE2 ((f7 _ (le_trans hhiA.1 (Nat.le_add_right _ _)) (Or.inl hk0) (Or.inl (lt_of_lt_of_le hk0 (by decide +kernel)))).trans
            (fr6_low _ (le_trans hhiA.1 (Nat.le_add_right _ _)) hk0))
           ((f7 _ (le_add2 hhiA.1) (Or.inl hk1) (Or.inl (lt_of_lt_of_le hk1 (by decide +kernel)))).trans
            (fr6_low _ (le_add2 hhiA.1) hk1))).trans (hHiVals k hk))
  generalize semXIR I (copyHiIR hiAddr) s7 = s8 at h8 ⊢
  obtain ⟨cRe8, cIm8, m8, o8, z8, f8⟩ := h8
  refine ⟨fun x hx => ?_, fun x hx => ?_, m8, o8.trans o7', z8.trans z7', fun x hx hTbOut hC0Out hC1Out => ?_⟩
  · by_cases hlt : x < 65536
    · rw [dite_eq_left hlt,
        rdK_eq (f8 _ (le_trans hreg_c0 (Nat.le_add_right _ _))
          (Or.inl (Nat.add_lt_add_left hlt _))
          (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hlt _) (by decide +kernel)))),
        rdK_eq (f7 _ (le_trans hreg_c0 (Nat.le_add_right _ _))
          (Or.inr (le_add1 (by decide +kernel)))
          (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by decide +kernel)))),
        pRe x hx, dite_eq_left hlt]
    · rw [dite_eq_right hlt, show XGB.colBD 0 + x = XGB.colBD 0 + 65536 + (x - 65536) by omega]
      exact cRe8 (x - 65536) (by omega)
  · by_cases hlt : x < 65536
    · rw [dite_eq_left hlt,
        rdK_eq (f8 _ (le_trans hreg_c1 (Nat.le_add_right _ _))
          (Or.inr (le_add1 (by decide +kernel : XGB.colBD 0 + 65542 ≤ XGB.colBD 0 + XGB.strD 0)))
          (Or.inl (Nat.add_lt_add_left hlt _))),
        rdK_eq (f7 _ (le_trans hreg_c1 (Nat.le_add_right _ _))
          (Or.inr (le_add1 (by decide +kernel)))
          (Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by decide +kernel)))),
        pIm x hx, dite_eq_left hlt]
    · rw [dite_eq_right hlt, show XGB.colBD 0 + XGB.strD 0 + x = XGB.colBD 0 + XGB.strD 0 + 65536 + (x - 65536) by omega]
      exact cIm8 (x - 65536) (by omega)
  · by_cases hbf : XGB.bfD 0 6 ≤ x ∧ x < XGB.bfD 0 6 + 2 * 2 ^ 25
    · have hp : (x - XGB.bfD 0 6) / 2 < 2 ^ 25 := by clear * - hbf; omega
      have hrest : rdE2 s7.M (XGB.bfD 0 6 + 2 * ((x - XGB.bfD 0 6) / 2)) =
          rdE2 s.M (XGB.bfD 0 6 + 2 * ((x - XGB.bfD 0 6) / 2)) := by
        rw [xV7 _ hp, hf6 _ hp]
        show (f6 _ + hiEval hi _) + hiEval hi _ = f6 _
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [f8 x hx (Or.inl (lt_of_lt_of_le hbf.2 (by decide +kernel))) (Or.inl (lt_of_lt_of_le hbf.2 (by decide +kernel)))]
      by_cases hev : (x - XGB.bfD 0 6) % 2 = 0
      · have heq : x = XGB.bfD 0 6 + 2 * ((x - XGB.bfD 0 6) / 2) := by clear * - hbf hev; omega
        rw [heq]; exact rd_eq_of_rdK_eq (congrArg QuadraticAlgebra.re hrest)
      · have heq : x = XGB.bfD 0 6 + 2 * ((x - XGB.bfD 0 6) / 2) + 1 := by clear * - hbf hev; omega
        rw [heq]; exact rd_eq_of_rdK_eq (congrArg QuadraticAlgebra.im hrest)
    · have hbfOut : x < XGB.bfD 0 6 ∨ XGB.bfD 0 6 + 2 * 2 ^ 25 ≤ x := by clear * - hbf; omega
      exact (f8 x hx (out_sub hC0Out (Nat.le_add_right _ _) le_rfl) (out_sub hC1Out (Nat.le_add_right _ _) le_rfl)).trans
        ((f7 x hx hbfOut (out_sub hTbOut (by decide +kernel) (by decide +kernel))).trans
          ((f6m x hx (out_sub hTbOut (by decide +kernel) le_rfl) hC0Out hC1Out).trans
            ((f5 x hx (out_sub hTbOut (by decide +kernel) (by decide +kernel))).trans
              ((f4 x hx hbfOut (out_sub hTbOut (by decide +kernel) (by decide +kernel))).trans
                (fr3 x hx hTbOut)))))

end Lvm6.StepH.IR
