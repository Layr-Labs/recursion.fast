import TruncatedMerkleCollision

set_option autoImplicit false
set_option maxRecDepth 1500
attribute [local irreducible] Finset.univ

namespace Multiproof.TruncatedMerkle

open RecursionFast
open scoped NNReal

/-- An interior answer hits a logical child value that was referenced
before or by the entry itself. -/
def ChildHit (L : Log) : Prop :=
  ∃ i j : Nat, ∃ (hij : i ≤ j) (hj : j < L.length),
    logicalAnswer L[j] ∈ referenced (L[i]'(by omega)).1

def ProjectedBad (L : Log) : Prop := ¬ (L.map logicalAnswer).Nodup ∨ ChildHit L

def Bad (L : Log) : Prop := Lvm.FS.FullBad L ∨ ProjectedBad L

theorem not_projectedBad_nil : ¬ ProjectedBad [] := by
  rintro (h | ⟨i,j,hij,hj,_⟩)
  · exact h List.nodup_nil
  · simp at hj

theorem not_bad_nil : ¬ Bad [] := fun h =>
  h.elim Lvm.FS.not_fullBad_nil not_projectedBad_nil

theorem not_projectedBad_of_append {L suffix : Log} (h : ¬ ProjectedBad (L ++ suffix)) :
    ¬ ProjectedBad L := by
  rintro (dup | ⟨i,j,hij,hj,hit⟩)
  · apply h
    left
    rw [List.map_append]
    exact fun nd => dup nd.of_append_left
  · have hi : i < L.length := hij.trans_lt hj
    apply h
    right
    refine ⟨i,j,hij,by simp only [List.length_append]; omega,?_⟩
    rwa [List.getElem_append_left hj,List.getElem_append_left hi]

theorem not_bad_of_append {L suffix : Log} (h : ¬ Bad (L ++ suffix)) : ¬ Bad L :=
  fun pref => pref.elim
    (Lvm.FS.not_fullBad_of_append (fun full => h (Or.inl full)))
    (not_projectedBad_of_append (fun full => h (Or.inr full)))

open Classical in
theorem projectedBad_snoc_exposed {L : Log} {q : ByteArray} {a : Digest}
    (old : ¬ ProjectedBad L) (new : ProjectedBad (L ++ [(q,a)])) :
    projectAnswer q a ∈ exposed L q := by
  unfold exposed
  simp only [Finset.mem_union]
  rcases new with dup | ⟨i,j,hij,hj,hit⟩
  · left
    left
    by_contra miss
    apply dup
    rw [List.map_append,List.nodup_append]
    refine ⟨Classical.byContradiction (fun h => old (Or.inl h)),by simp,?_⟩
    intro x hx y hy xy
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
    subst hy; subst xy
    exact miss (List.mem_toFinset.mpr hx)
  · have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
    by_cases oldAnswer : j < L.length
    · have hi : i < L.length := hij.trans_lt oldAnswer
      apply (old (Or.inr ⟨i,j,hij,oldAnswer,?_⟩)).elim
      rwa [List.getElem_append_left oldAnswer,List.getElem_append_left hi] at hit
    · have last : j = L.length := by omega
      subst j
      rw [List.getElem_concat_length rfl] at hit
      by_cases oldQuery : i < L.length
      · rw [List.getElem_append_left oldQuery] at hit
        left
        right
        exact Finset.mem_biUnion.mpr ⟨L[i],List.mem_toFinset.mpr (List.getElem_mem oldQuery),hit⟩
      · have last : i = L.length := by omega
        subst i
        rw [List.getElem_concat_length rfl] at hit
        exact Or.inr hit

theorem card_added_bad {L : Log} {q : ByteArray} (old : ¬ ProjectedBad L) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => ProjectedBad (L ++ [(q,a)])).card ≤ 3 * logCap * trimFiberCap := by
  refine (Finset.card_le_card ?_).trans (card_projected_exposures L q hlen)
  intro a h
  exact (mem_satisfying (fun b : Digest => projectAnswer q b ∈ exposed L q) a).mpr
    (projectedBad_snoc_exposed old ((mem_satisfying (fun b : Digest => ProjectedBad (L ++ [(q,b)])) a).mp h))

open Classical in
theorem card_declared_bad {L : Log} {q : ByteArray} (old : ¬ Bad L)
    (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => Bad (L ++ [(q,a)])).card ≤ Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap := by
  let regular : Finset Digest := satisfying fun a => Lvm.FS.FullBad (L ++ [(q,a)])
  let extra : Finset Digest := satisfying fun a => ProjectedBad (L ++ [(q,a)])
  have both : (satisfying fun a : Digest => Bad (L ++ [(q,a)])) = regular ∪ extra := by
    ext a
    simp only [mem_satisfying, Finset.mem_union, regular, extra, Bad]
  have left : regular.card ≤ Lvm.FS.fullBadCount := by
    change (Finset.univ.filter fun a : Digest => Lvm.FS.FullBad (L ++ [(q,a)])).card ≤ Lvm.FS.fullBadCount
    exact Lvm.FS.full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen
  rw [both]
  exact (Finset.card_union_le regular extra).trans
    (Nat.add_le_add left (card_added_bad (fun h => old (Or.inr h)) hlen))

theorem ledger_slack :
    (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 + (0 : ℝ≥0) +
      ((Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap : Nat) : ℝ≥0) / 2 ^ 256 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  have hlog : logCap ≤ 2 ^ Lvm6.Params17BS.logCapBits := by
    unfold logCap Lvm6.Params17BS.logCapBits; norm_num
  have hbound : Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap ≤
      19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * trimFiberCap := by
    unfold Lvm.FS.fullBadCount
    exact Nat.add_le_add (Nat.mul_le_mul_left 19 hlog) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlog))
  have hboundR : ((Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap : Nat) : ℝ≥0) ≤
      ((19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * trimFiberCap : Nat) : ℝ≥0) :=
    Nat.cast_le.mpr hbound
  calc (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 + (0 : ℝ≥0) +
        ((Lvm.FS.fullBadCount + 3 * logCap * trimFiberCap : Nat) : ℝ≥0) / 2 ^ 256
      ≤ (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 + (0 : ℝ≥0) +
        ((19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * trimFiberCap : Nat) : ℝ≥0) / 2 ^ 256 := by
          gcongr
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [div_eq_mul_inv]
          norm_num [trimFiberCap, Lvm6.Params17BS.logCapBits, ← NNReal.coe_le_coe]

end Multiproof.TruncatedMerkle
