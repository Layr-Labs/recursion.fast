import FullMerkleLog
import TruncatedDigest

-- TruncatedMerkleCollision.lean
section
set_option autoImplicit false
set_option maxRecDepth 1500
namespace Multiproof.TruncatedMerkle
open RecursionFast
open Lvm.FS (win)
open scoped NNReal
noncomputable def satisfying {A:Type} [Fintype A] (p:A→Prop):Finset A :=
  @Finset.filter A p (fun a => Classical.propDecidable (p a)) Finset.univ
@[simp] theorem mem_satisfying {A:Type} [Fintype A] (p:A→Prop) (a:A) :
    a∈satisfying p↔p a:=by
  simp [satisfying]
open Classical in
theorem card_fiber_le {A B C:Type} [Fintype A] [Fintype C]
    (project:A→B) (tail:A→C) (target:B)
    (full : ∀ a b,project a=project b→tail a=tail b→a=b) :
    (satisfying fun a => project a=target).card≤Fintype.card C:=by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn tail (fun _ _ => Finset.mem_univ _)
  intro a ha b hb h
  exact full a b ((mem_satisfying _ _ |>.mp ha).trans (mem_satisfying _ _ |>.mp hb).symm) h
theorem card_trailing_bits:Fintype.card (Fin (2 ^ trimBits))=2 ^ trimBits:=by
  simp
attribute [local irreducible] Finset.univ
open Classical in
theorem card_trim_fiber (target:Digest) :
    (satisfying fun a:Digest => trimDigest a=target).card≤2 ^ trimBits:=by
  exact (card_fiber_le (A:=Digest) (B:=Digest) (C:=Fin (2 ^ trimBits))
    trimDigest trailingBits target (fun _ _ => restore_injective)).trans card_trailing_bits.le
open Classical in
theorem card_project_fiber (q:ByteArray) (target:Digest) :
    (satisfying fun a:Digest => projectAnswer q a=target).card≤2 ^ trimBits :=
  card_trim_fiber target
open Classical in
noncomputable def referenced (q:ByteArray):Finset Digest :=
  if q.size=64 then {trimDigest (win q 0),trimDigest (win q 32)} else ∅
theorem card_referenced (q:ByteArray):(referenced q).card≤2:=by
  classical
  unfold referenced
  split
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp
open Classical in
noncomputable def exposed (L:Log) (q:ByteArray):Finset Digest :=
  ((L.map fun e => projectAnswer e.1 e.2).toFinset ∪
    L.toFinset.biUnion fun e => referenced e.1)∪referenced q
theorem card_exposed (L:Log) (q:ByteArray) :
    (exposed L q).card≤L.length + (L.length + 1) * 2:=by
  classical
  have ans:((L.map fun e => projectAnswer e.1 e.2).toFinset).card≤L.length :=
    (List.toFinset_card_le _).trans (by simp)
  have refs:(L.toFinset.biUnion fun e => referenced e.1).card≤L.length * 2 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_referenced e.1).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have union:=Finset.card_union_le ((L.map fun e => projectAnswer e.1 e.2).toFinset)
    (L.toFinset.biUnion fun e => referenced e.1)
  have final:=Finset.card_union_le
    ((L.map fun e => projectAnswer e.1 e.2).toFinset∪L.toFinset.biUnion fun e => referenced e.1)
    (referenced q)
  unfold exposed
  have own:=card_referenced q
  omega
open Classical in
theorem card_filter_mem_le {A B:Type} [Fintype A] (project:A→B)
    (values:Finset B) (k:Nat)
    (arity : ∀ b,(satisfying fun a => project a=b).card≤k) :
    (satisfying fun a => project a∈values).card≤values.card * k:=by
  let hits:=values.biUnion (fun v => satisfying fun a => project a=v)
  have incl:(satisfying fun a => project a∈values) ⊆ hits:=by
    intro a ha
    apply Finset.mem_biUnion.mpr
    have h:project a∈values:=(mem_satisfying (fun x:A => project x∈values) a).mp ha
    exact ⟨project a,h,by simp⟩
  exact (Finset.card_le_card incl).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => arity v)
def projCount:Nat:=3 * 2 ^ (120 + trimBits)
theorem projCount_eq:projCount=3 * 2 ^ 124:=by norm_num [projCount,trimBits]
open Classical in
theorem card_projected_exposures (L:Log) (q:ByteArray) (hlen:L.length < logCap) :
    (satisfying fun a:Digest => projectAnswer q a∈exposed L q).card≤projCount:=by
  have cap:(exposed L q).card≤3 * 2 ^ 120:=by
    have:=card_exposed L q
    unfold logCap at hlen
    omega
  calc
    _≤(exposed L q).card * 2 ^ trimBits :=
      card_filter_mem_le (A:=Digest) (B:=Digest) (projectAnswer q) (exposed L q)
        (2 ^ trimBits) (card_project_fiber q)
    _≤projCount:=by
      calc
        _≤(3 * 2 ^ 120) * 2 ^ trimBits:=Nat.mul_le_mul_right _ cap
        _=_:=by rw [projCount,Nat.pow_add]; ring
end Multiproof.TruncatedMerkle
end

-- TruncatedMerkleBad.lean
section
set_option autoImplicit false
set_option maxRecDepth 1500
attribute [local irreducible] Finset.univ
namespace Multiproof.TruncatedMerkle
open RecursionFast
open scoped NNReal
def ChildHit (L:Log):Prop :=
  ∃ i j:Nat,∃ (hij:i≤j) (hj:j < L.length),
    logicalAnswer L[j]∈referenced (L[i]'(by omega)).1
def ProjectedBad (L:Log):Prop := ¬ (L.map logicalAnswer).Nodup∨ChildHit L
def Bad (L:Log):Prop:=Lvm.FS.FullBad L∨ProjectedBad L
theorem not_projectedBad_nil : ¬ ProjectedBad []:=by
  rintro (h | ⟨i,j,hij,hj,_⟩)
  · exact h List.nodup_nil
  · simp at hj
theorem not_bad_nil : ¬ Bad []:=fun h =>
  h.elim Lvm.FS.not_fullBad_nil not_projectedBad_nil
theorem not_projectedBad_of_append {L suffix:Log} (h : ¬ ProjectedBad (L ++ suffix)) :
    ¬ ProjectedBad L:=by
  rintro (dup | ⟨i,j,hij,hj,hit⟩)
  · apply h
    left
    rw [List.map_append]
    exact fun nd => dup nd.of_append_left
  · have hi:i < L.length:=hij.trans_lt hj
    apply h
    right
    refine ⟨i,j,hij,by simp only [List.length_append]; omega,?_⟩
    rwa [List.getElem_append_left hj,List.getElem_append_left hi]
theorem not_bad_of_append {L suffix:Log} (h : ¬ Bad (L ++ suffix)) : ¬ Bad L :=
  fun pref => pref.elim
    (Lvm.FS.not_fullBad_of_append (fun full => h (Or.inl full)))
    (not_projectedBad_of_append (fun full => h (Or.inr full)))
open Classical in
theorem projectedBad_snoc_exposed {L:Log} {q:ByteArray} {a:Digest}
    (old : ¬ ProjectedBad L) (new:ProjectedBad (L ++ [(q,a)])) :
    projectAnswer q a∈exposed L q:=by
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
  · have len:(L ++ [(q,a)]).length=L.length + 1:=by simp
    by_cases oldAnswer:j < L.length
    · have hi:i < L.length:=hij.trans_lt oldAnswer
      apply (old (Or.inr ⟨i,j,hij,oldAnswer,?_⟩)).elim
      rwa [List.getElem_append_left oldAnswer,List.getElem_append_left hi] at hit
    · have last:j=L.length:=by omega
      subst j
      rw [List.getElem_concat_length rfl] at hit
      by_cases oldQuery:i < L.length
      · rw [List.getElem_append_left oldQuery] at hit
        left
        right
        exact Finset.mem_biUnion.mpr ⟨L[i],List.mem_toFinset.mpr (List.getElem_mem oldQuery),hit⟩
      · have last:i=L.length:=by omega
        subst i
        rw [List.getElem_concat_length rfl] at hit
        exact Or.inr hit
theorem card_added_bad {L:Log} {q:ByteArray} (old : ¬ ProjectedBad L) (hlen:L.length < logCap) :
    (satisfying fun a:Digest => ProjectedBad (L ++ [(q,a)])).card≤projCount:=by
  refine (Finset.card_le_card ?_).trans (card_projected_exposures L q hlen)
  intro a h
  exact (mem_satisfying (fun b:Digest => projectAnswer q b∈exposed L q) a).mpr
    (projectedBad_snoc_exposed old ((mem_satisfying (fun b:Digest => ProjectedBad (L ++ [(q,b)])) a).mp h))
open Classical in
theorem card_declared_bad {L:Log} {q:ByteArray} (old : ¬ Bad L)
    (fresh:q∉L.map Prod.fst) (hlen:L.length < logCap) :
    (satisfying fun a:Digest => Bad (L ++ [(q,a)])).card≤Lvm.FS.fullBadCount + projCount:=by
  let regular:Finset Digest:=satisfying fun a => Lvm.FS.FullBad (L ++ [(q,a)])
  let extra:Finset Digest:=satisfying fun a => ProjectedBad (L ++ [(q,a)])
  have both:(satisfying fun a:Digest => Bad (L ++ [(q,a)]))=regular∪extra:=by
    ext a
    simp only [mem_satisfying,Finset.mem_union,regular,extra,Bad]
  have left:regular.card≤Lvm.FS.fullBadCount:=by
    change (Finset.univ.filter fun a:Digest => Lvm.FS.FullBad (L ++ [(q,a)])).card≤Lvm.FS.fullBadCount
    exact Lvm.FS.full_bad_step_frac (fun h => old (Or.inl h)) fresh hlen
  rw [both]
  exact (Finset.card_union_le regular extra).trans
    (Nat.add_le_add left (card_added_bad (fun h => old (Or.inr h)) hlen))
theorem ledger_slack :
    (25:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 133 + (0:ℝ≥0) +
      ((Lvm.FS.fullBadCount + projCount:Nat):ℝ≥0) / 2 ^ 256≤(2:ℝ≥0)⁻¹ ^ 128:=by
  rw [div_eq_mul_inv]
  norm_num [Lvm.FS.fullBadCount,projCount,trimBits,← NNReal.coe_le_coe]
end Multiproof.TruncatedMerkle
end
