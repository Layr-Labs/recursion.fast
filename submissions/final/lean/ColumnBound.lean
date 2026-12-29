import ColumnsGrid
import ColumnWitness
import ColumnCharges
import PackedBundle0320

namespace Lvm6.Balanced.Adaptive.DensePruning.Columns14Bound
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048
noncomputable section

abbrev Site := Fin 8388608
abbrev Candidate (bits : Nat) := Fin (2^bits + 1)

/-- More than 2^bits distinct tuples mark mAgree positions apiece in a
    common injective support. All choices may depend on the sampled word. -/
def Bad (bits mAgree : Nat) (x : Site → Word) : Prop :=
  ∃ m ≤ 6, ∃ P : Candidate bits ↪ Tup E2 m, ∃ W : Wd E2 8388608 m,
    ∃ D : Finset Site, ∃ marks : Candidate bits → Finset Site,
      Set.InjOn x ↑D ∧ ∀ t, DegLE 24837 (P t) ∧
        marks t ⊆ D ∧ (marks t).card = mAgree ∧
        ∀ i ∈ marks t, ∀ b, (P t b).eval (embed (x i)) = W b i

/-- The marked witness permits any sublist chosen after inspecting the
domain. All shared marks lie in the kernel of every lane vector. Different
pairs can use different lane vectors to separate their polynomials. -/
theorem Bad.shared {bits mAgree : Nat} {x : Site → Word} (h : Bad bits mAgree x) :
    ∃ D : Finset Site, ∃ raw : Candidate bits → Finset Site,
      Set.InjOn x ↑D ∧ (∀ t, raw t ⊆ D) ∧ (∀ t, (raw t).card = mAgree) ∧
      (∀ a b, a ≠ b → (raw a ∩ raw b).card ≤ 24837) ∧
      ∀ {A : Type} (e : A ↪ Candidate bits),
        ∃ U : RSSpace E2 A (24837 + 1), rsSeparate U ∧
          ∀ j a c, j ∈ raw (e a) → j ∈ raw (e c) →
            U ≤ LinearMap.ker (rsRow (24837 + 1) (embed (x j)) a c) := by
  obtain ⟨m,_,P,W,D,raw,inj,rows⟩ := h
  refine ⟨D,raw,inj,fun t => (rows t).2.1,fun t => (rows t).2.2.1,?_,?_⟩
  · intro t u ne
    refine tuple_overlap (fun i => embed (x i)) _ ?_
      (rows t).1 (rows u).1 (fun eq => ne (P.injective eq)) ?_
    · intro i hi j hj eq
      exact inj ((rows t).2.1 (mem_inter.mp hi).1) ((rows t).2.1 (mem_inter.mp hj).1)
        (embed.injective eq)
    · intro i hi b
      obtain ⟨ht,hu⟩ := mem_inter.mp hi
      exact ((rows t).2.2.2 i ht b).trans ((rows u).2.2.2 i hu b).symm
  intro A e
  let lane (b : Fin m → Bool) (a : A) : degreeLT E2 (24837+1) :=
    ⟨P (e a) b,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le ((rows (e a)).1 b)))⟩
  refine ⟨Submodule.span E2 (Set.range lane),?_,?_⟩
  · intro a c ne
    by_contra absent
    apply ne
    apply e.injective
    apply P.injective
    funext b
    have eq : lane b a = lane b c := of_not_not fun hne =>
      absent ⟨lane b,Submodule.subset_span (Set.mem_range_self b),hne⟩
    exact congrArg Subtype.val eq
  · intro j a c ha hc
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (P (e a) b).eval (embed (x j)) - (P (e c) b).eval (embed (x j)) = 0
    exact sub_eq_zero.mpr (((rows (e a)).2.2.2 j ha b).trans ((rows (e c)).2.2.2 j hc b).symm)

def wordEquiv : Word ≃ Fin (2^64) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
local instance wordFintype : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm

theorem filter_spec {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∀ x ∈ s.filter p, p x := fun _ hx => (mem_filter.mp hx).2


open DensePrefix.Columns14 in
private theorem charge (W N e r : Nat)
    (cover : Guess.Cover 8388608 (2^64) 24837 100068 N W
      (((e:ℝ)/1000000) * (24838 : ℕ)))
    (count : cover.count = r) (s : Finset (Site → Word)) :
    (s.filter fun x => Columns14.WidthWitness embed x W N e).card * 2^264 ≤
      r * Fintype.card (Site → Word) := by
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr wordEquiv).trans (Fintype.card_fin _)
  have ex : ∃ C : Guess.Cover (Fintype.card Site) (Fintype.card Word) 24837 100068 N W
      (((e:ℝ)/1000000) * (24838 : ℕ)), C.count = r := by
    rw [hw,show Fintype.card Site = 8388608 from Fintype.card_fin _]
    exact ⟨cover,count⟩
  obtain ⟨C,hC⟩ := ex
  rw [← hC]
  exact Guess.count_witnesses_exact embed C _ (fun _ hx => (mem_filter.mp hx).2)

/-- A single selection may land in any of the eight regimes. Their
actual counts sum to 176, so no independence or disjointness is needed. -/
theorem list_bound_exact :
    (univ.filter (Bad 65 100068)).card * 2^264 ≤ 176 * Fintype.card (Site → Word) := by
  suffices count : ∀ s : Finset (Site → Word), (∀ x ∈ s, Bad 65 100068 x) →
      s.card * 2^264 ≤ 176 * Fintype.card (Site → Word) from
    count _ (filter_spec univ (Bad 65 100068))
  intro s badAt
  have h0 := charge 34773 1585 81961 1 Guess.R10.certifiedCover (by rfl) s
  have h1 := charge 49676 8527 81961 1 Guess.R14.certifiedCover (by rfl) s
  have h2 := charge 64578 50736 81961 1 Guess.R20.certifiedCover (by rfl) s
  have h3 := charge 91900 188370 81961 8 Guess.R26.certifiedCover (by rfl) s
  have h4 := charge 149028 1672336 56694 11 Guess.R37.certifiedCover (by rfl) s
  have h5 := charge 203671 49316264 56694 26 Guess.R60.certifiedCover (by rfl) s
  have h6 := charge 558855 705932263 38783 64 Guess.R82.certifiedCover (by rfl) s
  have h7 := charge 8388608 19213876934932 35090 64 Guess.R225.certifiedCover (by rfl) s
  have total := Guess.join_charges s h0 (Guess.join_charges s h1
    (Guess.join_charges s h2 (Guess.join_charges s h3 (Guess.join_charges s h4
      (Guess.join_charges s h5 (Guess.join_charges s h6 h7))))))
  rw [show (1+(1+(1+(8+(11+(26+(64+64)))))) : Nat) = 176 by decide] at total
  refine (Nat.mul_le_mul_right (2^264) (card_le_card (s := s) ?_)).trans total
  intro x hx
  have bad := badAt x hx
  obtain ⟨D,raw,inj,sub,size,overlap,shared⟩ := bad.shared
  exact mem_filter.mpr ⟨hx, Columns14.width_witness_of_marks embed x D inj raw sub size
    (by
      intro i j h
      refine le_trans (card_le_card ?_) (overlap i j h)
      intro b hb
      simp only [mem_inter] at hb ⊢
      exact hb) (fun _ e => shared e) (Fintype.card_fin _) (Fintype.card_fin _)⟩

theorem list_bound_100068 :
    (univ.filter (Bad 65 100068)).card * 2^256 ≤ Fintype.card (Site → Word) := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 256)
  rw [Nat.mul_assoc,show 2^256 * 256 = (2:Nat)^264 by decide, Nat.mul_comm _ 256]
  exact list_bound_exact.trans (Nat.mul_le_mul_right _ (by decide))

end
end Lvm6.Balanced.Adaptive.DensePruning.Columns14Bound
