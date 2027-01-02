import OpeningTrace76Blocks
import Single0
import Single1
import Single2
namespace Packed674.SinglePrice
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Lvm6.Balanced.Adaptive
open Lvm6.Balanced.Adaptive.DensePruning Lvm6.Balanced.Adaptive.DensePrefix
open Trial.Entry.Opening.Trace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048
noncomputable section
private theorem shared {n d bits mAgree : Nat} {x : Fin n → Word} (h : Domain.Marked x d mAgree bits) :
    ∃ D : Finset (Fin n), ∃ raw : Fin (2^bits + 1) → Finset (Fin n),
      Set.InjOn x ↑D ∧ (∀ t, raw t ⊆ D) ∧ (∀ t, (raw t).card = mAgree) ∧
      (∀ a b, a ≠ b → (raw a ∩ raw b).card ≤ d) ∧
      ∀ {A : Type} (e : A ↪ Fin (2^bits + 1)),
        ∃ U : RSSpace E2 A (d + 1), rsSeparate U ∧
          ∀ j a c, j ∈ raw (e a) → j ∈ raw (e c) →
            U ≤ LinearMap.ker (rsRow (d + 1) (embed (x j)) a c) := by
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
  let lane (b : Fin m → Bool) (a : A) : degreeLT E2 (d+1) :=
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
variable [Fintype Word]
def bad (n d m b : Nat) := univ.filter fun x : Fin n → Word => Domain.Marked x d m b
theorem price {n d m b N p r e w : Nat}
    (hw : Fintype.card Word = 2^64)
    (cover : Guess.Cover n (2^64) d m N n (((e : ℝ) / 1000000) * (d+1 : Nat)))
    (count : cover.count = w)
    (hp : 0 < p) (pos : 0 < N) (ak : d + 1 ≤ m)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p +
      1 / ((d + 1 : Nat) : ℝ) ≤ (e:ℝ) / 1000000)
    (suff : n * (d + 1) ≤ r * m)
    (keep : N * r ^ (p+1) ≤ (2^b+1) * (d+1) ^ (p+1)) :
    (bad n d m b).card * 2^264 ≤ w * Fintype.card (Fin n → Word) := by
  have ex : ∃ C : Guess.Cover (Fintype.card (Fin n)) (Fintype.card Word) d m N n
      (((e:ℝ)/1000000) * (d+1 : Nat)), C.count = w := by
    rw [hw,Fintype.card_fin]
    exact ⟨cover,count⟩
  obtain ⟨C,hC⟩ := ex
  rw [← hC]
  apply Guess.count_witnesses_exact embed C
  intro x hx
  obtain ⟨D,raw,inj,sub,size,overlap,same⟩ := shared (mem_filter.mp hx).2
  rw [← Fintype.card_fin n] at suff
  have labels := Fintype.card_fin (2^b+1)
  rw [← labels] at keep
  obtain ⟨P,q,h⟩ := witness_of_marks (d := d) (ε := (e:ℝ)/1000000)
    embed x D inj raw sub size (by
      intro i j h
      refine le_trans (card_le_card ?_) (overlap i j h)
      intro b hb
      simp only [mem_inter] at hb ⊢
      exact hb) (fun _ f => same f) p r hp pos ak margin suff keep
  exact ⟨P,q,(card_le_univ P).trans (Fintype.card_fin n).le,h⟩
theorem layer0 (hw : Fintype.card Word = 2^64) :
    (bad 20971520 24837 119000 80).card * 2^264 ≤ 41 * Fintype.card (Fin 20971520 → Word) := by
  refine price (N:=1299377) (p:=7) (r:=4377233) (e:=49128) hw
    Guess.Single0.certifiedCover rfl (by decide) (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  norm_num
theorem layer1 (hw : Fintype.card Word = 2^64) :
    (bad 9175040 1555 9700 77).card * 2^264 ≤ 34 * Fintype.card (Fin 9175040 → Word) := by
  refine price (N:=211004) (p:=5) (r:=1471790) (e:=67623) hw
    Guess.Single1.certifiedCover rfl (by decide) (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  norm_num
theorem layer2 (hw : Fintype.card Word = 2^64) :
    (bad 4194304 100 1022 76).card * 2^264 ≤ 41 * Fintype.card (Fin 4194304 → Word) := by
  refine price (N:=64898) (p:=4) (r:=414506) (e:=91821) hw
    Guess.Single2.certifiedCover rfl (by decide) (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  norm_num
end
end Packed674.SinglePrice
