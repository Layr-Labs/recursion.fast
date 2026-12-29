import PrivatePulls
import ColumnCandidates
import Batteries.Tactic.OpenPrivate
open private Packed674.Columns14.JointDomain.event from SharedDomain
namespace Packed674.Columns14.JointDomain.Seed
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine BEEP ProbePath Layer Charts PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
attribute [local irreducible] JointDomain.keys JointDomain.projected
abbrev degree := JointPrice.degree
abbrev threshold := JointPrice.agree
abbrev capBits := JointPrice.bits
theorem le_decoder (k : Fin 3) : degree k ≤ Recovery.degree k := by fin_cases k <;> decide

theorem fits (k : Fin 3) (lo hi : Nat → E2) :
    (Input.polynomial k lo hi).natDegree ≤ degree k :=
  Nat.le_of_lt_succ ((Input.degree_bound k lo hi).trans_le
    (show Input.supplied k ≤ degree k + 1 by fin_cases k <;> decide))

variable {k : Fin 3} {u : Assignment JointDomain.keys}
theorem chart_list (good : JointDomain.Good u) {m : Nat} (hm : m ≤ 6)
    (W : Wd E2 (univ.image (JointDomain.coordinates u k)).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE (degree k) P ∧
      threshold k ≤ (agree (Charts.domain (JointDomain.coordinates u k)) P W).card) :
    C.card ≤ 2^capBits k := by

  have hm' : ¬ ∃ m ≤ 6, ∃ P : Fin (2^capBits k+1) ↪ Tup E2 m,
      ∃ W : Wd E2 (JointDomain.domainSize k) m, ∃ D : Finset (JointDomain.Position k),
      ∃ S : Fin (2^capBits k+1) → Finset (JointDomain.Position k),
        Set.InjOn (JointDomain.coordinates u k) ↑D ∧ ∀ t, DegLE (degree k) (P t) ∧ S t ⊆ D ∧
          (S t).card = threshold k ∧ ∀ i ∈ S t, ∀ b,
            (P t b).eval (embed (JointDomain.coordinates u k i)) = W b i := by
    have h := mt (Packed674.Columns14.JointDomain.event.choose_spec.2 (JointDomain.projected [] u)) good
    simp only [JointPrice.badProduct, JointPrice.exceptional, mem_union, mem_product,
      mem_univ, mem_filter, true_and, and_true, not_or] at h
    fin_cases k
    · exact h.1.1.1
    · exact h.1.2.1
    · exact h.2.1
  let x := JointDomain.coordinates u k
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^capBits k+1)) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  obtain ⟨f,hf⟩ := TrialCharts.section_exists x
  choose S sub count using fun t => exists_subset_card_eq (ok _ (pick t).property).2
  apply hm'
  refine ⟨m,hm,pick.trans (Function.Embedding.subtype _),fun b j => W b (TrialCharts.index x j),
    univ.map f,fun t => (S t).map f,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    have e : TrialCharts.index x (f a) = TrialCharts.index x (f b) := congrArg (Charts.coords x) (Subtype.ext he)
    rw [hf,hf] at e
    exact congrArg f e
  · intro t
    refine ⟨(ok _ (pick t).property).1,map_subset_map.mpr (subset_univ _),
      (card_map _).trans (count t),?_⟩
    intro i hi b
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change ((pick t).val b).eval (embed (x (f j))) = W b (TrialCharts.index x (f j))
    rw [← TrialCharts.at_index,hf]
    exact (mem_agree _ _ _ _).mp (sub t hj) b

variable (x : JointDomain.Position k → Word) (data : JointDomain.Position k → ByteArray)
def candidates : Finset (Tup E2 4) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (Charts.domain x) (lanesWord (Charts.rows x data R)) (threshold k) (degree k)

theorem candidate_deg {T : Tup E2 4} (h : T ∈ candidates x data) : DegLE (degree k) T := by
  obtain ⟨R,_,mem⟩ := mem_biUnion.mp h
  exact ((mem_tupleList _ _ _ _ _).mp mem).1

theorem candidate_count (hm : ∃ v, JointDomain.Good v ∧ x = JointDomain.coordinates v k) (hr : ¬ Repeats 16 x) :
    (candidates x data).card ≤ 2^92 := by
  obtain ⟨v,hv,rfl⟩ := hm
  refine le_trans (card_biUnion_le_card_mul _ _ (2^capBits k) ?_)
    ((Nat.mul_le_mul_right _ (Charts.bound (JointDomain.coordinates v k) hr)).trans (by fin_cases k <;> decide))
  exact fun R _ => chart_list (k := k) hv (by decide : 4 ≤ 6) (lanesWord (Charts.rows (JointDomain.coordinates v k) data R)) _
    (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)

def conflicts : Finset (ProbeVector 4 6) :=
  (((candidates x data) ×ˢ (candidates x data)).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2

theorem conflict_count (hm : ∃ v, JointDomain.Good v ∧ x = JointDomain.coordinates v k) (hr : ¬ Repeats 16 x) :
    (conflicts x data).card ≤ (2^92 * 2^92) * ((2^16) * Fintype.card E2 ^ 4)^6 := by
  have cap := candidate_count x data hm hr
  have prod : ((candidates x data) ×ˢ (candidates x data)).card ≤ 2^92 * 2^92 := by
    rw [card_product]
    exact Nat.mul_le_mul cap cap
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans prod))
  intro p hp
  obtain ⟨mem,ne⟩ := mem_filter.mp hp
  obtain ⟨left,right⟩ := mem_product.mp mem
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left ((collision_bound _ _ (candidate_deg x data left)
    (candidate_deg x data right) ne).trans (Nat.mul_le_mul_right _ (by fin_cases k <;> decide))) _

theorem distinguish {t : ProbeVector 4 6} (safe : t ∉ conflicts x data)
    {P Q : Tup E2 4} (hp : P ∈ candidates x data) (hq : Q ∈ candidates x data)
    (eq : ∀ i, probeValue P (t i) = probeValue Q (t i)) : P = Q := by
  by_contra ne
  exact safe (mem_biUnion.mpr ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ne⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,eq i⟩⟩)

variable (x : JointDomain.Position k → Word) (data : JointDomain.Position k → ByteArray)
theorem dimensions (hr : ¬ Repeats 16 x) :
    Recovery.degree k + 3 ≤ (univ.image x).card ∧
    (univ.image x).card * (univ.image x).card ≤ 2 * Fintype.card E2 := by
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have base : Recovery.degree k + 3 + 15 ≤ JointDomain.domainSize k := by fin_cases k <;> decide
  rw [card_univ,Fintype.card_fin] at large
  refine ⟨by omega,?_⟩
  have sz : (univ.image x).card ≤ JointDomain.domainSize k :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact (Nat.mul_le_mul sz sz).trans (by rw [card_E2]; fin_cases k <;> decide)

def Regular : Prop := ∃ v, JointDomain.Good v ∧ x = JointDomain.coordinates v k

theorem path_lists (hm : Regular x) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m+1)) (A : Nat) (ha : threshold k ≤ A) :
    ProbePath.lists (Charts.domain x) (degree k) (2^capBits k) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r+1))
      (a : Nat) (hh : threshold k ≤ a) (t : ChallengePair) :
      (foldList (Charts.domain x) V a (degree k) t).card ≤ 2^capBits k := by
    obtain ⟨v,hv,rfl⟩ := hm
    refine chart_list (k := k) hv hr (foldQ (Charts.domain (JointDomain.coordinates v k)) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg,count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg,hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩
def seedWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) : Finset (Fin 30 → E2) :=
  window (packProbes 3 6) (bad (Charts.domain x) (degree k) (JointPrice.probes k) Q A)
theorem conflict_rate (hm : Regular x) (hr : ¬ Repeats 16 x) :
    density (window fullProbes (conflicts x data)) ≤ 1 / 2^256 := by
  have bound : (window fullProbes (conflicts x data)).card ≤ (conflicts x data).card :=
    card_le_card_of_injOn _ (fun d hd => (window_mem _ _ _).mp hd) full_inj.injOn
  rw [density,Fintype.card_fun,Fintype.card_fin,card_E2,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h := bound.trans (conflict_count x data hm hr)
  rw [card_E2] at h
  exact_mod_cast (Nat.mul_le_mul_right (2^256) h).trans (show _ ≤ (2^128)^30 by decide)
def jointWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) :=
  seedWindow x Q A ∪ window fullProbes (conflicts x data)

theorem joint_card (hm : Regular x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : threshold k ≤ A) :
    (jointWindow x data Q A).card * 2^128 ≤ JointPrice.seed k * (2^128)^30 := by
  have rate : density (jointWindow x data Q A) ≤ ProbePath.reserve (JointPrice.seed k) := by
    obtain ⟨big,size⟩ := dimensions x hr
    refine (union_density _ _).trans ((add_le_add ?_ (conflict_rate x data hm hr)).trans (JointPrice.spare k))
    exact (density_window _ _ _ (pack_inj 3 6) (pack_card 3 6).symm).trans
      (path_bound _ _ _ _ ((Nat.add_le_add_right (le_decoder k) 3).trans big) size (JointPrice.valid_probes k) (path_lists x hm _ (by decide) Q A ha))
  rw [density,ProbePath.reserve,Fintype.card_fun,Fintype.card_fin,card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate

end
end Packed674.Columns14.JointDomain.Seed
