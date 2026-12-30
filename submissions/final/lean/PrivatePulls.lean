import PrivateUnified
import PrivateFinish
section ScopePrivateHidden
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open Table Layer
open Machine (tree trial_sites row_agreement_bound)
open Packed674.Machine
open LatePoint (Coordinate)
open PackedTable (overlay overlay_apply)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace TrialHiddenCount
theorem tail (k : Fin 3) (S : Position k → Finset Coordinate) (b : Nat) (hb4 : 4 ≤ b)
    (hs : ∀ i, (S i).card ≤ 2^16) (A : Finset (Position k → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card * 2^(24*b) ≤ Fintype.card (Position k → Coordinate) := by
  let n := Fintype.card (Position k)
  have hn : n ≤ 2^25 := by
    unfold n Position
    rw [Fintype.card_fin]
    fin_cases k <;> decide
  have h := Machine.HiddenCount.completion_count S b (2^16) hs A ha
  rw [Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  change n.choose b * ((2^16)^b * (2^64)^(n-b)) * 2^(24*b) ≤ (2^64)^n
  by_cases hb : b ≤ n
  · have hf : 2^b ≤ b.factorial := by
      clear ha h hb
      induction b, hb4 using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ',Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) ih
    have hc : n.choose b ≤ (2^24)^b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:Nat)^b by positivity)
      calc
        _ ≤ b.factorial * n.choose b := Nat.mul_le_mul_right _ hf
        _ = n.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose n b).symm
        _ ≤ n^b := Nat.descFactorial_le_pow n b
        _ ≤ (2^25)^b := Nat.pow_le_pow_left hn _
        _ = _ := by rw [← Nat.mul_pow]; rfl
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul,zero_mul]
    exact Nat.zero_le _

attribute [local irreducible] keys projected
def uniform (k : Fin 3) : Block k [] ≃ (Position k → Coordinate) :=
  (iid k).trans ((Equiv.refl _).arrowCongr wordEquiv)

theorem lift (k : Fin 3) (A : Finset (Assignment keys)) (B : Finset (Position k → Coordinate))
    (b : Nat) (hb : B.card * b ≤ Fintype.card (Position k → Coordinate))
    (h : ∀ u ∈ A, (fun i => (coordinates u k i).toFin) ∈ B) :
    A.card * b ≤ Fintype.card (Assignment keys) := by
  let key : HiddenGroup k [] → ↥keys := groupKey
  have hinj : Function.Injective key := fun _ _ he => hiddenKey_injective (congrArg Subtype.val he)
  let f : (↥A × Block k []) → Assignment keys × ↥B :=
    fun p => (overlay key p.1.val p.2,⟨fun i => (coordinates p.1.val k i).toFin,h _ p.1.property⟩)
  have fi : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ he
    have q : overlay key u x = overlay key v y := congrArg Prod.fst he
    have e : uniform k (block k (projected [] u)) = uniform k (block k (projected [] v)) :=
      congrArg (fun p => p.2.val) he
    have same := (uniform k).injective e
    have uv : u = v := by
      funext a
      by_cases ha : ∃ i, key i = a
      · obtain ⟨i,rfl⟩ := ha
        exact (block_projected k u i).symm.trans ((congrFun same i).trans (block_projected k v i))
      · simpa only [overlay,dite_eq_right ha] using congrFun q a
    have xy : x = y := by
      rw [← overlay_apply key hinj u x,← overlay_apply key hinj v y,q]
    subst v y
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_congr (uniform k)] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Position k → Coordinate))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ cnt).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb)

abbrev Domain := Assignment keys

def owns (k : Fin 3) (a : ↥keys) : Prop := ∃ g : HiddenGroup k [], groupKey g = a

def exchange (k : Fin 3) (u v : Domain) : Domain := fun a => if owns k a then v a else u a

theorem twice (k : Fin 3) (u v : Domain) : exchange k (exchange k u v) (exchange k v u) = u := by
  funext a
  by_cases h : owns k a <;> simp only [exchange,h,ite_false,ite_true]

theorem coordinates_ext (l : Fin 3) (L : Log) (u v : Domain)
    (h : ∀ g : HiddenGroup l [], u (groupKey g) = v (groupKey g)) :
    coordinates (Table.complete L u) l = coordinates (Table.complete L v) l := by
  unfold coordinates
  apply congrArg (iid l)
  funext g
  rw [block_projected,block_projected,Table.complete,Table.complete,h]

theorem here (k : Fin 3) (L : Log) (u v : Domain) :
    coordinates (Table.complete L (exchange k u v)) k = coordinates (Table.complete L v) k :=
  coordinates_ext _ _ _ _ fun g => ite_eq_left (show owns k (groupKey g) from ⟨g,rfl⟩)

theorem elsewhere (k : Fin 3) (L : Log) (u v : Domain) (l : Fin 3) (ne : l ≠ k) :
    coordinates (Table.complete L (exchange k u v)) l = coordinates (Table.complete L u) l := by
  apply coordinates_ext
  intro g
  exact ite_eq_right (show ¬owns k (groupKey g) from fun ⟨_,eq⟩ => ne (group_level eq).symm)

-- Exchange the tested layer with an independent assignment. The other
-- layers still determine the same target polynomial after this swap.
theorem conditional {α : Type} [Fintype α] [Nonempty α] (swap : α → α → α)
    (undo : ∀ u v, swap (swap u v) (swap v u) = u) (A : Finset α) (B : α → Finset α)
    (b : Nat) (hb : ∀ u, (B u).card * b ≤ Fintype.card α)
    (h : ∀ u ∈ A, ∀ v, swap v u ∈ B (swap u v)) :
    A.card * b ≤ Fintype.card α := by
  let f : (↥A × α) → (Σ u, ↥(B u)) :=
    fun p => ⟨swap p.1.val p.2,swap p.2 p.1.val,h _ p.1.property p.2⟩
  let g : (Σ u, ↥(B u)) → α × α :=
    fun p => (swap p.1 p.2.val,swap p.2.val p.1)
  have fi : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ he
    have e := congrArg g he
    simp only [g,f,undo,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_coe] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ cnt).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun u _ => hb u)).trans (by rw [sum_const,card_univ,smul_eq_mul])

end TrialHiddenCount
attribute [local irreducible] keys projected coordinates Table.complete
theorem hidden_coordinate (k : Fin 3) (L : Log) (u : Assignment keys) (i : Position k)
    (miss : ((tree k).point i.val).runLog L = none) :
    coordinates (Table.complete L u) k i = coordinates u k i := by
  apply BitVec.eq_of_toNat_eq
  rw [coordinates,coordinates,iid_apply,iid_apply,block_projected,block_projected]
  rw [Layer.point,Layer.request_eq,OProg.runLog] at miss
  let g := (hiddenSplit k [] ((positions k).symm i)).1
  have eq : (groupKey g).val = DomainLog.request (tree k).idx (i.val / 4) := by
    change DomainLog.request k.val (i.val / 4) = _
    rw [show (tree k).idx = k.val by fin_cases k <;> decide]
  have no : answer L (groupKey g).val = none := by
    rw [eq,answer]
    cases e : L.find? (fun x => decide (x.1 = DomainLog.request (tree k).idx (i.val/4))) with
    | none => rfl
    | some x => simp [e,OProg.runLog] at miss
  have fix : Table.complete L u (groupKey g) = u (groupKey g) := by simp [Table.complete,no]
  rw [fix]

def hiddenBad (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) : Finset (Assignment keys) :=
  univ.filter fun u => Future.slack (tree k) <
    ((trial_sites k pre root (coordinates (Table.complete L u) k) cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card

theorem hidden_tail (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) (hc : cs.size = 4) (hd : P.natDegree ≤ Recovery.degree k)
    (hn : 4 < P.natDegree) :
    (hiddenBad k pre root cs P L).card * 2^(24*(Future.slack (tree k)+1)) ≤
      Fintype.card (Assignment keys) := by
  let row (i : Position k) := ((tree k).trial_prefixRow pre root i.val).getD .empty
  let S (i : Position k) := univ.filter fun z : Coordinate =>
    RowFold.result (BitVec.ofFin z) cs (row i) = P.eval (embed (BitVec.ofFin z))
  let b := Future.slack (tree k)+1
  let A := univ.filter fun x : Position k → Coordinate => b ≤ (univ.filter fun i => x i ∈ S i).card
  have hs : ∀ i, (S i).card ≤ 2^16 := fun i =>
    (row_agreement_bound cs hc P hn (row i)).trans (hd.trans (by fin_cases k <;> decide))
  refine TrialHiddenCount.lift k _ A _ (TrialHiddenCount.tail k S b (by unfold b; cases tree k <;> decide) hs A (fun _ hx => (mem_filter.mp hx).2)) ?_
  intro u hu
  unfold hiddenBad at hu
  refine mem_filter.mpr ⟨mem_univ _,(Nat.succ_le_of_lt (mem_filter.mp hu).2).trans ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨site,miss⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hit⟩ := (mem_filter.mp site).2
  rw [hidden_coordinate k L u i miss] at hit
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [row,hv,Option.getD_some] using hit

open TrialHiddenCount (Domain)

def hiddenAdaptiveBad (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Domain → E2[X]) (L : Log) : Finset Domain :=
  univ.filter fun u => 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k ∧
    u ∈ hiddenBad k pre root cs (P u) L

theorem hidden_adaptive_tail (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Domain → E2[X]) (L : Log) (hc : cs.size = 4)
    (stable : ∀ u v, (∀ l : Fin 3, l ≠ k →
        coordinates (Table.complete L u) l = coordinates (Table.complete L v) l) → P u = P v) :
    (hiddenAdaptiveBad k pre root cs P L).card * 2^(24*(Future.slack (tree k)+1)) ≤
      Fintype.card Domain := by
  let B (u : Domain) := if 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k
    then hiddenBad k pre root cs (P u) L else ∅
  refine TrialHiddenCount.conditional (TrialHiddenCount.exchange k) (TrialHiddenCount.twice k) _ B _ ?_ ?_
  · intro u
    unfold B
    split
    next h => exact hidden_tail k pre root cs _ L hc h.2 h.1
    next => simp
  · intro u hu v
    unfold hiddenAdaptiveBad at hu
    obtain ⟨lo,hi,bad⟩ := (mem_filter.mp hu).2
    have e := stable (TrialHiddenCount.exchange k u v) u (TrialHiddenCount.elsewhere k L u v)
    unfold B
    rw [e,ite_eq_left ⟨lo,hi⟩,hiddenBad,mem_filter,TrialHiddenCount.here]
    exact ⟨mem_univ _,(mem_filter.mp bad).2⟩

def HiddenOK (k : Fin 3) (pre L : Log) (root : Digest) (u : Assignment keys)
    (b : BEEP.Block) (P : E2[X]) :=
  ((trial_sites k pre root (coordinates u k) b.challenges P).filter fun j =>
    ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k)

theorem layer_hidden_count (k : Fin 3) (pre L : Log) (root : Digest)
    (b : BEEP.Block) (P : Domain → E2[X]) (hc : b.challenges.size = 4)
    (deg : ∀ u, 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k)
    (stable : ∀ u v, (∀ l : Fin 3, l ≠ k →
        coordinates (Table.complete L u) l = coordinates (Table.complete L v) l) → P u = P v) :
    (univ.filter fun u : Domain => ¬HiddenOK k pre L root (Table.complete L u) b (P u)).card *
      2^528 ≤ Fintype.card Domain := by
  refine le_trans ?_ (hidden_adaptive_tail k pre root b.challenges P L hc stable)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro u hu
    unfold hiddenAdaptiveBad hiddenBad
    exact mem_filter.mpr ⟨mem_univ _,(deg u).1,(deg u).2,
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hu).2⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by fin_cases k <;> decide)
set_option exponentiation.threshold 600 in
theorem three_loss (X Y Z W : Assignment keys → Prop)
    (x : (univ.filter fun u => ¬ X u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (y : (univ.filter fun u => ¬ Y u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (z : (univ.filter fun u => ¬ Z u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (all : ∀ u, X u → Y u → Z u → W u) :
    lossOf (univ.filter fun u => ¬W u) ≤ 3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [lossOf,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast Machine.Packet.three_failures X Y Z W _ x y z all


structure Visibility (L : Log) (k : Fin 3) where
  pre : Log
  root : Digest
  block : BEEP.Block
  poly : Assignment keys → E2[X]
  count : block.challenges.size = 4
  degree : ∀ u, 4 < (poly u).natDegree ∧ (poly u).natDegree ≤ Recovery.degree k
  stable : ∀ u v, (∀ l : Fin 3, l ≠ k → coordinates (Table.complete L u) l =
    coordinates (Table.complete L v) l) → poly u = poly v

def Visibility.visible {L : Log} {k : Fin 3} (a : Visibility L k) (u : Assignment keys) :=
  HiddenOK k a.pre L a.root (Table.complete L u) a.block (a.poly u)

open JointBinding JointLedger
theorem choose_visible {e : Events} {L : Log} (ne : L ≠ []) (budget : price e L < 1)
    (a : ∀ k, Visibility L k) :
    JointLedger.bindingCost JointBinding.privateRetro L < 1 ∧ ∃ u : Assignment keys,
      (∀ k, (a k).visible u) ∧
      (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  let W := fun u => ∀ k, (a k).visible u
  have loss (k : Fin 3) :
      (univ.filter fun u => ¬(a k).visible u).card * 2^528 ≤ Fintype.card (Assignment keys) :=
    layer_hidden_count k _ _ _ _ _ (a k).count (a k).degree (a k).stable
  have bound := three_loss _ _ _ W (loss 0) (loss 1) (loss 2)
    (fun u x y z k => by fin_cases k; exact x; exact y; exact z)
  obtain ⟨cost,u,mem,paid,good⟩ := choose (e := e) ne budget _ bound
  simp only [mem_filter,mem_univ,true_and,not_not] at mem
  exact ⟨cost,u,mem,paid,good⟩
end
end Packed674.Columns14.JointDomain
end ScopePrivateHidden

section ScopePrivatePulls
section ScopePackedChartList

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

namespace TrialCharts
open Charts
variable {k : Fin 3} (x : Fin (Columns14.JointPrice.points k) → Word)

def index (j : Fin (Columns14.JointPrice.points k)) : Fin (univ.image x).card :=
  coords x ⟨x j,mem_image_of_mem x (mem_univ _)⟩

theorem at_index (j : Fin (Columns14.JointPrice.points k)) : domain x (index x j) = embed (x j) := by
  change embed ((coords x).symm (coords x ⟨x j,_⟩)).val = _
  rw [Equiv.symm_apply_apply]

theorem section_exists : ∃ f : Fin (univ.image x).card ↪ Fin (Columns14.JointPrice.points k),
    ∀ i, index x (f i) = i := by
  have sur : Function.Surjective (index x) := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp ((coords x).symm i).property
    refine ⟨j,(coords x).symm.injective ?_⟩
    rw [index,Equiv.symm_apply_apply]
    exact Subtype.ext hj
  choose f hf using sur
  exact ⟨⟨f,Function.RightInverse.injective hf⟩,hf⟩

def representative (R : Finset (Fin (Columns14.JointPrice.points k))) (i : Fin (univ.image x).card) :=
  chooseRow x R ((coords x).symm i)

theorem index_rep (R : Finset (Fin (Columns14.JointPrice.points k))) (i : Fin (univ.image x).card) :
    index x (representative x R i) = i := by
  apply (coords x).symm.injective
  rw [index,Equiv.symm_apply_apply]
  apply Subtype.ext
  change x (chooseRow x R _) = _
  unfold chooseRow
  split
  next h => exact h.choose_spec.2
  next => exact (mem_filter.mp (min'_mem _ (exists_row x ((coords x).symm i)))).2

theorem retained (hr : ¬ Repeats 16 x) (R S : Finset (Fin (Columns14.JointPrice.points k))) :
    S.card ≤ (univ.filter fun i => representative x R i ∈ S).card + 15 := by
  let f := representative x R
  let hit := univ.filter fun i => f i ∈ S
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have inj : Function.Injective f := Function.LeftInverse.injective (index_rep x R)
  have miss : (univ \ hit).image f ⊆ univ \ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have b := card_le_card miss
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
  have c := card_le_univ S
  rw [← card_univ] at c
  change S.card ≤ hit.card + 15
  omega

end TrialCharts
end
end Packed674.Machine
end ScopePackedChartList
/-! ## Pull -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open Recovery (extension values)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

open Recovery

def trialRowData (k : Fin 3) (pre : Log) (root : Digest) (j : JointDomain.Position k) :=
  ((tree k).trial_prefixRow pre root j.val).getD ByteArray.empty

theorem trial_folded_at {k : Fin 3} (x : JointDomain.Position k → Word) (hr : ¬ Repeats 16 x)
    (R S : Finset (JointDomain.Position k)) (threshold : Nat)
    (large : threshold + 21 ≤ S.card) (data : JointDomain.Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) (P : E2[X])
    (hit : ∀ j ∈ S, RowFold.result (x j) cs (data j) = P.eval (embed (x j))) :
    threshold + 6 ≤ (agree (Charts.domain x) (fun _ => P)
      (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
        (lanesWord (Charts.rows x data R)))).card := by
  have h := TrialCharts.retained x hr R S
  refine le_trans (b := (univ.filter fun i => TrialCharts.representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (TrialCharts.at_index x (TrialCharts.representative x R i)).symm
  rw [TrialCharts.index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b,← packed_fold _ _ _ (RowFold.pointK (x (TrialCharts.representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm

theorem trial_matches_of_pulls {k : Fin 3} {L pre : Log} {root : Digest} {cs : Array (FE2 × FE2)}
    {P : E2[X]} {T : Tup E2 4} {x : JointDomain.Position k → Word} {d : Nat} {A : Nat → Nat}
    (deg : DegLE (Recovery.degree k) T)
    (pts : ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x)
    (hidden : ((trial_sites k pre root x cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (large : JointPrice.agree k + 21 ≤ (trial_sites k pre root x cs P).card)
    (count : cs.size = 4) (hd : DegLE d (fun _ : Fin 0 → Bool => P))
    (B : Tup E2 4 → Prop) (unique : ∀ Q, DegLE d Q → ¬ B Q → Q = T)
    (good : ∀ R ∈ Charts.choices x, JointPrice.agree k + 6 ≤ (agree (Charts.domain x) (fun _ => P)
      (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
        (lanesWord (Charts.rows x (trialRowData k pre root) R)))).card →
      ¬ pulls (Charts.domain x) (m := 0) A d 0 4 (cs.toList.map roundOf)
        (lanesWord (Charts.rows x (trialRowData k pre root) R)) B (fun _ => P)) :
    TrialMatches k L pre root cs P T x := by
  have enough := le_trans (show Rows.quota k + 15 + Future.slack (tree k) ≤
      JointPrice.agree k + 21 by fin_cases k <;> decide) large
  refine ⟨deg,pts,hr,enough,hidden,?_⟩
  intro pos dom hp hx
  let data := trialRowData k pre root
  have hit : ∀ j ∈ trial_sites k pre root x cs P, RowFold.result (x j) cs (data j) = P.eval (embed (x j)) := by
    intro j hj
    obtain ⟨row,r,eq⟩ := (mem_filter.mp hj).2
    simpa only [data,trialRowData,r,Option.getD_some] using eq
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hx i).trans ((congrArg wK e).trans (hx j).symm))
  obtain ⟨R,hR,chosen⟩ := Charts.selected x data pos inj
  let D := Charts.domain x
  let rows := Charts.rows x data R
  have ha := trial_folded_at x hr R _ (JointPrice.agree k) large data cs count P hit
  obtain ⟨Q,hq,hb,err⟩ := restrict_four D rows dom (fun j => data (pos j))
    B A cs (fun _ => P) hd (good R hR ha) (fun j => by
      obtain ⟨i,hi,he⟩ := chosen j
      refine ⟨i,hi.trans (congrArg (algebraMap K E2) (hx j).symm),he,?_⟩
      change D i = _ at hi
      change rows i = _ at he
      apply (mem_agree _ _ _ _).mpr
      intro b
      rw [lane0_eq b,← packed_fold D rows i (RowFold.pointK (x (pos j))) hi cs count,he,hi]
      exact (hit _ (hp j)).symm)
  rw [unique Q hq hb] at err
  exact err

end
end Packed674.Columns14.Input

end
end ScopePrivatePulls
