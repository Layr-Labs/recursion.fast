import ColumnLayers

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

def rowData (k : Fin 3) (pre : Log) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow pre root j.val).getD ByteArray.empty

theorem folded_at {k : Fin 3} (x : Position k → Word) (hr : ¬ Repeats 16 x)
    (R S : Finset (Position k)) (threshold : Nat)
    (large : threshold + 21 ≤ S.card) (data : Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) (P : E2[X])
    (hit : ∀ j ∈ S, RowFold.result (x j) cs (data j) = P.eval (embed (x j))) :
    threshold + 6 ≤ (agree (Charts.domain x) (fun _ => P)
      (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
        (lanesWord (Charts.rows x data R)))).card := by
  have h := Charts.retained x hr R S
  refine le_trans (b := (univ.filter fun i => Charts.representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (Charts.at_index x (Charts.representative x R i)).symm
  rw [Charts.index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b,← packed_fold _ _ _ (RowFold.pointK (x (Charts.representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm

theorem matches_of_pulls {k : Fin 3} {L pre : Log} {root : Digest} {cs : Array (FE2 × FE2)}
    {P : E2[X]} {T : Tup E2 4} {x : Position k → Word} {d threshold : Nat} {A : Nat → Nat}
    (deg : DegLE (Recovery.degree k) T)
    (pts : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x)
    (enough : Rows.quota k + 15 + Future.slack (tree k) ≤ (sites k pre root x cs P).card)
    (hidden : ((sites k pre root x cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (large : threshold + 21 ≤ (sites k pre root x cs P).card)
    (count : cs.size = 4) (hd : DegLE d (fun _ : Fin 0 → Bool => P))
    (B : Tup E2 4 → Prop) (unique : ∀ Q, DegLE d Q → ¬ B Q → Q = T)
    (good : ∀ R ∈ Charts.choices x, threshold + 6 ≤ (agree (Charts.domain x) (fun _ => P)
      (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
        (lanesWord (Charts.rows x (rowData k pre root) R)))).card →
      ¬ pulls (Charts.domain x) (m := 0) A d 0 4 (cs.toList.map roundOf)
        (lanesWord (Charts.rows x (rowData k pre root) R)) B (fun _ => P)) :
    Matches k L pre root cs P T x := by
  refine ⟨deg,pts,hr,enough,hidden,?_⟩
  intro pos dom hp hx
  let data := rowData k pre root
  have hit : ∀ j ∈ sites k pre root x cs P, RowFold.result (x j) cs (data j) = P.eval (embed (x j)) := by
    intro j hj
    obtain ⟨row,r,eq⟩ := (mem_filter.mp hj).2
    simpa only [data,rowData,r,Option.getD_some] using eq
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hx i).trans ((congrArg wK e).trans (hx j).symm))
  obtain ⟨R,hR,chosen⟩ := Charts.selected x data pos inj
  let D := Charts.domain x
  let rows := Charts.rows x data R
  have ha := folded_at x hr R _ threshold large data cs count P hit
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

/-! ## Visible -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
open PackedTable Table
open scoped NNReal Classical

theorem HighBytes.degree {l : Fin 3} {π : Proof} {p : Array FE2} (h : HighBytes l π p)
    (guard : HighGuards π) (lo : Nat → E2) :
    4 < (polynomial l lo (highE p)).natDegree := by
  let start := highCount l - 4
  have hb := guard l
  rw [show (if l = 2 then 1552 else 0) = 16*start by unfold start; fin_cases l <;> decide] at hb
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp hb
  have hj := List.mem_range.mp hj
  have nz := of_decide_eq_true nz
  have bounds : 4 ≤ highCount l ∧ 4 < lowCount l + start ∧ supplied l ≤ 2^64 := by
    unfold start; fin_cases l <;> decide
  have lt : start+j < highCount l := by unfold start; omega
  rw [polynomial_eq]
  refine lt_of_lt_of_le (show 4 < lowCount l + (start+j) by omega)
    (message_lower _ _ _ bounds.2.2 (by unfold supplied; omega) ?_)
  rw [messageInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,← h.data _ lt]
  rw [readE_slice π (highOffset l) _ _ h.len (by omega)] at nz
  rw [show highOffset l + 16*(start+j) = highOffset l + (16*start + 16*j) by omega]
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))

theorem degree_bound (k : Fin 3) (lo hi : Nat → E2) :
    (polynomial k lo hi).natDegree < supplied k := by
  rw [polynomial_eq]
  exact Basis.message_lt (by fin_cases k <;> decide) (by fin_cases k <;> decide) _

attribute [local irreducible] keys Table.complete coordinates sites
structure Visibility (L : Log) (π : Proof) (k : Fin 3) where
  pre : Log
  root : Digest
  block : BEEP.Block
  tail : Array FE2
  lo : Assignment keys → Nat → E2
  bytes : HighBytes k π tail
  count : block.challenges.size = 4
  stable : ∀ u v, (∀ l : Fin 3, l ≠ k → coordinates (Table.complete L u) l =
    coordinates (Table.complete L v) l) → lo u = lo v

variable {L : Log} {π : Proof} {k : Fin 3}

def Visibility.visible (a : Visibility L π k) (u : Assignment keys) : Prop :=
  Packet.HiddenOK k a.pre L a.root (Table.complete L u) a.block
    (polynomial k (a.lo u) (highE a.tail))

set_option exponentiation.threshold 600 in
theorem Visibility.count_bad (a : Visibility L π k) (guard : HighGuards π) :
    (univ.filter fun u => ¬a.visible u).card * 2^528 ≤ Fintype.card (Assignment keys) := by
  refine Packet.layer_hidden_count k _ _ _ _ (fun u => polynomial k (a.lo u) (highE a.tail))
    a.count ?_ ?_
  · intro u
    exact ⟨a.bytes.degree guard _,Nat.le_of_lt_succ ((degree_bound k _ _).trans_le
      (show supplied k ≤ Recovery.degree k + 1 by fin_cases k <;> decide))⟩
  · intro u v h
    rw [a.stable u v h]

set_option exponentiation.threshold 600 in
theorem three_loss (X Y Z W : Assignment keys → Prop)
    (x : (univ.filter fun u => ¬ X u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (y : (univ.filter fun u => ¬ Y u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (z : (univ.filter fun u => ¬ Z u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (all : ∀ u, X u → Y u → Z u → W u) :
    lossOf (univ.filter fun u => ¬W u) ≤ 3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [lossOf,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast Packet.three_failures X Y Z W _ x y z all

def AllVisible (a : ∀ k, Visibility L π k) (u : Assignment keys) := ∀ k, (a k).visible u

theorem visibility_loss (a : ∀ k, Visibility L π k) (guard : HighGuards π) :
    lossOf (univ.filter fun u => ¬ AllVisible a u) ≤ 3 / 2^528 :=
  three_loss _ _ _ (AllVisible a) ((a 0).count_bad guard) ((a 1).count_bad guard)
    ((a 2).count_bad guard) (fun u x y z k => by fin_cases k; exact x; exact y; exact z)

end
end Packed674.Columns14.Input

end

/-! ## Candidates -/

section
namespace Packed674.Columns14.Seed
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine BEEP ProbePath Layer Charts PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

theorem first_list (x : Position 0 → Word) (hm : ¬ Columns14Bound.Bad 65 100068 x)
    {m : Nat} (hm₆ : m ≤ 6)
    (W : Wd E2 (univ.image x).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE 24837 P ∧
      100068 ≤ (agree (Charts.domain x) P W).card) : C.card ≤ 2^65 := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Columns14Bound.Candidate 65) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  obtain ⟨f,hf⟩ := section_exists x
  choose S sub count using fun t => exists_subset_card_eq (ok _ (pick t).property).2
  apply hm
  refine ⟨m,hm₆,pick.trans (Function.Embedding.subtype _),fun b j => W b (Charts.index x j),
    univ.map f,fun t => (S t).map f,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    have e : Charts.index x (f a) = Charts.index x (f b) := congrArg (Charts.coords x) (Subtype.ext he)
    rw [hf,hf] at e
    exact congrArg f e
  · intro t
    refine ⟨(ok _ (pick t).property).1,map_subset_map.mpr (subset_univ _),
      (card_map _).trans (count t),?_⟩
    intro i hi b
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change ((pick t).val b).eval (embed (x (f j))) = W b (Charts.index x (f j))
    rw [← at_index,hf]
    exact (mem_agree _ _ _ _).mp (sub t hj) b

def threshold (k : Fin 3) := if k = 0 then 100068 else agreement k
def degree (k : Fin 3) := if k = 0 then 24837 else Recovery.degree k

theorem le_decoder (k : Fin 3) : degree k ≤ Recovery.degree k := by fin_cases k <;> decide

theorem fits (k : Fin 3) (lo hi : Nat → E2) :
    (Input.polynomial k lo hi).natDegree ≤ degree k :=
  Nat.le_of_lt_succ ((Input.degree_bound k lo hi).trans_le
    (show Input.supplied k ≤ degree k + 1 by fin_cases k <;> decide))

variable {k : Fin 3} {u : Assignment keys}
theorem chart_list (good : Domain.Good u) {m : Nat} (hm : m ≤ 6)
    (W : Wd E2 (univ.image (coordinates u k)).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE (degree k) P ∧
      threshold k ≤ (agree (Charts.domain (coordinates u k)) P W).card) :
    C.card ≤ 2^listBits k := by
  fin_cases k
  · exact first_list _ good.1 hm W C ok
  · exact Charts.list_bound _ good.2.1 hm W C ok
  · exact Charts.list_bound _ good.2.2.1 hm W C ok

variable (x : Position k → Word) (data : Position k → ByteArray)
def candidates : Finset (Tup E2 4) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (Charts.domain x) (lanesWord (Charts.rows x data R)) (threshold k) (degree k)

theorem candidate_deg {T : Tup E2 4} (h : T ∈ candidates x data) : DegLE (degree k) T := by
  obtain ⟨R,_,mem⟩ := mem_biUnion.mp h
  exact ((mem_tupleList _ _ _ _ _).mp mem).1

theorem candidate_count (hm : ∃ v, Domain.Good v ∧ x = coordinates v k) (hr : ¬ Repeats 16 x) :
    (candidates x data).card ≤ 2^85 := by
  obtain ⟨v,hv,rfl⟩ := hm
  refine le_trans (card_biUnion_le_card_mul _ _ (2^listBits k) ?_)
    ((Nat.mul_le_mul_right _ (Charts.bound (coordinates v k) hr)).trans (by fin_cases k <;> decide))
  exact fun R _ => chart_list (k := k) hv (by decide : 4 ≤ 6) (lanesWord (Charts.rows (coordinates v k) data R)) _
    (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)

def conflicts : Finset (ProbeVector 4 6) :=
  (((candidates x data) ×ˢ (candidates x data)).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2

theorem conflict_count (hm : ∃ v, Domain.Good v ∧ x = coordinates v k) (hr : ¬ Repeats 16 x) :
    (conflicts x data).card ≤ (2^85 * 2^85) * ((2^16) * Fintype.card E2 ^ 4)^6 := by
  have cap := candidate_count x data hm hr
  have prod : ((candidates x data) ×ˢ (candidates x data)).card ≤ 2^85 * 2^85 := by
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

end
end Packed674.Columns14.Seed

end

/-! ## Windows -/

section
namespace Packed674.Columns14.Seed
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine BEEP ProbePath Layer PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

def Regular : Prop := ∃ v, Domain.Good v ∧ x = coordinates v k

theorem path_lists (hm : Regular x) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m+1)) (A : Nat) (ha : threshold k ≤ A) :
    lists (Charts.domain x) (degree k) (2^listBits k) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r+1))
      (a : Nat) (hh : threshold k ≤ a) (t : ChallengePair) :
      (foldList (Charts.domain x) V a (degree k) t).card ≤ 2^listBits k := by
    obtain ⟨v,hv,rfl⟩ := hm
    refine chart_list (k := k) hv hr (foldQ (Charts.domain (coordinates v k)) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg,count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg,hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩
def seedWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) : Finset (Fin 30 → E2) :=
  window (packProbes 3 6) (bad (Charts.domain x) (degree k) (path k) Q A)
theorem spare (k : Fin 3) :
    mass (degree k) (2^listBits k) (path k) + 1 / 2^256 ≤
      ProbePath.reserve (Wire.seedPrice (tree k)) := by
  fin_cases k <;>
    norm_num [mass,BEEP.path,cuts,tree,Wire.seedPrice,degree,Recovery.degree,listBits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
    norm_num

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
    (jointWindow x data Q A).card * 2^128 ≤ Wire.seedPrice (tree k) * (2^128)^30 := by
  have rate : density (jointWindow x data Q A) ≤ ProbePath.reserve (Wire.seedPrice (tree k)) := by
    obtain ⟨big,size⟩ := dimensions x hr
    refine (union_density _ _).trans ((add_le_add ?_ (conflict_rate x data hm hr)).trans (spare k))
    exact (density_window _ _ _ (pack_inj 3 6) (pack_card 3 6).symm).trans
      (path_bound _ _ _ _ ((Nat.add_le_add_right (le_decoder k) 3).trans big) size (path_valid k) (path_lists x hm _ (by decide) Q A ha))
  rw [density,ProbePath.reserve,Fintype.card_fun,Fintype.card_fin,card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate
end
end Packed674.Columns14.Seed

end
