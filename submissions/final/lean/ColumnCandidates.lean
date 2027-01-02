import ColumnLayers
import ColumnHistory
section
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
end
section
section
namespace Packed674.Columns14.Seed
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option maxHeartbeats 1500000
open BEEP
set_option autoImplicit false
def floor (k : Fin 3) (i : Nat) := threshold k + 3 + i
variable {k : Fin 3} (x : Position k → Word)
def next {m n : Nat} (i : Nat) (s : LayerState x (m+1)) (r : Round n) : LayerState x m :=
  shift (Charts.domain x) (degree k) (floor k i) s r.data r.a r.b
def event₀ (s : LayerState x 4) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 0) (cuts k 0) (Wire.seedPrice (tree k))
    (k := 6) (tail₀ k) s r
def event₁ (s : LayerState x 3) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 1) (cuts k 1) (Wire.seedPrice (tree k))
    (k := 7) (tail₁ k) s r
def event₂ (s : LayerState x 2) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 2) (cuts k 2) (Wire.seedPrice (tree k))
    (k := 8) (tail₂ k) s r
def event₃ (s : LayerState x 1) (r : RoundData) :=
  finalWindow (Charts.domain x) (degree k) (floor k 3) 9 (cuts k 3) s r
def Assigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  (∃ events, seedWindow x s.word (floor k 0) ⊆ events ∧
    b.seed.Assigned L p (Wire.seedPrice (tree k)) events) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)
def endpoint (s : LayerState x 4) (b : BEEP.Block) : LayerState x 0 :=
  next x 3 (next x 2 (next x 1 (next x 0 s b.first) b.second) b.third) b.last
open ProbePath in
theorem seed_clear (A : Nat) {l : Fin 3} (x : Adaptive.DensePruning.Position l → Word)
    (s : State (univ.image x).card 4) (r : RoundData) (v : Fin 30 → E2)
    (read : ∀ i, readAt r (packProbes 3 6 v i)) (clear : v ∉ seedWindow x s.word A) :
    prepared (Machine.Charts.domain x) (degree l) A s r (path l) := by
  rw [seedWindow,mem_window] at clear
  exact ⟨_,clear,read⟩
theorem event₀_card (s : LayerState x 4) (r : RoundData) :
    (event₀ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 0 * (2^128)^6 := by
  have hp := prices k 0
  change Wire.priceAt (tree k) 0 = cuts k 0 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _
theorem event₁_card (s : LayerState x 3) (r : RoundData) :
    (event₁ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 1 * (2^128)^5 := by
  have hp := prices k 1
  change Wire.priceAt (tree k) 1 = cuts k 1 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _
theorem event₂_card (s : LayerState x 2) (r : RoundData) :
    (event₂ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 2 * (2^128)^4 := by
  have hp := prices k 2
  change Wire.priceAt (tree k) 2 = cuts k 2 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _
theorem event₃_card (s : LayerState x 1) (r : RoundData) :
    (event₃ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 3 * (2^128)^2 := by
  have hp := prices k 3
  change Wire.priceAt (tree k) 3 = cuts k 3 + 2 + 0 at hp
  rw [hp,Nat.add_zero]
  exact final_card _ _ _ _ _ _ _
theorem forward (s : LayerState x 4) (b : BEEP.Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (degree k) (threshold k + 2) s b.first.data.cs) :
    safe (Charts.domain x) (degree k) (threshold k + 6) (endpoint x s b) b.last.out := by
  obtain ⟨seed,first,second,third,last⟩ := obs
  obtain ⟨⟨events,sub,initialFact⟩,test₀,test₁,test₂,test₃⟩ := scheduled
  have ready := seed_clear (floor k 0) x s b.first.data b.seed.fields b.probes
    (fun h => Segment.clear seed clean live initialFact (sub h))
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  obtain ⟨cs₃,add₃,new₃⟩ := b.link₂
  let D := Charts.domain x
  let d := degree k
  let g := Wire.seedPrice (tree k)
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (floor k 0) (k := 6) (cuts k 0) g (tail₀ k) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (floor k 1) (k := 7) (cuts k 1) g (tail₁ k) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (floor k 2) (k := 8) (cuts k 2) g (tail₂ k) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂
    (Segment.clear third clean live test₂)
  exact final_clear D d (floor k 3) 9 (cuts k 3) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)
theorem good (s : LayerState x 4) (b : BEEP.Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (degree k) (threshold k + 2) s b.first.data.cs)
    (P : Tup E2 0) (deg : DegLE (degree k) P) (holds : passes b.last.out P)
    (eq : (endpoint x s b).weight P = (endpoint x s b).claim)
    (enough : threshold k + 6 ≤ (agree (Charts.domain x) P
      (foldsQ (Charts.domain x) (m := 0) 4 (b.challenges.toList.map roundOf) s.word)).card) :
    ¬pulls (Charts.domain x) (m := 0) (floor k) (degree k) 0 4
        (b.challenges.toList.map roundOf) s.word s.reject P := by
  have inv := forward x s b obs clean live scheduled start
  exact close _ _ _ (endpoint x s b) b.last.out P inv deg enough holds eq
end
end Packed674.Columns14.Seed
end
section
namespace Packed674.Columns14.Seed
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option maxHeartbeats 1500000
open BEEP
set_option autoImplicit false
open Polynomial Layer
structure Equations (L : Log) (k : Fin 3) (s : Wire.State) (b : BEEP.Block) (W : Weight) (P : E2[X]) : Prop where
  observed : b.Observed L k
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  holds : passes b.last.out (m := 0) (fun _ => P)
  target : projected b W P = b.claim s.2.1.toE2
variable {L : Log} {k : Fin 3} {s : Wire.State} {b : BEEP.Block} {W : Weight} {P : E2[X]}
theorem Equations.endpoint (h : Equations L k s b W P) (x : Position k → Word)
    (a : LayerState x 4) (hw : a.weight = W) (hc : a.claim = s.2.1.toE2) :
    (endpoint x a b).weight (fun _ => P) = (endpoint x a b).claim := by
  exact (show (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim by rw [projected_eq,endpoint_claim,hw,hc,h.target])
def Candidate (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    threshold k + 2 ≤ (agree (Charts.domain x) T (lanesWord (Charts.rows x data R))).card
def initialLayer (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) : BEEP.LayerState x 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate k x data W claim cs T⟩
theorem initial_safe (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) (h : R ∈ Charts.choices x) :
    BEEP.safe (Charts.domain x) (degree k) (threshold k + 2)
      (initialLayer k x data W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩
variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)
def JointAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data s.word (floor k 0)) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)
theorem JointAssigned.assigned {L : Log} {p : Plan} {s : LayerState x 4} {b : BEEP.Block}
    (h : JointAssigned x data L p s b) : Assigned x L p s b :=
  ⟨⟨_,fun _ m => mem_union_left _ m,h.1⟩,h.2⟩
def select (cs : List Packed674.Sample) : Tup E2 4 :=
  if h : ∃ T ∈ candidates x data, passes cs T then h.choose else 0
theorem select_eq {L : Log} {b : BEEP.Block} {s : Wire.State} {W : BEEP.Weight} {P : E2[X]}
    (h : Equations L k s b W P) {T : Tup E2 4} (deg : DegLE (degree k) T)
    (cand : Candidate k x data W s.2.1.toE2 b.first.data.cs T)
    {p : Plan} (clean : ¬FullBad L) (live : (book p L).failed = false)
    (Q : Wd E2 (univ.image x).card 4)
    (assigned : b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data Q (floor k 0))) :
    select x data b.first.data.cs = T := by
  obtain ⟨_,checks,R,hR,large⟩ := cand
  have mem : T ∈ candidates x data := mem_biUnion.mpr ⟨R,hR,(mem_tupleList _ _ _ _ _).mpr
    ⟨deg,(Nat.le_add_right _ _).trans large⟩⟩
  have ex : ∃ U ∈ candidates x data, passes b.first.data.cs U := ⟨T,mem,checks⟩
  have bound := Segment.clear h.observed.1 clean live assigned
  have safe : fullProbes b.seed.fields ∉ conflicts x data :=
    fun m => bound (mem_union_right _ ((window_mem _ _ _).mpr m))
  rw [select,dite_eq_left ex]
  apply distinguish x data safe ex.choose_spec.1 mem
  intro i
  obtain ⟨check,read,eq⟩ := h.probes i
  rw [eq]
  exact (ex.choose_spec.2 check read).trans (checks check read).symm
variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {v : Wire.State}
    {x : Position k → Word} {P : E2[X]} {W : BEEP.Weight}
theorem pure_candidate (settled : Equations L k v b W P)
    (deg : P.natDegree ≤ degree k) (clean : ¬FullBad L)
    (hr : ¬ Repeats 16 x) (large : threshold k+21 ≤ (sites k pre v.1.1 x b.challenges P).card)
    {p : Future.Plan} (live : (Future.book p L).failed = false)
    (scheduled : JointAssigned x (pureData k pre v.1.1) L p
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs ∅) b) :
    let T := select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  let data := pureData k pre v.1.1
  let S := sites k pre v.1.1 x b.challenges P
  let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs ∅
  have enough := Input.folded_at x hr ∅ S (threshold k) large data b.challenges rfl P (sites_pure (b := b))
  have hd : DegLE (degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  have good := good x A b settled.observed clean live (scheduled.assigned _ _)
    (initial_safe _ _ _ _ _ _ _ (by simp [Charts.choices])) _ hd settled.holds
    (settled.endpoint x A rfl rfl) enough
  let B := fun T => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs T
  have lift := four_lift (Charts.domain x) (Charts.rows x data ∅) (degree k) B (floor k) b.challenges
  obtain ⟨T,ht,_,hb⟩ := lift (fun _ => P) ∅ 0 hd (by simp) good
  have cand := not_not.mp hb
  have eq := select_eq x data settled ht cand clean live
    (lanesWord (Charts.rows x data ∅)) scheduled.1
  subst T
  exact ⟨ht,cand⟩
theorem recover_rows (settled : Equations L k v b W P)
    (deg : P.natDegree ≤ degree k) (clean : ¬FullBad L)
    (pts : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (large : threshold k+21 ≤ (sites k pre v.1.1 x b.challenges P).card)
    (hidden : ((sites k pre v.1.1 x b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (plan : Finset (Position k) → Future.Plan)
    (live : ∀ R ∈ Charts.choices x, (Future.book (plan R) L).failed = false)
    (scheduled : ∀ R ∈ Charts.choices x, JointAssigned x (pureData k pre v.1.1) L (plan R)
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let T := select x (pureData k pre v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.Matches k L pre v.1.1 b.challenges P T x := by
  let data := pureData k pre v.1.1
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  obtain ⟨ht,cand⟩ := pure_candidate settled deg clean hr large (live _ empty) (scheduled _ empty)
  have size : Rows.quota k + 15 + Future.slack (tree k) ≤ threshold k + 21 := by
    fin_cases k <;> decide
  have hd : DegLE (degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  refine ⟨cand.1, Input.matches_of_pulls (A := floor k) (fun i => (ht i).trans (le_decoder k))
    pts hr (size.trans large) hidden large rfl hd
    (fun Q => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs Q) ?_ ?_⟩
  · intro Q hq ok
    exact (select_eq x data settled hq (not_not.mp ok) clean (live _ empty)
      (lanesWord (Charts.rows x data ∅)) (scheduled _ empty).1).symm
  · intro R hR enough
    let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs R
    exact good x A b settled.observed clean (live R hR) ((scheduled R hR).assigned _ _)
      (initial_safe _ _ _ _ _ _ _ hR) _ hd settled.holds (settled.endpoint x A rfl rfl) enough
end
end Packed674.Columns14.Seed
end
section
namespace Packed674.Columns14.Seed
open Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
variable {k : Fin 3} (x : Position k → Word) (hm : Regular x) (hr : ¬ Repeats 16 x)
    (R : Finset (Position k))
def jointSeedTest (hm : Regular x) (hr : ¬ Repeats 16 x) (R : Finset (Position k)) :
    Dispatch := fun pre q _ =>
  let data := seedData k pre (win q (q.size-40))
  let word := lanesWord (Charts.rows x data R)
  Test.fields (Wire.seedPrice (tree k)) (jointWindow x data word (floor k 0))
    (joint_card x data hm hr word _ (by unfold floor; omega))
variable {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}
attribute [local irreducible] seedData jointWindow Charts.rows rowsBefore Wire.seedRoot Wire.seedQuery tree
include hm hr in
theorem joint_seed_assigned (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : ¬ IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (∃ a b, ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre) →
      f pre s.query t = jointSeedTest x hm hr R pre s.query t) :
    s.Assigned L (Machine.schedule (demands f)) (Wire.seedPrice (tree k))
      (jointWindow x (rowsBefore L k r (Wire.seedRoot c)) (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R))
        (floor k 0)) := by
  refine History.fields (n := 29) (s := s) hist clean f (Wire.seedPrice (tree k)) _ sep (joint_card x (rowsBefore L k r (Wire.seedRoot c)) hm hr (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R)) (floor k 0) (by unfold floor; omega)) ?_
  intro pre tail eq
  have cap : s.query.size ≤ queryCap := hist.capped
  have here : pre.length < L.length := by rw [eq]; simp
  have get : L[pre.length].1 = Wire.seedQuery c := by
    have e : L[pre.length]? = some (s.query,s.draw 0) := by rw [eq]; simp
    rw [List.getElem?_eq_getElem here,Option.some.injEq] at e
    rw [e,query]
  obtain ⟨a,b,e⟩ := root.query
  have mem := Wire.seed_before c size (query ▸ cap) clean ⟨pre.length,here⟩ get
    (List.mem_iff_getElem.mpr ⟨j.val,j.isLt,e⟩)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hi
  change i < min pre.length L.length at hi
  rw [List.getElem_take] at he
  have same := congrArg Fin.val (root.unique ⟨i,by omega⟩ (congrArg Prod.snd he))
  change i = j.val at same
  have early : j.val < pre.length := by omega
  have word : seedData k pre (win s.query (s.query.size-40)) = rowsBefore L k r (Wire.seedRoot c) := by
    rw [query,Wire.seed_suffix c size]
    funext j
    unfold seedData rowsBefore
    rw [cut,frozen_prefix root eq early]
  have sub : L.take pre.length = pre := by rw [eq,List.append_assoc,List.take_left]
  have hearly : ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre := by
    rw [← sub]
    exact List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_take]; omega,by rw [List.getElem_take,e]⟩
  rw [select _ _ eq ⟨a,b,hearly⟩]
  simp only [jointSeedTest,word]
end
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
variable (u : Assignment keys) (i : Fin (maskLimit u))
def jointSeedPlan : Dispatch := fun pre q t =>
  let k := rootLayer pre (win q (q.size-40))
  if hm : Regular (coordinates u k) then
    if hr : ¬ Repeats 16 (coordinates u k) then
      jointSeedTest (coordinates u k) hm hr (chartAt u k i hr) pre q t
    else Test.skip
  else Test.skip
variable {k : Fin 3} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}
attribute [local irreducible] jointSeedTest jointWindow Charts.rows coordinates Wire.seedRoot Wire.seedQuery tree
theorem planned_joint_seed (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : ¬ IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (hm : Regular (coordinates u k)) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = jointSeedPlan u ((mask_slot k hr).some R) pre s.query t) :
    s.Assigned L (Machine.schedule (demands f)) (Wire.seedPrice (tree k))
      (jointWindow (coordinates u k) (rowsBefore L k r (Wire.seedRoot c))
        (lanesWord (Charts.rows (coordinates u k) (rowsBefore L k r (Wire.seedRoot c)) R.val))
        (floor k 0)) := by
  refine joint_seed_assigned (coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬FullBad ((pre ++ [(s.query,s.draw 0)]) ++ tail)))
  have tag := RootIn.classify (k := k) (root := Wire.seedRoot c) mem hp
  rw [select,jointSeedPlan,query,Wire.seed_suffix c size,tag]
  rw [dite_eq_left hm,dite_eq_left hr,chartAt_slot]
end
end Packed674.Columns14.Seed
end
section
namespace Packed674.Columns14.Seed
open BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Packed674.Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {k : Fin 3} (x : Position k → Word)
def advanceFeed {m : Nat} (j n : Nat) (f : Feed x (m+1)) : Feed x m := fun pre q t =>
  let z := behind (n+4) t
  let a := f pre z.1.query z.2
  let r : Round (n+2) := BEEP.restore j a.2 z.1
  (next x j a.1 r,r.out ++ [r.fresh (pending (j+1) q)])
theorem advanceFeed_eq {m j n : Nat} {f : Feed x (m+1)} {s : LayerState x (m+1)}
    {r : Round (n+2)} {u v : Packed674.Wire.Cursor} {L pre t : Log} {ss : Array Packed674.Sample}
    (h : r.Layout L j u v ss) (a : f pre r.segment.query t = (s,r.data.cs))
    {q : ByteArray} (b : pending (j+1) q = v.pending) :
    advanceFeed x j n f pre q (trail r.segment.query t r.segment.draw) =
      (next x j s r,r.out ++ [r.fresh v.pending]) := by
  unfold advanceFeed
  rw [behind_trail]
  simp only [a,h.restores,b]
variable (f : Feed x 4)
def feed₁ := advanceFeed x 0 2 f
def feed₂ := advanceFeed x 1 1 (feed₁ x f)
def feed₃ := advanceFeed x 2 0 (feed₂ x f)
def foldTest₀ : Dispatch := fun pre q t =>
  let a := f pre q t
  let d := data a.2.toArray (payload 0 q)
  Test.fields (priceAt (tree k) 0) (event₀ x a.1 d) (event₀_card x _ _)
def foldTest₁ : Dispatch := fun pre q t =>
  let a := feed₁ x f pre q t
  let d := data a.2.toArray (payload 1 q)
  Test.fields (priceAt (tree k) 1) (event₁ x a.1 d) (event₁_card x _ _)
def foldTest₂ : Dispatch := fun pre q t =>
  let a := feed₂ x f pre q t
  let d := data a.2.toArray (payload 2 q)
  Test.fields (priceAt (tree k) 2) (event₂ x a.1 d) (event₂_card x _ _)
def foldTest₃ : Dispatch := fun pre q t =>
  let a := feed₃ x f pre q t
  let d := data a.2.toArray (payload 3 q)
  Test.fields (priceAt (tree k) 3) (event₃ x a.1 d) (event₃_card x _ _)
def foldTest (j : Fin 4) : Dispatch :=
  ![foldTest₀ x f,foldTest₁ x f,foldTest₂ x f,foldTest₃ x f] j
end
variable {k : Fin 3} (z : Position k → Word) (f : Feed z 4)
noncomputable section
def Posts (g : Dispatch) (start : Nat) : Prop :=
  ∀ (i : Fin 4) pre q t, t.length = start + roundStart i →
    g pre q t = foldTest z f i pre q t
def Reads {m : Nat} (a : Feed z m) (q : ByteArray) (t : Log) (s : LayerState z m)
    (cs : List Packed674.Sample) (L : Log) : Prop :=
  ∀ pre tail, L = pre ++ tail → History pre q t → a pre q t = (s,cs)
theorem Reads.nextRound {m j n : Nat} {a : Feed z (m+1)} {s : LayerState z (m+1)}
    {r : Round (n+2)} {u v : Packed674.Wire.Cursor} {ss : Array Packed674.Sample}
    (h : Reads z a r.segment.query t s r.data.cs L) (layout : r.Layout L j u v ss)
    (ne : t ≠ []) {q : ByteArray} (b : pending (j+1) q = v.pending) :
    Reads z (advanceFeed z j n a) q (trail r.segment.query t r.segment.draw)
      (next z j s r) (r.out ++ [r.fresh v.pending]) L := by
  intro pre tail eq hist
  exact advanceFeed_eq z layout (h _ _ eq (prior_history hist ne (by omega))) b
end
noncomputable section
variable {k : Fin 3} (x : Position k → Word) {f : Feed x 4} {g : Dispatch}
variable {L t : Log} {c u : Packed674.Wire.Cursor} {ss : Array Packed674.Sample} {b : BEEP.Block} {s : LayerState x 4}
def RoundsAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let v₁ := next x 0 s b.first
  let v₂ := next x 1 v₁ b.second
  let v₃ := next x 2 v₂ b.third
  b.first.segment.Assigned L p (priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (tree k) 1) (event₁ x v₁ b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (tree k) 2) (event₂ x v₂ b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (tree k) 3) (event₃ x v₃ b.last.data)
theorem rounds_assigned (clean : ¬FullBad L) (empty : c.pending = .empty) (layout : b.Layout L c u ss)
    (hist : History L b.first.segment.query t) (post : Posts x f g t.length)
    (ready : Reads x f b.first.segment.query t s b.first.data.cs L) :
    RoundsAssigned x L (Machine.schedule (demands g)) s b := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,i16,j16,l16,_,e₁,e₂,e₃⟩ := layout
  have h₁ := r₁.later i16 (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := r₂.later j16 (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := r₃.later l16 (by decide) (prev := b.third.segment) r₂.finish h₂
  have a₁ := Reads.nextRound x (n := 2) (r := b.first) ready r₀ (history_nonempty hist) r₁.decode.1
  rw [← e₁] at a₁
  have a₂ := Reads.nextRound x (n := 1) (r := b.second) a₁ r₁ (history_nonempty h₁) r₂.decode.1
  rw [← e₂] at a₂
  have a₃ := Reads.nextRound x (n := 0) (r := b.third) a₂ r₂ (history_nonempty h₂) r₃.decode.1
  rw [← e₃] at a₃
  refine ⟨?_,?_,?_,?_⟩
  · refine History.fields (n := 5) (s := b.first.segment) hist clean g _ _ (r₀.separate (by rw [empty]; decide)) (event₀_card x _ _) ?_
    intro pre tail eq
    have read := ready pre ([(b.first.segment.query,b.first.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (hist.prefix clean eq)
    rw [post 0 _ _ _ (by change _ = t.length+0; rfl)]
    change (foldTest₀ x f _ _ _).run = _
    simp only [foldTest₀,read,r₀.decode.2]
  · refine History.fields (n := 4) (s := b.second.segment) h₁ clean g _ _ (r₁.separate (by rw [i16])) (event₁_card x _ _) ?_
    intro pre tail eq
    have read := a₁ pre ([(b.second.segment.query,b.second.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₁.prefix clean eq)
    rw [post 1 _ _ _ (by change _ = t.length+6; simp only [trail_length]; omega)]
    change (foldTest₁ x f _ _ _).run = _
    simp only [foldTest₁,feed₁,read,r₁.decode.2]
  · refine History.fields (n := 3) (s := b.third.segment) h₂ clean g _ _ (r₂.separate (by rw [j16])) (event₂_card x _ _) ?_
    intro pre tail eq
    have read := a₂ pre ([(b.third.segment.query,b.third.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₂.prefix clean eq)
    rw [post 2 _ _ _ (by change _ = t.length+11; simp only [trail_length]; omega)]
    change (foldTest₂ x f _ _ _).run = _
    simp only [foldTest₂,feed₂,feed₁,read,r₂.decode.2]
  · refine History.fields (n := 1) (s := b.last.segment) h₃ clean g _ _ (r₃.separate (by rw [l16])) (event₃_card x _ _) ?_
    intro pre tail eq
    have read := a₃ pre ([(b.last.segment.query,b.last.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₃.prefix clean eq)
    rw [post 3 _ _ _ (by change _ = t.length+15; simp only [trail_length]; omega)]
    change (foldTest₃ x f _ _ _).run = _
    simp only [foldTest₃,feed₃,feed₂,feed₁,read,r₃.decode.2]
end
end Packed674.Columns14.Seed
end
section
namespace Packed674.Columns14.Policy
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine PackedTable Table Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
def seedAt : Fin 3 → Nat := ![2,221,273]
def blockAt : Fin 3 → Nat := ![204,256,308]
def mixAt : Fin 3 → Nat := ![203,255,307]
def slot : Charge → Nat
  | .seed k => seedAt k
  | .mix k => mixAt k
  | .fold k j => blockAt k + BEEP.roundStart j
  | .draw k => drawAt k
theorem slot_injective : Function.Injective slot := by
  intro a b eq
  cases a <;> cases b <;> revert eq <;> decide +revert
abbrev Ordinary := Log → ByteArray → Log → {t : Test // t.excess = 0}
structure Route where
  feed : ∀ u : Assignment keys, Fin (maskLimit u) → ∀ k, BEEP.Feed (coordinates u k) 4
  mix : ∀ u : Assignment keys, Fin (maskLimit u) → Fin 3 → Ordinary
  grid : ∀ u : Assignment keys, Fin (maskLimit u) → Ordinary
  sites : Assignment keys → Fin 3 → Log → ByteArray → Log → Finset Nat
variable (r : Route) (u : Assignment keys) (i : Fin (maskLimit u))
theorem seed_zero (pre : Log) (q : ByteArray) (t : Log) :
    (Seed.jointSeedPlan u i pre q t).excess = 0 := by
  unfold Seed.jointSeedPlan
  dsimp only
  split
  · split <;> rfl
  · rfl
def Route.test : Charge → Ordinary
  | .seed _ => fun pre q t => ⟨Seed.jointSeedPlan u i pre q t,seed_zero u i pre q t⟩
  | .mix k => r.mix u i k
  | .fold k j => fun pre q t =>
      ⟨Seed.foldTest (coordinates u k) (r.feed u i k) j pre q t,by fin_cases j <;> rfl⟩
  | .draw _ => fun _ _ _ => ⟨Test.skip,rfl⟩
def Route.events : Events where
  ordinary u i pre q t := if h : ∃ a : Charge, slot a = t.length then
    r.test u i h.choose pre q t else r.grid u i pre q t
  sites := r.sites
theorem Route.hit (a : Charge) (other : ∀ k, a ≠ .draw k)
    (pre : Log) (q : ByteArray) (t : Log) (len : t.length = slot a) :
    issue r.events u i pre q t = (r.test u i a pre q t).val := by
  have no : ¬ ∃ k, drawAt k = t.length := by
    rintro ⟨k,h⟩
    exact other k (slot_injective (len.symm.trans h.symm))
  have h : ∃ b : Charge, slot b = t.length := ⟨a,len.symm⟩
  rw [issue,dite_eq_right no]
  simp only [Route.events,dite_eq_left h,slot_injective (h.choose_spec.trans len)]
theorem Route.posts (k : Fin 3) :
    Seed.Posts (coordinates u k) (r.feed u i k) (issue r.events u i) (blockAt k) :=
  fun j pre q t len => r.hit u i (.fold k j) (by simp) pre q t len
theorem Route.seed (k : Fin 3) (pre : Log) (q : ByteArray) (t : Log) (len : t.length = seedAt k) :
    issue r.events u i pre q t = Seed.jointSeedPlan u i pre q t :=
  r.hit u i (.seed k) (by simp) pre q t len
end
end Packed674.Columns14.Policy
end
end
section
section
open scoped Classical
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Policy.potential bindingCost Input.beforeEmit semXIR PackedTable.keys Balanced.Table.complete Input.AllVisible
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
theorem Receipt.nonempty {L : Log} {vk c : Digest} {pi : Proof} (h : Receipt L vk c pi) :
    L ≠ [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := h
  exact List.ne_nil_of_mem q
def Selected (e : Policy.Events) (L : Log) (u : Assignment keys) : Prop :=
  (∀ i, (Future.book (Policy.plans e (Table.complete L u) i) L).failed = false) ∧
  Domain.Good (Table.complete L u)
def RowsRecovered (L : Log) (pi : Proof) : Prop :=
  ∃ (front : Proof) (T₀ T₁ T₂ : Tup E2 4) (exec : BEEP.Execution),
    Front.expand pi = some front ∧
    Grid.Compact.good Compact.columns liveLay (hdrView P17B (hdrBytesB front))
      (recover (extend (extract T₀))) ∧ Input.Facts pi L exec T₀ T₁ T₂
theorem recovered_of_rows (e : Policy.Events) (vk : Digest)
    (rows : ∀ L c pi, L.length ≤ logCap → ¬ (BadOff L ∨ Packed674.Late.Bad L) →
      ¬ FullBad L → isS pi = true → Cert.isB pi = true → V.flagB = true → Executed L vk c pi →
      ∃ a : ∀ k, Input.Visibility L pi k,
        (bindingCost Binding.retro L < 1 → ∀ u, Input.AllVisible a u → Selected e L u → RowsRecovered L pi)) :
    Recovered (fun L => BadOff L ∨ Packed674.Late.Bad L)
      (Policy.potential e (bindingCost Binding.retro)) vk := by
  intro L c pi cap no clean budget signed tagged flag ok
  obtain ⟨a,run⟩ := rows L c pi cap no clean signed tagged flag (ok.executed clean)
  obtain ⟨cost,u,outside,live,good⟩ := Policy.choose (e := e) (L := L) ok.nonempty budget _ (Input.visibility_loss a ok.2.1)
  have vis : Input.AllVisible a u := by
    by_contra h
    apply outside
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,h⟩
  obtain ⟨front,T₀,T₁,T₂,exec,expanded,valid,facts⟩ := run cost u vis ⟨live,good⟩
  exact ⟨front,T₀,expanded,valid,facts.first.degree,
    fun dom => facts.run ok.1 (List.length_pos_iff.mpr ok.nonempty) clean dom⟩
end Packed674.Columns14
end
section
namespace Packed674.Columns14.Policy
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine Layer PackedTable Table Adaptive.DensePruning LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue
variable {L : Log} {k : Fin 3} {v : Wire.State} {b : BEEP.Block} {W : BEEP.Weight}
  {P : E2[X]} {u : Assignment keys} {r : Route} {j : Fin L.length}
structure Posted (r : Route) (u : Assignment keys) (L : Log) (j : Fin L.length)
    (k : Fin 3) (v : Wire.State) (b : BEEP.Block) (W : BEEP.Weight) : Prop where
  root : RootEntry (tree k) L v.1.1 j
  seeded : ∃ c : Packed674.Wire.Cursor, ∃ t,
    c.k + 40 ≤ c.pi.size ∧ ¬ IsMerkleSize b.seed.query.size ∧
    b.seed.query = Wire.seedQuery c ∧ Wire.seedRoot c = v.1.1 ∧
    History L b.seed.query t ∧ t.length = seedAt k
  rounds : ∃ c d : Packed674.Wire.Cursor, ∃ ss t,
    c.pending = .empty ∧ b.Layout L c d ss ∧ History L b.first.segment.query t ∧
    t.length = blockAt k ∧ ∀ i, ∀ hr : ¬ Repeats 16 (coordinates u k),
      Seed.Reads (coordinates u k) (r.feed u i k) b.first.segment.query t
        (Seed.initialLayer k (coordinates u k) (rowsBefore L k (j.val+1) v.1.1)
          W v.2.1.toE2 b.first.data.cs (chartAt u k i hr)) b.first.data.cs L
theorem Posted.assigned (h : Posted r u L j k v b W) (clean : ¬FullBad L)
    (good : Domain.Good u) (R : ↥(Charts.choices (coordinates u k))) :
    let hr := good.2.2.2 k
    let i := (mask_slot k hr).some R
    let data := rowsBefore L k (j.val+1) v.1.1
    Seed.JointAssigned (coordinates u k) data L (plans r.events u i)
      (Seed.initialLayer k (coordinates u k) data W v.2.1.toE2 b.first.data.cs R.val) b := by
  let hr := good.2.2.2 k
  let i := (mask_slot k hr).some R
  let g := issue r.events u i
  obtain ⟨c,t,size,sep,query,root,hist,len⟩ := h.seeded
  have entry := h.root
  rw [← root] at entry
  have seed := Seed.planned_joint_seed u clean size sep query hist entry rfl
    ⟨u,good,rfl⟩ hr R g (fun pre => r.seed u i k pre _ _ len)
  rw [root] at seed
  obtain ⟨a,d,ss,t',empty,layout,walk,count,ready⟩ := h.rounds
  have post := r.posts u i k
  rw [← count] at post
  have reads := ready i hr
  simp only [i,chartAt_slot] at reads
  exact ⟨seed,Seed.rounds_assigned _ clean empty layout walk post reads⟩
theorem Posted.recover (h : Posted r (Table.complete L u) L j k v b W)
    (sel : Selected r.events L u) (clean : ¬FullBad L)
    (eq : Seed.Equations L k v b W P) (deg : P.natDegree ≤ Seed.degree k)
    (large : Seed.threshold k + 21 ≤
      (sites k (L.take (j.val+1)) v.1.1 (coordinates (Table.complete L u) k) b.challenges P).card)
    (visible : Packet.HiddenOK k (L.take (j.val+1)) L v.1.1 (Table.complete L u) b P) :
    let x := coordinates (Table.complete L u) k
    let T := Seed.select x (rowsBefore L k (j.val+1) v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.Matches k L (L.take (j.val+1)) v.1.1 b.challenges P T x := by
  let a := Table.complete L u
  let hr := sel.2.2.2.2 k
  let ix (R : Finset (Position k)) : Fin (maskLimit a) :=
    if e : R ∈ Charts.choices (coordinates a k) then (mask_slot k hr).some ⟨R,e⟩ else primary a
  refine Seed.recover_rows eq deg clean (completed_points L u k) hr large visible
    (fun R => plans r.events a (ix R)) (fun R _ => sel.1 _) ?_
  intro R mem
  rw [show ix R = (mask_slot k hr).some ⟨R,mem⟩ by unfold ix; exact dite_eq_left mem]
  exact h.assigned clean sel.2 ⟨R,mem⟩
end
end Packed674.Columns14.Policy
end
section
namespace Packed674.Columns14.Policy
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine Layer PackedTable Table Adaptive.DensePruning LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue
open Finset Machine.Future
theorem quota {e : Events} {u : Assignment keys} {L pre tail t : Log}
    {k : Fin 3} {state a last : Digest} {nonce : ByteArray} {ps : List Nat}
    (clean : ¬FullBad L) (sel : Selected e L u)
    (hist : History L (digestBytes state ++ nonce) t) (len : t.length = drawAt k)
    (sep : ¬ IsMerkleSize (digestBytes state ++ nonce).size)
    (eq : L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
    (draw : (Reader.draw (tree k) state nonce).runLog L = some (some (ps,last)))
    (S : Finset (Position k)) (extra : Finset Nat)
    (small : extra.card ≤ Binding.truncHitWeight (tree k).idx pre)
    (posted : e.sites (Table.complete L u) k pre (digestBytes state ++ nonce) t = S.image Fin.val ∪ extra)
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra) :
    Seed.threshold k + 21 ≤ S.card := by
  let v := Table.complete L u
  let i := primary v
  let p := plans e v i
  have live : (book p L).failed = false := sel.1 i
  obtain ⟨ne,issued⟩ := hist.issued clean (issue e v i) eq sep
  rw [show i = primary v from rfl,draw_hit e v k pre t _ len,posted] at issued
  have miss : (S \ ((List.finRange _).filter (fun _ => true)).toFinset).card ≤ slack (tree k) := by
    have sub : S ⊆ ((List.finRange _).filter (fun _ => true)).toFinset :=
      fun j _ => List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,rfl⟩)
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]; exact Nat.zero_le _
  rw [eq] at clean draw live
  fin_cases k
  · exact (Draw.draw_quota (p := p) S extra _ small _ miss ne clean live draw issued covered).1
  · exact (Future.draw_quota (p := p) (k := 1) S extra _ small _ miss ne clean live draw issued covered).1
  · exact (Future.draw_quota (p := p) (k := 2) S extra _ small _ miss ne clean live draw issued covered).1
end
end Packed674.Columns14.Policy
end
end
section
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {v : Proof} {p : Nat} {s : Digest}
theorem At.prev (a : At L v (p+1) s) :
    ∃ d, fmPrev (target v) zeroDL L p = some d ∧ (target v p d,s) ∈ L := by
  have h := a.answer
  rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,found⟩ := h
  obtain ⟨⟨q,x⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some eq
  simp only [decide_eq_true_eq] at same
  change q = target v p d at same
  subst q
  exact ⟨d,hd,List.mem_of_find?_eq_some eq⟩
theorem size_target (v : Proof) (p : Nat) (s : Digest) :
    (digestBytes s ++ piece v (span p)).size ≤ queryCap := by
  have limit := (span_valid p).2.2
  have h : (digestBytes s).size = 32 := s.size_toArray
  rw [ByteArray.size_append,h,piece,ByteArray.size_extract]
  unfold queryCap
  omega
variable {L t : Log} {v : Proof} {p : Nat} {s : Digest}
structure Trail (L : Log) (v : Proof) (t : Log) (p : Nat) (s : Digest) : Prop where
  len : t.length = p
  last : ∃ q, t.head? = some (q,s)
  data : ∀ i < p, ∃ d a, t.reverse[i]? = some (target v i d,a) ∧ fmAns (target v) zeroDL L i = some a
attribute [local irreducible] span
theorem At.trail (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ Trail L v t p s := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      refine ⟨_,.start mem ver (size_target v 1 s),rfl,⟨_,rfl⟩,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨d,s,rfl,a.answer⟩
    | succ p =>
      obtain ⟨t,h,tr⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      refine ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ tr.len,⟨_,rfl⟩,?_⟩
      intro i hi
      rw [List.reverse_cons]
      by_cases lt : i < p+1
      · rw [List.getElem?_append_left (by rw [List.length_reverse,tr.len]; exact lt)]
        exact tr.data i lt
      · have : i = p+1 := by omega
        subst i
        refine ⟨d,s,?_,a.answer⟩
        rw [List.getElem?_append_right (by rw [List.length_reverse,tr.len]),List.length_reverse,
          tr.len,Nat.sub_self]; rfl
theorem Trail.pieces {R : Log} {w : Proof} {q : Nat} {d : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (lo : 0 < i) (hi : i < p) :
    piece v (span i) = piece w (span i) := by
  obtain ⟨x,y,h,_⟩ := a.data i hi
  obtain ⟨z,u,g,_⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  have eq := g.1
  rw [target,target,ite_eq_right lo.ne',ite_eq_right lo.ne'] at eq
  exact (previous_eq eq).2
variable {L t : Log} {p : Nat} {s : Digest} {v : Proof}
    {k : Fin 3} {b : BEEP.Block} {c u : Packed674.Wire.Cursor} {ss : Array Packed674.Sample}
theorem At.trail_for (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (buf : ByteArray) (cap : (digestBytes s ++ buf).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ buf) t ∧ Trail L v t p s := by
  obtain ⟨t,h,tr⟩ := a.trail ver
  have two : 2 ≤ t.length := tr.len.symm ▸ hp
  refine ⟨t,?_,tr⟩
  rw [target,ite_eq_right a.pos.ne'] at h
  generalize eq : digestBytes s ++ piece v (span p) = q at h
  cases h with
  | start => simp at two
  | next past mem _ =>
    rw [(previous_eq eq).1] at cap ⊢
    exact .next past mem cap
theorem At.fold_history (a : At L v (Policy.blockAt k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c u ss) :
    ∃ t, History L b.first.segment.query t ∧ Trail L v t (Policy.blockAt k) c.st := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := layout
  obtain ⟨x,n,hx,hn,e,_⟩ := h.payload
  rw [e,empty,ByteArray.empty_append]
  apply a.trail_for (by fin_cases k <;> decide) ver
  rw [ByteArray.size_append,ByteArray.size_append,hx,hn,
    show (digestBytes c.st).size = 32 from c.st.size_toArray]
  decide
variable {L t : Log} {q : ByteArray} {n p m : Nat} {s d : Digest} {v : Proof}
theorem prior_at (clean : ¬FullBad L) (a : At L v (p+1+1) d) (h : (digestBytes s,d) ∈ L) :
    At L v (p+1) s := by
  obtain ⟨z,e,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem h rfl)
  change target v (p+1) z = digestBytes s at eq
  rw [target,ite_eq_right (Nat.succ_ne_zero _)] at eq
  have same := (previous_eq (eq.trans (ByteArray.append_empty (b := digestBytes s)).symm)).1
  subst s
  exact ⟨a.unique,by omega,e⟩
theorem at_draw (clean : ¬FullBad L) {x : Draw n} (fin : BEEP.Finish L q d x)
    (a : At L v (p+n) d) (i : Fin n) : At L v (p+i.val+1) (x i) := by
  induction n generalizing p q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [BEEP.Finish] at fin
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero =>
        have e := fin.2
        rw [BEEP.Finish] at e
        have h : digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty := by rw [e]
        rw [(previous_eq h).1]
        exact a
      | succ n =>
        have h := ih (p := p+1) fin.2 (by rwa [show p+1+(n+1) = p+(n+1+1) by omega]) 0
        have g := fin.2
        rw [BEEP.Finish] at g
        exact prior_at clean h g.1
    | succ i =>
      have h := ih (p := p+1) fin.2 (by rwa [show p+1+n = p+(n+1) by omega]) i
      rw [Fin.val_succ,show p+(i.val+1)+1 = p+1+i.val+1 by omega]
      exact h
theorem Trail.drawsAt (h : Trail L v t m s) (clean : ¬FullBad L) {x : Draw n}
    (fin : BEEP.Finish L q d x) (a : At L v (p+n) d) (hi : p+n ≤ m) :
    Machine.Chain.drawsAt t p n = x := by
  funext i
  obtain ⟨z,u,hz,hu⟩ := h.data (p+i.val) (by omega)
  have e : u = x i := Option.some.inj (hu.symm.trans (at_draw clean fin a i).answer)
  rw [Machine.Chain.drawsAt,hz,e]
  rfl
theorem Trail.seedBuffer (h : Trail L v t m s) (hi : p+30 < m) :
    Machine.Chain.seedBuffer t p = (piece v (span (p+30))).extract 0 96 := by
  obtain ⟨z,u,hz,_⟩ := h.data (p+30) hi
  rw [Machine.Chain.seedBuffer,hz,Option.getD_some,target,ite_eq_right (by omega)]
  have hs : (digestBytes z).size = 32 := z.size_toArray
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
variable {L t : Log} {q : ByteArray} {p m : Nat} {s : Digest} {v : Proof}
variable {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
theorem Trail.samplesAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (buf : (piece v (span (p+30))).extract 0 96 = u.pending) :
    Machine.Chain.samplesAt t p = initial.2 := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture run anchor
  rw [Machine.Chain.samplesAt,h.drawsAt clean fin a hi.le,h.seedBuffer hi,buf,samples]
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
def rootAt (t : Log) (k : Fin 3) : Digest :=
  let q := queryAt t (Policy.seedAt k)
  win q (q.size-40)
def dataAt (pre t : Log) (k : Fin 3) := seedData k pre (rootAt t k)
theorem Trail.seed_query (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    queryAt t p = Packed674.Wire.seedQuery c := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture run anchor
  obtain ⟨z,d,hz,hd⟩ := h.data p (by omega)
  have he : d = seg.draw 0 := Option.some.inj (hd.symm.trans (at_draw clean fin a 0).answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨p,hz⟩))
  have sub : (target v p z,d) ∈ L := by rw [eq]; exact List.mem_append_left _ mem
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,hz,Option.getD_some]
  exact (congrArg Prod.fst (List.inj_on_of_nodup_map nd sub fin.1 he)).trans query
theorem Trail.rootAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Transcript.rootAt t k = initial.1 := by
  have size := (Packed674.Wire.seed_logged seed.source.1).1
  simp only [Transcript.rootAt,h.seed_query clean hi seed a eq hist,Packed674.Wire.seed_suffix c size,
    Packed674.Wire.seed_root seed.source.1]
def sampleOffset : Fin 3 → Nat := ![5840,6912,12040]
def virtualSamples : Fin 3 → Nat := ![880,7960,13088]
theorem sample_span (k : Fin 3) :
    (span (Policy.seedAt k+30)).1 = virtualSamples k ∧ 96 ≤ (span (Policy.seedAt k+30)).2 := by
  fin_cases k <;> decide +kernel
variable {π v front : Proof} {L t : Log} {m : Nat} {s : Digest} {k : Fin 3}
    {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
theorem sample_piece (h : View π front v) (k : Fin 3) :
    (piece v (span (Policy.seedAt k+30))).extract 0 96 =
      π.extract (sampleOffset k) (sampleOffset k + 96) := by
  have fit : virtualSamples k + 96 ≤ v.size := by
    rw [h.size]
    apply le_trans _ h.hp
    fin_cases k <;> decide
  obtain ⟨eq,size⟩ := sample_span k
  rw [piece,eq,ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  fin_cases k
  · exact h.seed 5840 5936 (by decide) (by decide) (by decide)
  · exact h.disk 6912 7008 (by decide) (by decide) (by decide)
  · exact h.disk 12040 12136 (by decide) (by decide) (by decide)
theorem Trail.seed_samples (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : Policy.seedAt k+30 < m) (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (buf : u.pending = π.extract (sampleOffset k) (sampleOffset k+96)) :
    Machine.Chain.samplesAt t (Policy.seedAt k) = initial.2 :=
  h.samplesAt clean hi seed a ((sample_piece view k).trans buf.symm)
end
end Packed674.Columns14.Transcript
end
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Machine.Chain (frozen_sub capped_entry Base)
open PackedTable Table
theorem target_separate {v : Proof} (hv : 17888 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    ¬ IsMerkleSize (target v p s).size := by
  apply not_merkle_of_aligned
  obtain ⟨_,div,cap⟩ := span_valid p
  rw [target,ite_eq_right hp.ne',ByteArray.size_append,
    show (digestBytes s).size = 32 from s.size_toArray,piece,ByteArray.size_extract]
  omega
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}
theorem Trail.frozen (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j) :
    frozenPrefix pre (Transcript.rootAt t k) = L.take (j.val+1) := by
  rw [h.rootAt clean hi seed a eq hist]
  refine frozen_sub entry eq ?_
  obtain ⟨d,mem⟩ := queryAt_mem (t := t) (p := Policy.seedAt k) (by rw [h.len]; omega)
  rw [h.seed_query clean hi seed a eq hist] at mem
  obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp (hist.sub _ mem)
  have size := (Packed674.Wire.seed_logged seed.source.1).1
  obtain ⟨x,y,hxy⟩ := entry.query
  have large : i < L.length := by rw [eq,List.length_append]; omega
  have get' : L[i].1 = Packed674.Wire.seedQuery c := by simp only [eq,List.getElem_append_left lt,get]
  have present : ((tree k).pair 1 x y,Packed674.Wire.seedRoot c) ∈ L := by
    rw [← Packed674.Wire.seed_root seed.source.1]
    exact List.mem_iff_getElem.mpr ⟨j.val,j.isLt,hxy⟩
  have early := Packed674.Wire.seed_before c size (capped_entry hist mem) clean ⟨i,large⟩ get' present
  rw [← Packed674.Wire.seed_root seed.source.1] at early
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp early
  rw [List.length_take] at hz
  change z < min i L.length at hz
  rw [List.getElem_take] at hget
  have same := congrArg Fin.val (entry.unique ⟨z,by omega⟩ (congrArg Prod.snd hget))
  change z = j.val at same
  omega
theorem Trail.dataAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1) :
    Transcript.dataAt pre t k = rowsBefore L k r initial.1 := by
  funext i
  unfold Transcript.dataAt seedData rowsBefore
  rw [h.frozen clean hi seed a eq hist entry,h.rootAt clean hi seed a eq hist,cut]
def layerBase {u : Assignment keys} (i : Fin (maskLimit u)) (k : Fin 3)
    (input : Log → Weight × E2) : Base (coordinates u k) := fun pre _ t =>
  let x := coordinates u k
  let R := if hr : ¬ Repeats 16 x then chartAt u k i hr else ∅
  Seed.initialLayer k x (dataAt pre t k) (input t).1 (input t).2 (samplesAt t (Policy.seedAt k)).toList R
theorem post_layer {seedCur endSeed cur last : Packed674.Wire.Cursor} {b : BEEP.Block}
    {st : Packed674.Wire.State} {u : Assignment keys} {r : Policy.Route}
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (hv : 17888 ≤ v.size) (seed : Seeded L k (st.1.1,st.1.2) seedCur endSeed)
    (pin : b.seed.query = Packed674.Wire.seedQuery seedCur)
    (seedAt : At L v (Policy.seedAt k+30) endSeed.st)
    (foldAt : At L v (Policy.blockAt k) cur.st) (empty : cur.pending = .empty)
    {ss : Array Packed674.Sample} {y : FE2} (fold : Folded L k st cur last b ss y)
    (entry : RootEntry (tree k) L st.1.1 j)
    (f : Log → Weight × E2) (W : Weight)
    (feed : ∀ i, r.feed u i k = seedFeed (coordinates u k) (Policy.seedAt k) (layerBase i k f))
    (readSamples : ∀ t, Trail L v t (Policy.blockAt k) cur.st →
      samplesAt t (Policy.seedAt k) = st.1.2)
    (value : ∀ t, Trail L v t (Policy.blockAt k) cur.st → History L b.first.segment.query t →
      f t = (W,st.2.1.toE2)) : Policy.Posted r u L j k st b W := by
  have layout := fold.layout
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture seed.source.1 seed.source.2
  have a : At L v (Policy.seedAt k+1) (seg.draw 0) := at_draw clean fin seedAt 0
  obtain ⟨z,prev,mem⟩ := a.prev
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change target v (Policy.seedAt k) z = seg.query at same
  obtain ⟨t,hist,tr⟩ := At.trail (p := Policy.seedAt k) (s := z) (L := L) (v := v)
    ⟨a.unique,by fin_cases k <;> decide,prev⟩ ver
  rw [same,query,← pin] at hist
  have high : Policy.seedAt k+30 < Policy.blockAt k := by fin_cases k <;> decide
  refine ⟨entry,⟨seedCur,t,(Packed674.Wire.seed_logged seed.source.1).1,?_,pin,
    (Packed674.Wire.seed_root seed.source.1).symm,hist,tr.len⟩,?_⟩
  · rw [pin,← query,← same]
    exact target_separate hv (by fin_cases k <;> decide) _
  obtain ⟨w,walk,trail⟩ := foldAt.fold_history ver empty layout
  refine ⟨cur,last,st.1.2,w,empty,layout,walk,trail.len,?_⟩
  intro i hr pre tail eq prior
  rw [feed]
  simp only [seedFeed,layerBase,dite_eq_left hr,trail.dataAt clean high.le seed seedAt eq prior entry rfl,
    value w trail walk,readSamples w trail,fold.input]
end
end Packed674.Columns14.Transcript
end
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Machine.Chain (digestAt pairAt challengesAt delta)
open Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {m p : Nat} {s : Digest} {v : Proof}
theorem Trail.digestAt (h : Trail L v t m s) (hi : p < m) {d : Digest}
    (a : fmAns (target v) zeroDL L p = some d) : Machine.Chain.digestAt t p = d := by
  obtain ⟨z,u,hz,hu⟩ := h.data p hi
  rw [Machine.Chain.digestAt,hz,Option.getD_some]
  exact Option.some.inj (hu.symm.trans a)
theorem Trail.pairAt (h : Trail L v t m s) (hi : p+1 < m) {ab : FE2 × FE2}
    (a : Queried L v p ab) : Machine.Chain.pairAt t p = ab := by
  obtain ⟨d,e,hd,he,ha,hb⟩ := a
  rw [Machine.Chain.pairAt,h.digestAt (by omega) hd,h.digestAt hi he]
  exact Prod.ext (FE2.toE2_injective ha) (FE2.toE2_injective hb)
theorem Trail.challengesAt (h : Trail L v t m s) (hi : p+17 ≤ m)
    {cs : Array (FE2 × FE2)} (a : Captured L v p cs) : Machine.Chain.challengesAt t p = cs := by
  apply Array.ext
  · rw [Machine.Chain.challengesAt,Array.size_ofFn,a.1]
  intro i _ hi'
  let j : Fin 4 := ⟨i,by rw [← a.1]; exact hi'⟩
  have small : delta j.val ≤ 15 := by generalize j = j'; fin_cases j' <;> decide
  have e := h.pairAt (p := p+delta j.val) (by omega) (a.2 j)
  simp only [Machine.Chain.challengesAt,Array.getElem_ofFn]
  exact e.trans (getElem!_pos cs i hi')
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
    {j : Fin L.length} {root : Digest} {b : BEEP.Block} {st z : Packed674.Wire.State} {e : Early}
def highAt (t : Log) (l : Fin 3) := (queryAt t (Policy.seedAt l)).extract 32 96
theorem Trail.highAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt l+30 ≤ m)
    (seed : ∃ i w, Folded L k st c i e.block e.ss e.y ∧
      Packed674.Wire.Success L (Packed674.Wire.takeBytes 64) i e.high w ∧ Seeded L l z.1 w e.request.cursor)
    (a : At L v (Policy.seedAt l+30) e.request.cursor.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Transcript.highAt t l = e.high := by
  obtain ⟨i,w,fold,read,run⟩ := seed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,sz,hw⟩ := Packed674.Wire.take_ok read
  have pen : w.pending = e.high := by rw [hw]; exact (congrArg (· ++ e.high) empty).trans ByteArray.empty_append
  have size : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [Transcript.highAt,h.seed_query clean hi run a eq hist,Packed674.Wire.seedQuery,
    ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pen]
  change ((e.high ++ _) ++ _).extract 0 64 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
def messageAt (k : Fin 3) (x : Position k → Word) (pre t : Log) : Tup E2 4 :=
  Seed.select x (dataAt pre t k) (samplesAt t (Policy.seedAt k)).toList
attribute [local irreducible] Seed.select rowsBefore samplesAt dataAt
theorem Trail.messageAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1)
    (x : Position k → Word) (samples : Machine.Chain.samplesAt t (Policy.seedAt k) = initial.2) :
    Transcript.messageAt k x pre t = Seed.select x (rowsBefore L k r initial.1) initial.2.toList := by
  rw [Transcript.messageAt,h.dataAt clean hi seed a eq hist entry cut,samples]
end
end Packed674.Columns14.Transcript
end
end
section
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (connected)
set_option maxRecDepth 20000
variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}
theorem connected_schedule : connected schedule := by decide +kernel
theorem contiguous {i : Nat} (hi : i+1 < 325) :
    (span i).1 + (span i).2 = (span (i+1)).1 := by
  have bound : i+1 < schedule.length := by rw [lengths]; exact hi
  have left : i < schedule.length := by omega
  have right : i < schedule.tail.length := by rw [List.length_tail]; omega
  have mem : (span i,span (i+1)) ∈ schedule.zip schedule.tail := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip,List.getElem_tail,span,span,List.getD_eq_getElem _ _ left,
      List.getD_eq_getElem _ _ bound]
  exact eq_of_beq (List.all_eq_true.mp connected_schedule _ mem)
theorem Trail.prefix (a : Trail L v t p s) (b : Trail R w t q d)
    (i : Nat) (hi : i ≤ p) (bound : i < 325) :
    v.extract 0 (span i).1 = w.extract 0 (span i).1 := by
  induction i with
  | zero => rw [show span 0 = (0,0) by unfold span; rfl]; simp
  | succ i ih =>
    cases i with
    | zero => rw [show span 1 = (0,840) by unfold span; rfl]; simp
    | succ i =>
      have prev := ih (by omega) (by omega)
      have data := a.pieces b (i := i+1) (by omega) hi
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
        Nat.max_eq_right (Nat.le_add_right ..),contiguous bound] at eq
      exact eq
theorem Trail.answer (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i < p) :
    fmAns (target v) zeroDL L i = fmAns (target w) zeroDL R i := by
  obtain ⟨x,y,h,hx⟩ := a.data i hi
  obtain ⟨z,u,g,hz⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  rw [hx,hz,g.2]
theorem Trail.state (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i ≤ p) {x y : Digest} (h : At L v i x) (g : At R w i y) : x = y := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ h.pos)
  | succ i =>
    have eq := a.answer b (i := i) hi
    exact Option.some.inj (h.answer.symm.trans (eq.trans g.answer))
theorem Trail.front_eq (a : Trail L v t p s) (b : Trail R w t q d)
    (view : View π front v) (otherView : View ρ other w) (hi : 203 ≤ p) : front = other := by
  have pre := a.prefix b 203 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 6984 = w.extract 0 6984 at pre
  have sub (x y : Nat) (hx : x ≤ y) (hy : y ≤ 6984) : v.extract x y = w.extract x y := by
    have eq := congrArg (fun z : Proof => z.extract x y) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hy,Nat.min_eq_right hy] using eq
  have head := sub 0 840 (by decide) (by decide)
  rw [view.header,otherView.header] at head
  have body := sub (840+136) (6848+136) (by decide) (by decide)
  rw [view.body 840 6848 le_rfl (by decide) le_rfl,
    otherView.body 840 6848 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) head body
  rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 840),Nat.max_eq_right (by decide : 840 ≤ 6848)] at eq
  rw [← view.hf,ByteArray.extract_zero_size,show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq
theorem Trail.seen (a : Trail L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At L v (i+1) x) : Seen t x := by
  obtain ⟨z,u,g,hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_,List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,g⟩)⟩
structure FrontData (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Packed674.Wire.Cursor) (last : NS) (r : Compact.Result),
    Trail L v t p s ∧ View π front v ∧ (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At L v 32 u.st ∧ u.pending = π.extract 5840 5936 ∧ At L v 203 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
    Compact.capture Compact.eval (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some (r,[]) ∧
    cl = r.claim (hdrView P17B (hdrBytesB front))
theorem FrontData.unique {x y : FClaim} (a : FrontData t p x) (b : FrontData t p y)
    (hi : 203 ≤ p) : x = y := by
  obtain ⟨L,v,π,front,s,u,last,dot,tr,view,⟨q,h⟩,clean,initialFact,buf,stop,drive,read,rfl⟩ := a.source
  obtain ⟨R,w,ρ,other,d,j,z,dt,ts,vs,⟨r,g⟩,ok,start,bj,fin,drv,res,rfl⟩ := b.source
  have same := tr.front_eq ts view vs hi
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.prefix ts 203 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 6984 = w.extract 0 6984 at pre
  have msg : u.pending = j.pending := by
    rw [buf,bj,← view.seed 5840 5936 (by decide) (by decide) (by decide),
      ← vs.seed 5840 5936 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 880 976) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_right (by decide : 976 ≤ 6984),
      Nat.min_eq_left (by decide : 976 ≤ 6984)] using eq
  have beginEq : Front.startState u = Front.startState j := by rw [Front.startState,Front.startState,seed,msg]
  have left := (Front.drive_replay front h clean (tr.seen hi stop) drive).2
  have right := (Front.drive_replay front g ok (ts.seen hi fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq,right] at eq
  simp [k,OProg.runLog] at eq
  subst z
  rw [read,Option.some.injEq,Prod.mk.injEq] at res
  rw [res.1]
end
end Packed674.Columns14.Transcript
end
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (digestAt)
open Packed674.Wire
def firstWeightAt (t : Log) : Weight × E2 :=
  if h : ∃ cl, FrontData t t.length cl then
    let r := Packed674.Wire.fieldOf (digestAt t 203)
    (initialWeight h.choose r, firstBatch h.choose.v.toE2 ((queryAt t 203).extract 32 80) r)
  else (0,0)
variable {L t : Log} {π front v : Proof} {n : Nat} {s d st : Digest} {q : ByteArray}
  {initial : Digest × Array Packed674.Sample} {u : Cursor} {last : NS} {r : Compact.Result}
  {e : Execution} {eq : Equation}
theorem first_seed (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ front.extract 0 840,st) ∈ L)
    (seeded : Success L (Packed674.Wire.seed .first) {pi := π,st,k := Front.packedSize,path := Front.packedSize+13768} initial u) :
    At L v 32 u.st ∧ u.pending = π.extract 5840 5936 := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 840,st) ∈ L
    rwa [h.header]) sf.header
  have q : Packed674.Wire.seedQuery {pi := π,st,k := Front.packedSize,path := Front.packedSize+13768} =
      digestBytes st ++ piece v (840,40) := by
    simp only [Packed674.Wire.seedQuery,Front.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 5800 ≤ 5800+32),Nat.max_eq_right (by decide : 5800+32 ≤ 5800+40)]
    exact congrArg (digestBytes st ++ ·) (h.seed 5800 5840 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨seed _ sf.seed beginAt,bp⟩
theorem first_weight (tr : Trail L v t n s) (hi : 204 ≤ n) (hist : History L q t)
    (clean : ¬FullBad L) (view : View π front v)
    (seedAt : At L v 32 u.st) (buf : u.pending = π.extract 5840 5936)
    (stop : At L v 203 last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true)
    (cap : Compact.capture Compact.eval (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some (r,[]))
    (empty : last.buf.isEmpty = true)
    {i : Cursor} (run : Reader.Run L i
      u {u with st := last.st,pending := last.buf} (r.outputs (hdrView P17B (hdrBytesB front))).1 initial eq e)
    (history : HistoryAt L v π e) :
    let x := hdrView P17B (hdrBytesB front)
    firstWeightAt t = (initialWeight (r.claim x) eq.lambda.toE2,
      (Reader.start initial (r.outputs x).1 e.answers eq.lambda).target.toE2) := by
  intro x
  have fd : FrontData t t.length (r.claim x) := by
    rw [tr.len]
    exact ⟨L,v,π,front,s,u,last,r,tr,view,⟨q,hist⟩,clean,seedAt,buf,stop,drive,cap,rfl⟩
  have ex : ∃ cl, FrontData t t.length cl := ⟨_,fd⟩
  obtain ⟨z,a,get,ans⟩ := tr.data 203 hi
  have same : a = e.v.st := Option.some.inj (ans.symm.trans history.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨203,get⟩))
  obtain ⟨_,read,_,field,_⟩ := group_ok run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have msg : target v 203 z = (groupSeg e.u e.v).query :=
    congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read same)
  obtain ⟨_,content,sz,hu⟩ := take_ok run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have payload : (groupSeg e.u e.v).query.extract 32 80 = e.answers := by
    rw [groupSeg,ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
  rw [firstWeightAt,dite_eq_left ex,ex.choose_spec.unique fd (by rw [tr.len]; omega),
    queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  simp only [msg,same,field,payload,Compact.Result.outputs_eq]
  exact Prod.ext rfl (initialBatch _ _ _).symm
end
end Packed674.Columns14.Transcript
end
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery
open Machine.Chain (morePos expand_pos draw_pos rowInputs rowInputs_eq row_slices
  absorbed absorbed_group challengesAt)
variable {L t : Log} {p m : Nat} {s : Digest} {v : Proof} {l : Layer} {a d : Digest}
    {nonce : ByteArray} {ps : List Nat}
def drawPos (l : Layer) (x : Draw (extra l+1)) :=
  let b := digestBytes (x 0)
  morePos l (Fin.tail x) (l.positions (b.extract 0 16 ++ b.extract 24 32) 4)
theorem readDraw (h : (Reader.draw l a nonce).runLog L = some (some (ps,d))) :
    ∃ x : Draw (extra l+1), BEEP.Finish L (digestBytes a ++ nonce) d x ∧ drawPos l x = ps := by
  cases l
  · simp only [Reader.draw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
    split at h
    · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
      split at hr
      · obtain ⟨r,he,hr⟩ := bind_inv hr
        change some (some r) = some (some (ps,d)) at hr
        cases hr
        obtain ⟨x,fin,eq⟩ := expand_pos he
        refine ⟨consDraw b x,finish_cons hb fin,?_⟩
        simp only [drawPos,consDraw]
        exact eq
      · cases hr
    · cases h
  · exact draw_pos (l := .middle) h
  · exact draw_pos (l := .last) h
def positionsAt (t : Log) (p : Nat) (l : Layer) := drawPos l (drawsAt t p (extra l+1))
theorem Trail.positionsAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+(extra l+1) ≤ m)
    (endAt : At L v (p+(extra l+1)) d) (run : (Reader.draw l a nonce).runLog L = some (some (ps,d))) :
    Transcript.positionsAt t p l = ps := by
  obtain ⟨x,fin,eq⟩ := readDraw run
  rw [Transcript.positionsAt,h.drawsAt clean fin endAt hi,eq]
theorem firstRows_eq {root : Digest} {cs : Array (FE2 × FE2)} {c : Cursor}
    {rows out : Array Packed674.Sample} (x : Position 0 → Word)
    (consistent : ∀ j : Position 0, ∀ z, (Layer.first.point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Reader.Evidence14 root L cs ps c rows out) :
    rowInputs x cs ps (c.pi.extract c.k (c.k+ps.length*256)) rows = out := by
  induction ev with
  | done => rfl
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp : p < domainSize 0 := op.1
    have hy := consistent ⟨p,hp⟩ _ read
    have hr : row = c.pi.extract c.k (c.k+256) := by
      simp [Reader.row14,guard] at raw
      split at raw <;> simp_all
      split at raw <;> simp_all
    obtain ⟨_,file,pos,_⟩ := Reader.row_state raw
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [file,pos] at ih
    exact ih
def rowsAt (k : Fin 3) (x : Position k → Word) (q : ByteArray) (t : Log) :=
  rowInputs x (challengesAt t (Policy.blockAt k)) (positionsAt t (Policy.drawAt k) (tree k)) (absorbed q) #[]
theorem Trail.rowsAt {k : Fin 3} {e : Early} {w : Cursor} {root : Digest}
    (h : Trail L v t m s) (clean : ¬FullBad L)
    (x : Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (cap : Captured L v (Policy.blockAt k) e.block.challenges)
    (late : Policy.blockAt k+17 ≤ m) (afterDraw : Policy.drawAt k+(extra (tree k)+1) ≤ m)
    (endAt : At L v (Policy.drawAt k+(extra (tree k)+1)) e.groupStart.st)
    (authAt : Reader.AuthAt L (tree k) root e.block.challenges #[] e.request e.rows e.groupStart)
    (grouped : Success L (group (9+Reader.draws (tree k))) e.groupStart e.r w) :
    Transcript.rowsAt k x (groupSeg e.groupStart w).query t = e.rows := by
  obtain ⟨n,auth⟩ := authAt.run
  obtain ⟨_,pos,buf,_⟩ := counters early authAt.anchor auth
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
  rw [pos] at buf
  rw [Transcript.rowsAt,h.challengesAt late cap,absorbed_group grouped,buf]
  fin_cases k
  · obtain ⟨_,_,_,_,d,ps,u,_,draw,len,ev,_,uk,up⟩ := Reader.first_auth_run auth authAt.anchor
    have read := firstRows_eq x consistent ev
    rw [up,uk,len] at read
    rw [h.positionsAt clean afterDraw endAt draw]
    exact read
  · obtain ⟨_,_,_,d,ps,u,_,draw,len,uk,up,ev⟩ := auth_rows (l := .middle) auth authAt.anchor
    have read := rowInputs_eq x early consistent ev
    rw [up,uk,len] at read
    rw [h.positionsAt clean afterDraw endAt draw]
    exact read
  · contradiction
end
end Packed674.Columns14.Transcript
end
section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {m p : Nat} {s d : Digest} {q : ByteArray} {v : Proof}
theorem Trail.through (tr : Trail L v t m s) (h : History L q t) (hp : 0 < p) (hi : p+1 ≤ m)
    (a : At L v (p+1) d) : History L (digestBytes d) (through t (p+1)) := by
  obtain ⟨z,u,hz,hu⟩ := tr.data p hi
  have eq : u = d := Option.some.inj (hu.symm.trans a.answer)
  subst u
  exact through_history h hp hz
def fourAt (t : Log) (k : Fin 3) : Four :=
  replayFour (through t (Policy.blockAt k + 17)) (Machine.Chain.samplesAt t (Policy.seedAt k)).toList
variable {L t : Log} {k : Fin 3} {b : BEEP.Block} {st : Packed674.Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2} {m o : Nat} {s : Digest} {q : ByteArray} {π front v : Proof}
theorem Trail.fourAt (tr : Trail L v t m s) (h : History L q t)
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (late : Policy.blockAt k+17 ≤ m)
    (fold : Folded L k st c u b ss y) (a : CursorAt L v π (Policy.blockAt k) o 0 c)
    (view : View π front v) (lo : 5936 ≤ o) (hi : o+816 ≤ 16840)
    (fit : Fits (Policy.blockAt k) (four (o+1048)))
    (samples : Machine.Chain.samplesAt t (Policy.seedAt k) = st.1.2) : Transcript.fourAt t k = summary b := by
  obtain ⟨_,endFold⟩ := folds_trace view fold.run lo hi fit a
  obtain ⟨prior,hist,_⟩ := a.state.fold_history ver (by simp [a.pending]) fold.layout
  have hh := tr.through (p := Policy.blockAt k+16) h (by omega) late endFold.state
  have eq := History.unique clean hh (blockLog_history fold.layout hist) rfl
  rw [Transcript.fourAt,eq,samples,← fold.input,replayFour_eq fold.layout]
def mixInput (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) (q : ByteArray) :
    MixInput :=
  let f := fourAt t k
  ⟨f.project (prior t).1,f.eval (prior t).2,
    f.d.out ++ (rowsAt k (coordinates u k) q t).toList,highFour (highAt t l)⟩
def exactInput (e : Early) (W : Weight) : MixInput :=
  ⟨BEEP.projected e.block W,e.y.toE2,e.samples,e.tail⟩
def step (a : MixInput) (k l : Fin 3) (r : E2) : Weight × E2 :=
  let n := Basis.bits l
  (transfer (lowRecode 4 n (97*2^(Input.shift k))) a.proj r a.samples,
    a.y + r * (batchPoly (Columns14.valueTerm (Input.shift k) a.high) a.samples).eval r)
def nextWeightAt (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) :=
  step (mixInput u k l prior t (queryAt t (Policy.mixAt l))) k l (Packed674.Wire.fieldOf (Machine.Chain.digestAt t (Policy.mixAt l)))
def middleWeightAt (u : Assignment keys) := nextWeightAt u 0 1 firstWeightAt
def lastWeightAt (u : Assignment keys) := nextWeightAt u 1 2 (middleWeightAt u)
variable {L t : Log} {k l : Fin 3} {st z : Reader.PartialOpening} {i j : Cursor} {c w : Cursor} {e : Early}
    {v π front : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}
def PointsOK (u : Assignment keys) (L : Log) (k : Fin 3) : Prop :=
  ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (coordinates u k j).toNat
attribute [local irreducible] fourAt rowsAt highAt
theorem Trail.mix_input (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (view : View π front v) (lo : 5936 ≤ o) (hi : o+816 ≤ 16840)
    (fit : Fits (Policy.blockAt k) (four (o+1048)))
    (a : CursorAt L v π (Policy.blockAt k) o 0 c)
    (cap : Captured L v (Policy.blockAt k) e.block.challenges)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (early : (tree k == .last) = false) (consistent : PointsOK u L k)
    (late : Policy.blockAt k+17 ≤ n) (afterDraw : Policy.drawAt k+(extra (tree k)+1) ≤ n)
    (endAt : At L v (Policy.drawAt k+(extra (tree k)+1)) e.groupStart.st)
    (afterSeed : Policy.seedAt l+30 ≤ n) (before : At L v (Policy.seedAt l+30) e.request.cursor.st)
    (samples : Machine.Chain.samplesAt t (Policy.seedAt k) = st.next.2)
    {prior : Log → Weight × E2} {W : Weight} (value : prior t = (W,st.target.toE2)) :
    mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W := by
  obtain ⟨_,_,fold,_⟩ := run.link
  have f := tr.fourAt hist clean ver late fold a view lo hi fit samples
  have high := tr.highAt clean afterSeed (z := Reader.state z) run.link before (List.append_nil _).symm hist
  have rows := tr.rowsAt clean _ early consistent cap late afterDraw endAt run.auth run.group
  rw [mixInput,f,high,value,rows]
  have claim : (summary e.block).eval st.target.toE2 = e.y.toE2 := fold.claim
  have output : (summary e.block).d.out = e.ss.toList := fold.output
  rw [claim,output,exactInput,Early.samples,Array.toList_append]
  rfl
theorem Trail.mix_data (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (hi : Policy.mixAt l < n) (atEnd : At L v (Policy.mixAt l+1) w.st) :
    queryAt t (Policy.mixAt l) = (groupSeg e.groupStart w).query ∧
    Packed674.Wire.fieldOf (Machine.Chain.digestAt t (Policy.mixAt l)) = e.r.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data _ hi
  have eq : d = w.st := Option.some.inj (ans.symm.trans atEnd.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Packed674.Wire.group_ok run.group
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Packed674.Wire.fieldOf eq).trans field⟩
theorem exactInput_step (run : Reader.EarlyAt L k l st z i j c w e) (W : Weight) :
    step (exactInput e W) k l e.r.toE2 =
      (Columns14.transmit (Input.shift k) l e.block W e.r e.samples,z.target.toE2) := by
  refine Prod.ext rfl ?_
  have shift : (if tree k == .first then 8 else 4) = Input.shift k := by fin_cases k <;> decide
  have claim := congrArg Reader.PartialOpening.target run.claim
  simp only [Reader.advanceClaim,shift] at claim
  rw [claim]
  exact (Columns14.mix_read (Input.shift k) e.r e.tail e.samples (e.y,st.terms,e.r) (fun _ _ => 0)).1.symm
theorem Trail.next_weight (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (hi : Policy.mixAt l < n) (atEnd : At L v (Policy.mixAt l+1) w.st)
    {prior : Log → Weight × E2} {W : Weight}
    (read : mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    nextWeightAt u k l prior t =
      (Columns14.transmit (Input.shift k) l e.block W e.r e.samples,z.target.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data hist clean run hi atEnd
  rw [nextWeightAt,qr,field,read]
  exact exactInput_step run W
end
end Packed674.Columns14.Transcript
end
end
