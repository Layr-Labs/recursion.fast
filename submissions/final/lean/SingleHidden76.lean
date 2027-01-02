import Mathlib.Data.Nat.Choose.Basic
import ExtractOpening76Choice
import ParentSignature
import Record76
import OpeningTrace76GridHeader
import OpeningTrace76Posted
section
section
namespace Packed674.SinglePrice
theorem hidden_choose {n b : Nat} (hn : n ≤ 2^25) (hb : 4 ≤ b) :
    n.choose b ≤ (2^24)^b := by
  have large : 2^b ≤ b.factorial := by
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ b hb ih =>
      rw [pow_succ',Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:Nat)^b by positivity)
  refine (Nat.mul_le_mul_right _ large).trans ?_
  rw [← Nat.descFactorial_eq_factorial_mul_choose,← mul_pow]
  exact (Nat.descFactorial_le_pow n b).trans (Nat.pow_le_pow_left (by omega) b)
end Packed674.SinglePrice
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open Table Layer
open Machine (tree row_agreement_bound)
open Packed674.Machine
open LatePoint (Coordinate)
open PackedTable (overlay overlay_apply)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace HiddenCount76
theorem tail (k : Fin 3) (S : Position k → Finset Coordinate) (b : Nat) (large : 4 ≤ b)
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
  · have hc := SinglePrice.hidden_choose hn large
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
end HiddenCount76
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
end
end Packed674.Opening76Domain
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open Table Layer
open Machine (tree row_agreement_bound)
open Packed674.Machine
open LatePoint (Coordinate)
open PackedTable (overlay overlay_apply)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open Auth (matchedSites)
open Route (index)
attribute [local irreducible] keys projected coordinates Table.complete
abbrev Raw := Assignment keys
theorem hidden_point (l : Layer) (L : Log) (u : Raw) (i : Fin (sites l))
    (miss : (l.point i.val).runLog L = none) :
    points (Table.complete L u) l i = points u l i := by
  cases l
  · exact hidden_coordinate 0 L u i miss
  · exact hidden_coordinate 1 L u i miss
  · exact hidden_coordinate 2 L u i miss
theorem hidden_lift (l : Layer) (S : Fin (sites l) → Finset Coordinate) (b : Nat) (large : 4 ≤ b)
    (hs : ∀ i, (S i).card ≤ 2^16) (A : Finset (Fin (sites l) → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card)
    (B : Finset Raw) (h : ∀ u ∈ B, (fun i => (points u l i).toFin) ∈ A) :
    B.card * 2^(24*b) ≤ Fintype.card Raw := by
  cases l
  · exact HiddenCount76.lift 0 B A _ (HiddenCount76.tail 0 S b large hs A ha) h
  · exact HiddenCount76.lift 1 B A _ (HiddenCount76.tail 1 S b large hs A ha) h
  · exact HiddenCount76.lift 2 B A _ (HiddenCount76.tail 2 S b large hs A ha) h
theorem exchange_here (k : Layer) (L : Log) (u v : Raw) :
    points (Table.complete L (HiddenCount76.exchange (index k) u v)) k = points (Table.complete L v) k := by
  cases k
  · exact HiddenCount76.here 0 L u v
  · exact HiddenCount76.here 1 L u v
  · exact HiddenCount76.here 2 L u v
theorem exchange_other (k : Layer) (L : Log) (u v : Raw) (l : Layer) (ne : l ≠ k) :
    points (Table.complete L (HiddenCount76.exchange (index k) u v)) l = points (Table.complete L u) l := by
  have neq : index l ≠ index k := by cases l <;> cases k <;> simp_all [index]
  cases l
  · exact HiddenCount76.elsewhere (index k) L u v 0 neq
  · exact HiddenCount76.elsewhere (index k) L u v 1 neq
  · exact HiddenCount76.elsewhere (index k) L u v 2 neq
def hiddenBad (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) : Finset (Assignment keys) :=
  univ.filter fun u => Future.slack k <
    ((matchedSites k pre root (points (Table.complete L u) k) cs P).filter fun j =>
      (k.point j.val).runLog L = none).card
theorem hidden_tail (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) (hc : cs.size = 4) (hd : P.natDegree ≤ Route.degree k)
    (hn : 4 < P.natDegree) :
    (hiddenBad k pre root cs P L).card * 2^(24*(Future.slack k+1)) ≤
      Fintype.card (Assignment keys) := by
  let row (i : Fin (sites k)) := (Auth.prefixRow k pre root i.val).getD .empty
  let S (i : Fin (sites k)) := univ.filter fun z : Coordinate =>
    RowFold.result (BitVec.ofFin z) cs (row i) = P.eval (embed (BitVec.ofFin z))
  let b := Future.slack k+1
  let A := univ.filter fun x : Fin (sites k) → Coordinate => b ≤ (univ.filter fun i => x i ∈ S i).card
  have hs : ∀ i, (S i).card ≤ 2^16 := fun i =>
    (row_agreement_bound cs hc P hn (row i)).trans (hd.trans (by cases k <;> decide))
  refine hidden_lift k S b (by cases k <;> decide) hs A (fun _ hx => (mem_filter.mp hx).2) _ ?_
  intro u hu
  unfold hiddenBad at hu
  refine mem_filter.mpr ⟨mem_univ _,(Nat.succ_le_of_lt (mem_filter.mp hu).2).trans ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨site,miss⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hit⟩ := (mem_filter.mp site).2
  rw [hidden_point k L u i miss] at hit
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [row,hv,Option.getD_some] using hit
def hiddenAdaptiveBad (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Raw → E2[X]) (L : Log) : Finset Raw :=
  univ.filter fun u => 4 < (P u).natDegree ∧ (P u).natDegree ≤ Route.degree k ∧
    u ∈ hiddenBad k pre root cs (P u) L
theorem hidden_adaptive_tail (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Raw → E2[X]) (L : Log) (hc : cs.size = 4)
    (stable : ∀ u v, (∀ l : Layer, l ≠ k →
        points (Table.complete L u) l = points (Table.complete L v) l) → P u = P v) :
    (hiddenAdaptiveBad k pre root cs P L).card * 2^(24*(Future.slack k+1)) ≤
      Fintype.card Raw := by
  let B (u : Raw) := if 4 < (P u).natDegree ∧ (P u).natDegree ≤ Route.degree k
    then hiddenBad k pre root cs (P u) L else ∅
  refine Columns14.JointDomain.TrialHiddenCount.conditional (HiddenCount76.exchange (index k)) (HiddenCount76.twice (index k)) _ B _ ?_ ?_
  · intro u
    unfold B
    split
    next h => exact hidden_tail k pre root cs _ L hc h.2 h.1
    next => simp
  · intro u hu v
    unfold hiddenAdaptiveBad at hu
    obtain ⟨lo,hi,bad⟩ := (mem_filter.mp hu).2
    have e := stable (HiddenCount76.exchange (index k) u v) u (exchange_other k L u v)
    unfold B
    rw [e,ite_eq_left ⟨lo,hi⟩,hiddenBad,mem_filter,exchange_here]
    exact ⟨mem_univ _,(mem_filter.mp bad).2⟩
def HiddenOK (k : Layer) (pre L : Log) (root : Digest) (u : Assignment keys)
    (b : Pairs) (P : E2[X]) :=
  ((matchedSites k pre root (points u k) b P).filter fun j =>
    (k.point j.val).runLog L = none).card ≤ Future.slack k
theorem layer_hidden_count (k : Layer) (pre L : Log) (root : Digest)
    (b : Pairs) (P : Raw → E2[X]) (hc : b.size = 4)
    (deg : ∀ u, 4 < (P u).natDegree ∧ (P u).natDegree ≤ Route.degree k)
    (stable : ∀ u v, (∀ l : Layer, l ≠ k →
        points (Table.complete L u) l = points (Table.complete L v) l) → P u = P v) :
    (univ.filter fun u : Raw => ¬HiddenOK k pre L root (Table.complete L u) b (P u)).card *
      2^528 ≤ Fintype.card Raw := by
  refine le_trans ?_ (hidden_adaptive_tail k pre root b P L hc stable)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro u hu
    unfold hiddenAdaptiveBad hiddenBad
    exact mem_filter.mpr ⟨mem_univ _,(deg u).1,(deg u).2,
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hu).2⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by cases k <;> decide)
set_option exponentiation.threshold 600 in
theorem three_loss (X Y Z W : Assignment keys → Prop)
    (x : (univ.filter fun u => ¬ X u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (y : (univ.filter fun u => ¬ Y u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (z : (univ.filter fun u => ¬ Z u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (all : ∀ u, X u → Y u → Z u → W u) :
    (↑(univ.filter fun u => ¬W u).card : ℝ≥0) / Fintype.card (Assignment keys) ≤ 3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast Machine.Packet.three_failures X Y Z W _ x y z all
structure Visibility (L : Log) (k : Layer) where
  pre : Log
  root : Digest
  pairs : Pairs
  poly : Assignment keys → E2[X]
  count : pairs.size = 4
  degree : ∀ u, 4 < (poly u).natDegree ∧ (poly u).natDegree ≤ Route.degree k
  stable : ∀ u v, (∀ l : Layer, l ≠ k → points (Table.complete L u) l =
    points (Table.complete L v) l) → poly u = poly v
def Visibility.visible {L : Log} {k : Layer} (a : Visibility L k) (u : Assignment keys) :=
  HiddenOK k a.pre L a.root (Table.complete L u) a.pairs (a.poly u)
theorem Many.visible {e : Events} {L : Log} (h : Many e L) (a : ∀ l, Visibility L l) :
    ∃ u : Raw, Live e L (Table.complete L u) ∧ ∀ l, (a l).visible u := by
  apply h
  have loss (k : Layer) :
      (univ.filter fun u => ¬(a k).visible u).card * 2^528 ≤ Fintype.card (Assignment keys) :=
    layer_hidden_count k _ _ _ _ _ (a k).count (a k).degree (a k).stable
  exact three_loss _ _ _ _ (loss .first) (loss .middle) (loss .last)
    (fun u x y z k => by cases k; exact x; exact y; exact z)
end
end Packed674.Opening76Domain
end
end
section
namespace Trial.Entry.Public.Record76
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP
open Trial.Entry.Opening Trial.Entry.Opening.Trace Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters Polynomial Machine
open Packed674.Opening76Domain
open Lvm6.Balanced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem high_nonzero {h : ByteArray} (ok : highBlock h 0 = true) :
    ∃ j < 4, highE (highFour h) j ≠ 0 := by
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp ok
  have lt := List.mem_range.mp hj
  refine ⟨j,lt,?_⟩
  rw [highFour,highE,getElem!_pos _ _ (by rw [Array.size_ofFn]; exact lt),Array.getElem_ofFn]
  have nz := of_decide_eq_true nz
  rw [Nat.zero_add] at nz
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))
theorem terminal_degree {h : ByteArray} (ok : highBlock h 1552 = true) :
    4 < (terminalPoly (tailPoly h)).natDegree ∧
    (terminalPoly (tailPoly h)).natDegree ≤ Route.degree .last := by
  rw [tailPoly,Columns14.terminal_eq]
  refine ⟨?_,Nat.le_sub_one_of_lt (Basis.message_lt (by decide) (by decide) _)⟩
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp ok
  have lt := List.mem_range.mp hj
  refine lt_of_lt_of_le (show 4 < 97+j by omega)
    (message_lower _ _ _ (by decide) (by omega) ?_)
  rw [highE,getElem!_pos _ _ (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  rw [show 16*(97+j) = 1552+16*j by omega]
  exact fun eq => of_decide_eq_true nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))
variable {L : Log} {d : Record76 L} {t : Checked} {vk stmt : Digest} {pi : Proof}
def visibility (ok : d.Valid t vk stmt pi) (g : Guarded d) : ∀ l, Visibility L l
  | .first => {
      pre := L.take (d.i.val+1)
      root := d.s.cap
      pairs := d.a
      poly := fun u => earlyPoly (points (Table.complete L u)) .first (L.take (d.j.val+1)) d.u.j.next d.u.d.high
      count := by rw [← ok.blocks.first.2.2.1]; rfl
      degree := by
        intro u
        let T := Route.message (points (Table.complete L u)) .middle (L.take (d.j.val+1)) d.u.j.next.1 d.u.j.next.2
        have h := Columns14.guarded (n := 97*2^8) (by decide) (by decide)
          (Machine.interleaved 1 T) _ (high_nonzero g.first)
        exact ⟨h.1,h.2.trans (by decide)⟩
      stable := by
        intro u v eq
        unfold earlyPoly Route.message
        dsimp only
        rw [show nextLayer .first = .middle from rfl,eq .middle (by decide)] }
  | .middle => {
      pre := L.take (d.j.val+1)
      root := d.u.j.next.1
      pairs := d.b
      poly := fun u => earlyPoly (points (Table.complete L u)) .middle (L.take (d.k.val+1)) d.u.k.next d.u.e.high
      count := by rw [← ok.blocks.mid.2.2.1]; rfl
      degree := by
        intro u
        let T := Route.message (points (Table.complete L u)) .last (L.take (d.k.val+1)) d.u.k.next.1 d.u.k.next.2
        exact Columns14.guarded (n := 97*2^4) (by decide) (by decide)
          (Machine.interleaved 2 T) _ (high_nonzero g.mid)
      stable := by
        intro u v eq
        unfold earlyPoly Route.message
        dsimp only
        rw [show nextLayer .middle = .last from rfl,eq .last (by decide)] }
  | .last => {
      pre := L.take (d.k.val+1)
      root := d.u.k.next.1
      pairs := d.v.cs
      poly := fun _ => terminalPoly (tailPoly d.v.high)
      count := by rw [← ok.blocks.last.2.2.1]; rfl
      degree := fun _ => terminal_degree g.last
      stable := fun _ _ _ => rfl }
end
end Trial.Entry.Public.Record76
end
section
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Public
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input earlyPoly project Columns14.mix Capture.target
  Capture.shared DynamicMatrix.evaluate
variable {L t h : Log} {a w : Cursor} {X : Coordinates} {vk stmt : Digest} {pi : Proof}
    {template : Checked} {base : Dispatch} {d : Record76 L} {n : Nat}
theorem both (ok : d.Valid template vk stmt pi) (safe : Safe X (polynomials X) base L)
    (fixed : Fixed vk template.val X base) :
    d.u.d.clear (d.u.first.projected d.weight)
      (earlyPoly X .first (L.take (d.j.val+1)) d.u.j.next d.u.d.high) ∧
    d.u.e.clear (BEEP.projected d.u.mid (midWeight d.weight d.u.first d.u.d))
      (earlyPoly X .middle (L.take (d.k.val+1)) d.u.k.next d.u.e.high) := by
  obtain ⟨g,w,x,y,read,run,p₀,p₁,_⟩ := ok.chain
  obtain ⟨u,root,start,len,empty⟩ := source ok safe.clean read run
  obtain ⟨a,t,n,fromStart,e⟩ := played (by decide) (safe.consistent .first) p₀ start len empty
  obtain ⟨next,nlen,nempty⟩ := e.next (by decide)
  obtain ⟨b,h,m,fromMiddle,f⟩ := played (by decide) (safe.consistent .middle) p₁ next nlen nempty
  have g' := (fromStart.trans (post_add t a x)).trans fromMiddle
  constructor
  · have prior₀ : prior .first X (clOf stmt d) t = initial stmt d := by
      simp only [prior,beq_self_eq_true,ite_true,root.first fromStart]
    have clear := e.clear (by decide) safe fixed (i := d.j) ok.root₁.atRoot (clOf stmt d)
      (fun _ _ eq => root.fits fromStart e.hist eq) (W := d.weight) prior₀
    rw [← ok.blocks.first.2.2.1,first_project] at clear
    exact clear
  · have prior₁ := middle_eq ok e (root.first g') fromMiddle
    have clear := f.clear (by decide) safe fixed (i := d.k) ok.root₂.atRoot (clOf stmt d)
      (fun _ _ eq => root.fits g' f.hist eq) (W := midWeight d.weight d.u.first d.u.d) prior₁
    rw [← ok.blocks.mid.2.2.1,mid_project] at clear
    exact clear
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Opening76Domain
open Lvm6.Balanced.Table
open _root_.Trial.Entry.Public
open _root_.Trial.Entry
variable {L : Log} {vk stmt : Digest} {temp : Checked} {u : Assignment keys}
    {d : Record76 L} {pi : Proof}
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded
theorem issued (grid : GridSource) (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u) :
    d.u.Issued L (points u) d.s (Capture.target stmt d.f d.r) d.v d.i d.j d.k d.weight := by
  obtain ⟨g,w,x,y,read,run,p₀,p₁,pf,pm,pl,_⟩ := valid.chain
  obtain ⟨⟨_,f⟩,⟨_,m⟩,⟨_,l⟩⟩ := SwitchBatch.decode_chain valid live.safe read run p₀ p₁
  have fixed := switch_fixed vk temp.val grid (roundEvents (tests vk temp.val)) u (primary u)
  have both := SwitchBatch.both valid live.safe fixed
  exact ⟨first_issued grid valid live f pf,middle_issued grid valid live m pm,
    last_issued grid valid live l pl,both.1,both.2⟩
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Public.Record76
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP
open Trial.Entry.Opening Trial.Entry.Opening.Trace Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters Polynomial Machine Finset Lvm6.Balanced
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Opening76Domain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000
attribute [local irreducible] keys Opening76Domain.maskLimit Opening76Domain.projected excluded
structure Sites (l : Layer) (L pre : Log) (root : Digest) (cs : Pairs) (P : E2[X]) (T : Tup E2 4)
    (x : Fin (Opening.sites l) → Word) : Prop where
  degree : DegLE (Recovery.degree (index l)) T
  points : ∀ j : Fin (Opening.sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat
  distinct : ¬ Repeats 16 x
  enough : Rows.quota (index l) + 15 + Future.slack l ≤ (Auth.matchedSites l pre root x cs P).card
  hidden : ((Auth.matchedSites l pre root x cs P).filter fun j =>
    (l.point j.val).runLog L = none).card ≤ Future.slack l
  errors : Domain.Matches x (Auth.data l pre root) (Auth.matchedSites l pre root x cs P) T
variable {L : Log} {d : Record76 L} {t : Checked} {vk stmt : Digest} {pi : Proof}
  {l : Layer} {z : Table.Assignment keys} {e : Events} {w : Weight}
  {cut : Nat} {s : PartialOpening} {cs : Pairs} {P : E2[X]}
theorem sites_of_returned (live : Live e L z)
    (h : Returned L (points z) l cut s w cs P)
    (vis : HiddenOK l (L.take cut) L s.next.1 z cs P) :
    Sites l L (L.take cut) s.next.1 cs P (Route.message (points z) l (L.take cut) s.next.1 s.next.2)
      (points z l) := by
  obtain ⟨deg,_,rows,size⟩ := h
  refine ⟨fun i => (deg i).trans ?_,?_,(clean_points live.good).2.2.2 l,?_,vis,rows⟩
  · cases l <;> decide
  · exact live.safe.consistent l
  · exact le_trans (by cases l <;> decide) size
def middleMessage (d : Record76 L) (X : Coordinates) :=
  Route.message X .middle (L.take (d.j.val+1)) d.u.j.next.1 d.u.j.next.2
def lastMessage (d : Record76 L) (X : Coordinates) :=
  Route.message X .last (L.take (d.k.val+1)) d.u.k.next.1 d.u.k.next.2
structure Seen (d : Record76 L) (X : Coordinates) : Prop where
  first : Sites .first L (L.take (d.i.val+1)) d.s.cap d.a
    (earlyPoly X .first (L.take (d.j.val+1)) d.u.j.next d.u.d.high) (d.message X) (X .first)
  middle : Sites .middle L (L.take (d.j.val+1)) d.u.j.next.1 d.b
    (earlyPoly X .middle (L.take (d.k.val+1)) d.u.k.next d.u.e.high) (d.middleMessage X) (X .middle)
  last : Sites .last L (L.take (d.k.val+1)) d.u.k.next.1 d.v.cs
    (terminalPoly (tailPoly d.v.high)) (d.lastMessage X) (X .last)
theorem Valid.visible (ok : d.Valid t vk stmt pi) (g : d.Guarded)
    (grid : GridSource) (h : Many (scheduled vk t.val grid) L) :
    ∃ z, Live (scheduled vk t.val grid) L z ∧ d.Seen (points z) := by
  obtain ⟨u,live,vis⟩ := h.visible (visibility ok g)
  obtain ⟨_,_,_,_,auth,draw,poly⟩ := ok.tail
  have events := Route.issued grid ok live
  have few := (clean_points live.good).2.2.2
  have bound := draw.terminal live.safe ok.root₂.atRoot poly
  have tail := ok.blocks.terminal (W := d.weight) ok.front ok.tests auth bound (few .last) events.last
  have mid := ok.blocks.middle live.safe ok.root₁ ok.root₂ tail events.midMix (few .middle) events.mid
  have fst := ok.blocks.initial live.safe ok.root₀ ok.root₁ (front_tail _ _) mid events.firstMix (few .first) events.first
  have v₀ := vis .first
  have v₁ := vis .middle
  have v₂ := vis .last
  simp only [Visibility.visible,visibility] at v₀ v₁ v₂
  exact ⟨_,live,sites_of_returned live fst v₀,sites_of_returned live mid v₁,
    sites_of_returned live tail v₂⟩
end
end Trial.Entry.Public.Record76
end
end
