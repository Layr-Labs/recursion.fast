import CombinedCert

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters
open Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def factorLoop (rs us : List FK) (z : FE2) (acc : Array FE2) : List FE2 := Id.run do
  let mut x := z
  let mut ws := acc
  for r in rs, u in us do
    ws := ws.push (m2B x (FE2.ofK u))
    x := m2B x (x + FE2.ofK r)
  return ws.toList

def factorList : List FK → FE2 → List FE2
  | [], _ => []
  | r::rs, x => m2B x (FE2.ofK r⁻¹) :: factorList rs (m2B x (x + FE2.ofK r))

theorem factor_loop (rs us : List FK) (x : FE2) (acc : Array FE2) :
    factorLoop rs (rs.map (·⁻¹) ++ us) x acc = acc.toList ++ factorList rs x := by
  induction rs generalizing x acc with
  | nil => simp [factorLoop,factorList]
  | cons r rs ih =>
    unfold factorLoop
    simp only [List.forIn_cons,List.map_cons,List.cons_append]
    change factorLoop rs (rs.map (·⁻¹) ++ us) (m2B x (x + FE2.ofK r))
      (acc.push (m2B x (FE2.ofK r⁻¹))) = _
    rw [ih,Array.toList_push,List.append_assoc,factorList]
    rfl

theorem factors_list (x : FE2) :
    Wire.factors x = factorList (Lvm6.Subfield32.Fast.rootsN.take 17) x := by
  let rs := Lvm6.Subfield32.Fast.rootsN
  change factorLoop (rs.take 17) (rs.map (·⁻¹)) x #[] = _
  have split : rs.map (·⁻¹) = (rs.take 17).map (·⁻¹) ++ (rs.drop 17).map (·⁻¹) := by
    rw [← List.map_append,List.take_append_drop]
  rw [split,factor_loop]
  rfl

theorem factor_length (rs : List FK) (x : FE2) : (factorList rs x).length = rs.length := by
  induction rs generalizing x <;> simp_all [factorList]

theorem factors_length (x : FE2) : (Wire.factors x).length = 17 := by
  rw [factors_list,factor_length,List.length_take,Lvm6.Subfield32.Fast.rootsN,
    (Lvm6.Subfield32.Fast.rootsUpTo_spec 20).1]
  rfl

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters
open Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem factor_value (a : K) (rs : List FK) (x : FE2) (i : Nat)
    (hx : x.toE2 = algebraMap K E2 (vanishingAt i a))
    (hr : ∀ j < rs.length, (rs.getD j 0).toBF64 = vanishingAt (i+j) (basisVec (i+j)))
    (j : Nat) (hj : j < rs.length) :
    ((factorList rs x).getD j 0).toE2 = algebraMap K E2 (normVanishingAt (i+j) a) := by
  induction rs generalizing i x j with
  | nil => simp at hj
  | cons r rs ih =>
    have root : r.toBF64 = vanishingAt i (basisVec i) := by simpa using hr 0 (by simp)
    cases j with
    | zero =>
      rw [factorList,List.getD_cons_zero,m2B_mul,toE2_mul',hx,toE2_ofK',FK.toBF64_inv,root,
        Nat.add_zero,normVanishingAt,map_mul]
    | succ j =>
      have step : (m2B x (x + FE2.ofK r)).toE2 = algebraMap K E2 (vanishingAt (i+1) a) := by
        rw [m2B_mul,toE2_mul',toE2_add',hx,toE2_ofK',root,vanishingAt_succ,map_add,map_pow,map_mul]
        ring
      rw [factorList,List.getD_cons_succ,show i+j.succ = i+1+j by omega]
      refine ih _ _ step ?_ _ (by simpa using hj)
      intro k hk
      have h := hr (k+1) (by simp; omega)
      rw [List.getD_cons_succ,show i+(k+1) = i+1+k by omega] at h
      exact h

theorem factors_at (w : Word) (j : Nat) (hj : j < 17) :
    ((Wire.factors (RowFold.pointF w)).getD j 0).toE2 =
      algebraMap K E2 (normVanishingAt j (wK w)) := by
  have hr := Lvm6.Subfield32.Fast.rootsUpTo_spec 20
  rw [factors_list]
  conv => rhs; rw [show j = 0+j from (Nat.zero_add j).symm]
  refine factor_value (wK w) _ _ 0 ?_ ?_ j ?_
  · rw [Lvm6.Subfield32.Fast.vanishingAt_zero',RowFold.pointF,toE2_ofK']
    rfl
  · intro k hk
    rw [List.length_take,Lvm6.Subfield32.Fast.rootsN,hr.1] at hk
    rw [Nat.zero_add,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD]
    exact hr.2 k (by omega)
  · rw [List.length_take,Lvm6.Subfield32.Fast.rootsN,hr.1]
    omega

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset Polynomial
open Lvm6.Subfield32.Whir
open Wire (Answers Front)
open Table (Assignment)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem bit_weight_eval (w : Word) (k : Nat) (hk : k ≤ 17) {j : Nat} (hj : j < 2^k) :
    bitWeight ((Wire.factors (RowFold.pointF w)).take k) j =
      ((novel j).map (algebraMap K E2)).eval (algebraMap K E2 (wK w)) := by
  rw [eval_map,eval₂_at_apply,eval_novel,novelAt,map_prod,bitWeight,List.length_take,
    factors_length,min_eq_left hk]
  refine Eq.trans ?_ (Finset.prod_subset (range_subset_range.mpr (show k ≤ 64 by omega)) ?_)
  · refine prod_congr rfl fun i hi => ?_
    have lt := mem_range.mp hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt lt,
      ← List.getD_eq_getElem?_getD,factors_at w i (by omega)]
    split <;> simp
  · intro i _ hn
    have le : k ≤ i := le_of_not_gt (fun h => hn (mem_range.mpr h))
    have ht := Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by decide) le))
    simp [ht]

theorem final_eval {vk c : Digest} {p : Proof} {f : Front} (hd : Wire.decode vk c p = some f) :
    FinalEval f p := by
  intro w
  rw [finalValue,contract_sum,List.length_take,factors_length,show min 9 17 = 9 by decide,
    Basis.rowTarget,Basis.message,eval_finsetSum]
  have sub : range (RowFold.terms 2) ⊆ range (2^9) := range_subset_range.mpr (by decide)
  refine Eq.trans (Finset.sum_subset sub ?_).symm ?_
  · intro i _ hn
    have he : ¬ i < 260 := fun h => hn (mem_range.mpr h)
    rw [top_array hd,ite_eq_right he,zero_mul]
  · refine sum_congr rfl fun j hj => ?_
    have lt : j < 260 := mem_range.mp hj
    rw [top_array hd,ite_eq_left lt,bit_weight_eval w 9 (by decide) (by omega),eval_mul,eval_C]

theorem accepted_top {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (Table.complete L u))
    (low : LowRule) :
    Deferred.Coverage 2 p L f a (fun _ _ => 0) (projected L u).2.2 ∨
    Hit (openingPlan (sitesFor (Table.complete L u) low)) 0 (Table.rest keys L) :=
  verified_top clean ok hd rep u good low (final_eval hd)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X LeanVM.Parameters Finset Deferred
open Table (rest Assignment complete)
open OpeningDraw (start ceilingRows)
open Wire (Answers Front)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section


def DistinctAgreement (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (p : Proof) (v : Input) : Prop :=
  ∃ A ⊆ agreements l u L f a (Basis.rowTarget l p v),
    Set.InjOn (point l u) ↑A ∧ Basis.agreementFloor l + RowFold.rounds l ≤ A.card

theorem distinct_large {l : Fin 3} {u : Assignment keys} {L : Log} {f : Front}
    {a : Answers} {p : Proof} {v : Input} (good : ¬ crowded u)
    (big : ceilingRows l < (indices (agreements l u L f a (Basis.rowTarget l p v))).card) :
    DistinctAgreement l u L f a p v := by
  let S := agreements l u L f a (Basis.rowTarget l p v)
  have size : ceilingRows l < S.card := lt_of_lt_of_le big card_image_le
  have bound := agreement_allowance (point l u) (sparse good l) S
  refine ⟨S \ redundant (point l u), sdiff_subset, (representative_inj _).mono ?_, ?_⟩
  · exact fun _ h => (mem_sdiff.mp h).2
  · unfold ceilingRows at size
    omega

theorem distinct_top {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (Table.complete L u))
    (low : LowRule) :
    DistinctAgreement 2 (complete L u) L f a p (fun _ _ => 0) ∨
    Hit (openingPlan (sitesFor (Table.complete L u) low)) 0 (Table.rest keys L) :=
 by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  obtain ⟨x,y,z,dec,_,_,hz⟩ := accepted_openings uniq hd rep ok
  let v : Input := fun _ _ => 0
  let S := indices (agreements 2 (complete L u) L f a (Basis.rowTarget 2 p v))
  by_cases small : S.card ≤ ceilingRows 2
  · right
    have nd : ¬ FullBad L := fun h => clean (.inl h)
    obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
    have bound := (squeeze_layout 2).1
    have pos := (OpeningDraw.frozen 2).2.2.1
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep (start 2) (by omega)).1
    have eq : L[i].1 = request f a (start 2) := congrArg Prod.fst he
    have hist := past_history nd seed cap (verified_trace ok hd rep) (start 2)
      (by omega) i hi eq i le_rfl
    apply escape_rest
    refine ⟨nd,vk,c,p,f,a,2,i,hi,ok,hd,rep,eq,?_⟩
    dsimp only [restricted]
    rw [eq,sites_fixed hd a _ low 2 _ (top_low _ v),prefix_agreement clean hist]
    refine ⟨small,inside_logged hz u _ ?_⟩
    exact fun r hr => (final_row dec r hr).trans (final_eval hd _)
  · exact Or.inl (distinct_large good (lt_of_not_ge small))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def laneNo : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m+1, v => 2 * laneNo m (Fin.tail v) + (v 0).toNat

def laneBits : (m : Nat) → Nat → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m+1, r => Fin.cons (decide (r%2 = 1)) (laneBits m (r/2))

theorem lane_cons (m : Nat) (v : Fin m → Bool) (b : Bool) :
    laneNo (m+1) (Fin.cons b v) = 2 * laneNo m v + b.toNat := by
  simp [laneNo]

theorem lane_number (m r : Nat) (hr : r < 2^m) : laneNo m (laneBits m r) = r := by
  induction m generalizing r with
  | zero => simp [laneNo]; omega
  | succ m ih =>
    rw [pow_succ] at hr
    rw [laneBits,lane_cons,ih _ (by omega)]
    by_cases h : r%2 = 1 <;> simp [h] <;> omega

variable {n : Nat} (dom : Fin n ↪ E2)

def foldAll : (m : Nat) → List RndF → Wd E2 n m → Wd E2 n 0
  | 0, _, Q => Q
  | m+1, rs, Q =>
    let r := rs.headD default
    foldAll m rs.tail (foldQ dom r.α.toE2 r.β.toE2 Q)

theorem fold_at (i : Fin n) (x : FE2) (hx : x.toE2 = dom i)
    (m : Nat) (rs : List RndF) (Q : Wd E2 n m) (L : Nat → FE2)
    (src : ∀ v, Q v i = (L (laneNo m v)).toE2) (v : Fin 0 → Bool) :
    foldAll dom m rs Q v i = (foldRowF x m rs L 0).toE2 := by
  induction m generalizing rs L with
  | zero => exact src v
  | succ m ih =>
    rw [foldAll,foldRowF]
    apply ih
    intro w
    rw [foldQ,src,src,lane_cons,lane_cons,toE2_add',toE2_mul',toE2_add',toE2_mul',hx]
    rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {n : Nat} (dom : Fin n ↪ E2)

def pullAll (A : Nat → Nat) (d : Nat) :
    (m : Nat) → List RndF → Wd E2 n m → (Tup E2 m → Prop) → Tup E2 0 → Prop
  | 0, _, _, B => B
  | m+1, rs, Q, B =>
    let r := rs.headD default
    pullAll A d m rs.tail (foldQ dom r.α.toE2 r.β.toE2 Q)
      (pullT dom Q (A m) d r.α.toE2 r.β.toE2 B)

theorem lift_all (A : Nat → Nat) {d k : Nat} {base : Wd E2 n k} {B : Tup E2 k → Prop}
    (m : Nat) (rs : List RndF) (Q : Wd E2 n m) (P : Tup E2 m → Prop) (j : Nat)
    (prev : Locate.Lift dom base d B Q P j) :
    Locate.Lift dom base d B (foldAll dom m rs Q) (pullAll dom A d m rs Q P) (j+m) := by
  induction m generalizing rs j with
  | zero => exact prev
  | succ m ih =>
    rw [foldAll,pullAll,show j+(m+1) = j+1+m by omega]
    exact ih _ _ _ _ (Locate.lift_step dom prev _ _ _)

theorem wire_lift (A : Nat → Nat) (d m : Nat) (rs : List RndF) (Q : Wd E2 n m)
    (B : Tup E2 m → Prop) :
    Locate.Lift dom Q d B (foldAll dom m rs Q) (pullAll dom A d m rs Q B) m := by
  simpa only [Nat.zero_add] using lift_all dom A m rs Q B 0 (Locate.lift_start dom Q d B)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {l : Fin 3} (x : Position l → Word)

/-- This family depends solely on the domain. Its union bound can be taken
before any transcript-dependent choice of retained positions. -/
def masks : Finset (Finset (Position l)) :=
  (redundant x).powerset.filter fun S => Set.InjOn x ↑S

theorem masks_card (h : ¬ Repeats 16 x) :
    (masks x).card ≤ 2 ^ (redundant x).card ∧ (masks x).card ≤ 32768 := by
  have b : (masks x).card ≤ 2 ^ (redundant x).card :=
    (card_filter_le _ _).trans (le_of_eq (card_powerset _))
  exact ⟨b,b.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (redundant_bound x h))⟩

def area (S : Finset (Position l)) : Finset (Position l) :=
  S ∪ univ.filter fun i => i ∉ redundant x ∧ x i ∉ S.image x

theorem area_inj {S : Finset (Position l)} (h : S ∈ masks x) :
    Set.InjOn x ↑(area x S) := by
  intro i hi j hj eq
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · exact (mem_filter.mp h).2 a b eq
  · exact False.elim ((mem_filter.mp b).2.2 (mem_image.mpr ⟨i,a,eq⟩))
  · exact False.elim ((mem_filter.mp a).2.2 (mem_image.mpr ⟨j,b,eq.symm⟩))
  · exact representative_inj x (mem_filter.mp a).2.1 (mem_filter.mp b).2.1 eq

theorem chart_cover (D : Finset (Position l)) (inj : Set.InjOn x ↑D) :
    ∃ S ∈ masks x, D ⊆ area x S := by
  refine ⟨D ∩ redundant x,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
    inj.mono (by intro i hi; exact (mem_inter.mp hi).1)⟩,?_⟩
  intro i hi
  by_cases hr : i ∈ redundant x
  · exact mem_union_left _ (mem_inter.mpr ⟨hi,hr⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hr,?_⟩)
  intro he
  obtain ⟨j,hj,hx⟩ := mem_image.mp he
  exact hr (inj (mem_inter.mp hj).1 hi hx ▸ (mem_inter.mp hj).2)

def rowAt (S : Finset (Position l)) : Fin (area x S).card ≃ ↥(area x S) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (area x S))).symm

def chart {S : Finset (Position l)} (h : S ∈ masks x) : Fin (area x S).card ↪ E2 where
  toFun i := algebraMap K E2 (wK (x (rowAt x S i).val))
  inj' := by
    intro i j eq
    exact (rowAt x S).injective (Subtype.ext (area_inj x h (rowAt x S i).property
      (rowAt x S j).property (wK_inj.mp ((algebraMap K E2).injective eq))))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}

def Selection (l : Fin 3) (p : Proof) (L : Log) (f : Front) (a : Answers) (v : Input) : Prop :=
  let ys := selectedRows l p L f a v
  (ys.map (loggedX L)).Nodup ∧ ∀ i ∈ ys, retained l f a L (rowTarget l p v) i = true

theorem selection (l : Fin 3) (p : Proof) (L : Log) (f : Front) (a : Answers) (v : Input) :
    Selection l p L f a v := by
  let ok := retained l f a L (rowTarget l p v)
  let xs := (List.finRange (2^Roots.height l)).filter ok
  obtain ⟨hd,hsub,_⟩ := Select.scan_spec (loggedX L) xs [] (by simp)
  unfold Selection selectedRows Select.pick
  dsimp only
  constructor
  · rw [List.map_take,List.map_reverse]
    exact (List.nodup_reverse.mpr hd).take
  · intro i hi
    exact (List.mem_filter.mp ((hsub i (List.mem_reverse.mp
      (List.mem_of_mem_take hi))).resolve_left (by simp))).2

def rawDomain (h : Selection l p L f a v) : Fin (selectedRows l p L f a v).length ↪ E2 where
  toFun i := algebraMap K E2 (wK (loggedX L ((selectedRows l p L f a v).get i)))
  inj' := fun _ _ he => (Select.points (loggedX L) _ h.1).injective
    (wK_inj.mp ((algebraMap K E2).injective he))

theorem raw_fold (h : Selection l p L f a v) (i : Fin (selectedRows l p L f a v).length) :
    let j := (selectedRows l p L f a v).get i
    RowFold.folded l (wireRounds f a l) (loggedX L j) (RowFold.payload L f j) =
      (rowTarget l p v).eval (rawDomain h i) := by
  have he := h.2 _ (List.get_mem _ i)
  unfold retained at he
  split at he
  · exact of_decide_eq_true he
  · contradiction

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}

theorem selected_logged (h : Selection l p L f a v) (u : Assignment keys)
    (j : Position l) (hj : j ∈ selectedRows l p L f a v) :
    loggedX L j = point l (complete L u) j := by
  have he := h.2 _ hj
  unfold retained at he
  split at he
  next ok => exact point_logged u j ok.2
  next => contradiction

theorem selected_chart (h : Selection l p L f a v) (u : Assignment keys) :
    ∃ S ∈ masks (point l (complete L u)),
      ∀ j ∈ selectedRows l p L f a v, j ∈ area (point l (complete L u)) S := by
  let ys := selectedRows l p L f a v
  have inj : Set.InjOn (point l (complete L u)) ↑ys.toFinset := by
    intro i hi j hj eq
    have li := List.mem_toFinset.mp hi
    have lj := List.mem_toFinset.mp hj
    rw [← selected_logged h u i li,← selected_logged h u j lj] at eq
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp li
    obtain ⟨s,rfl⟩ := List.mem_iff_get.mp lj
    have e : r = s := (rawDomain h).injective (by
      change algebraMap K E2 (wK (loggedX L (ys.get r))) = algebraMap K E2 (wK (loggedX L (ys.get s)))
      rw [eq])
    rw [e]
  obtain ⟨S,hs,sub⟩ := chart_cover _ _ inj
  exact ⟨S,hs,fun _ hj => sub (List.mem_toFinset.mpr hj)⟩

def chartPayload (L : Log) (f : Front) (j : Position l) : ByteArray :=
  if Rows.shape l (Rows.atRow L f j) then RowFold.payload L f j else .empty

theorem picked_payload (h : Selection l p L f a v) (i : Fin (selectedRows l p L f a v).length) :
    let j := (selectedRows l p L f a v).get i
    chartPayload L f j = RowFold.payload L f j := by
  have he := h.2 _ (List.get_mem _ i)
  unfold retained at he
  split at he
  next ok => exact ite_eq_left ok.1
  next => contradiction

def rowWord (x : Position l → Word) (S : Finset (Position l)) (L : Log) (f : Front) :
    Wd E2 (area x S).card (rounds l) :=
  fun b i => (Wire.lane l.val (chartPayload L f (rowAt x S i).val) (laneNo (rounds l) b)).toE2

theorem folded_chart (x : Position l → Word) {S : Finset (Position l)} (hs : S ∈ masks x)
    (L : Log) (f : Front) (a : Answers) (i : Fin (area x S).card) (b : Fin 0 → Bool) :
    foldAll (chart x hs) (rounds l) (wireRounds f a l) (rowWord x S L f) b i =
      RowFold.folded l (wireRounds f a l) (x (rowAt x S i).val)
        (chartPayload L f (rowAt x S i).val) := by
  rw [RowFold.folded,foldRowFB_eq,RowFold.wireRounds_length]
  exact fold_at _ i _ (toE2_ofK' _) _ _ _ _ (fun _ => rfl) b

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}

def lanes (l : Fin 3) (r : Fin (2^rounds l)) := laneBits (rounds l) r.val

def ChartFailure (l : Fin 3) (x : Position l → Word) (L : Log) (f : Front) (a : Answers)
    (A : Nat → Nat) (B : Tup E2 (rounds l) → Prop) (T : E2[X]) : Prop :=
  ∃ S, ∃ hs : S ∈ masks x,
    pullAll (chart x hs) A (Samples.degree l) (rounds l) (wireRounds f a l)
      (rowWord x S L f) B (fun _ => T)

theorem recover_chart {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
    (u : Assignment keys) (cov : Deferred.Coverage l p L f a v (blockAt l (projected L u)))
    (A : Nat → Nat) (B : Tup E2 (rounds l) → Prop)
    (ok : ¬ ChartFailure l (point l (complete L u)) L f a A B (rowTarget l p v)) :
    ∃ T : Tup E2 (rounds l), DegLE (Samples.degree l) T ∧ ¬ B T ∧
      Deferred.ErasedRows l p L f a v (blockAt l (projected L u)) (T ∘ lanes l) := by
  have h := selection l p L f a v
  let x := point l (complete L u)
  let ys := selectedRows l p L f a v
  obtain ⟨S,hs,sub⟩ := selected_chart h u
  let atSite := fun i : Fin ys.length =>
    (rowAt x S).symm ⟨ys.get i,sub _ (List.get_mem ys i)⟩
  have pos (i : Fin ys.length) : (rowAt x S (atSite i)).val = ys.get i := by
    simp [atSite]
  have site (i : Fin ys.length) : chart x hs (atSite i) = rawDomain h i := by
    change algebraMap K E2 (wK (x (rowAt x S (atSite i)).val)) =
      algebraMap K E2 (wK (loggedX L (ys.get i)))
    rw [pos,selected_logged h u _ (List.get_mem ys i)]
  let U : Tup E2 0 := fun _ => rowTarget l p v
  let Q := rowWord x S L f
  let F := foldAll (chart x hs) (rounds l) (wireRounds f a l) Q
  have degree : DegLE (Samples.degree l) U := by
    intro b
    have positive : 0 < RowFold.terms l := by unfold RowFold.terms; split_ifs <;> decide
    have bound := (RowFold.terms_bound l).1
    exact Nat.le_sub_one_of_lt (message_lt positive (by omega) (inputCoeff l p v))
  have subF : univ.image atSite ⊆ agree (chart x hs) U F := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    apply (mem_agree _ _ _ _).mpr
    intro b
    rw [site]
    change (rowTarget l p v).eval (rawDomain h i) = foldAll _ _ _ (rowWord x S L f) _ _
    rw [folded_chart,pos,picked_payload h i,← raw_fold h i]
    exact congrArg (fun z => RowFold.folded l (wireRounds f a l) z (RowFold.payload L f (ys.get i)))
      (selected_logged h u _ (List.get_mem ys i))
  obtain ⟨T,ht,miss,hb⟩ := wire_lift (chart x hs) A (Samples.degree l) (rounds l)
    (wireRounds f a l) Q B U (univ.image atSite) 0 degree
    (by change ((univ.image atSite) \ agree (chart x hs) U F).card ≤ 0
        rw [sdiff_eq_empty_iff_subset.mpr subF]; simp)
    (fun e => ok ⟨S,hs,e⟩)
  rw [zero_add] at miss
  let bad := univ.filter (fun i => atSite i ∉ agree (chart x hs) T Q)
  have inj : Function.Injective atSite := by
    intro i j eq
    exact (rawDomain h).injective (by rw [← site,← site,eq])
  have count : bad.card ≤ rounds l := by
    refine le_trans (card_le_card_of_injOn atSite ?_ inj.injOn) miss
    intro i hi
    exact mem_sdiff.mpr ⟨mem_image_of_mem atSite (mem_univ i),(mem_filter.mp hi).2⟩
  refine ⟨T,ht,hb,cov,bad,count,?_⟩
  intro i hi r
  have yes : atSite i ∈ agree (chart x hs) T Q := by
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ i,hn⟩)
  have eq := (mem_agree _ _ _ _).mp yes (lanes l r)
  unfold Q rowWord at eq
  rw [site,pos,picked_payload h i,lanes,lane_number _ _ r.isLt] at eq
  exact eq

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section


theorem repeat_scale (n r : Nat) (hn : n ≤ 2^23) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats r w} * 2^(18*r) ≤ Fintype.card S ^ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(46*r) by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^(18*r) * 2^(46*r) = Fintype.card S ^ r by
    rw [hs, ← pow_add, ← pow_mul, ← Nat.add_mul]]
  apply (repeat_count n r S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.pow_le_pow_left hn r)
    (Nat.pow_le_pow_left hn r)).trans (by rw [← pow_mul, ← pow_add, ← Nat.add_mul]))

def multiSetAt (r : Nat) (l : Fin 3) : Finset (Block l []) :=
  univ.filter fun z => Repeats r (emptyPoints l z)

theorem multi_count (r : Nat) (l : Fin 3) :
    (multiSetAt r l).card * 2^(18*r) ≤ Fintype.card (Block l []) := by
  let eqv : Word ≃ Coordinate := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv Coordinate eqv.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr eqv).trans (Fintype.card_fin _)
  have h := repeat_scale (2^Roots.height l) r (by fin_cases l <;> decide) Word hw
  have e := Equiv.subtypeEquiv (emptyPoints l)
    (p := fun z => Repeats r (emptyPoints l z)) (q := fun w => Repeats r w) (fun _ => Iff.rfl)
  rw [multiSetAt,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (emptyPoints l),
    Fintype.card_fun,Fintype.card_fin]
  exact h

theorem three_scale (r : Nat) (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^(18*r) ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^(18*r) ≤ Fintype.card (Block 1 L))
    (hc : c.card * 2^(18*r) ≤ Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^(18*r) ≤ 3 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) ha
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) hb
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) hc
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

theorem rare_scale (r : Nat) {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ (3 / 2^(18*r)) := by
  have hq : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h

theorem projected_scale (r : Nat) (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if projected L u ∈ s then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm,← div_le_iff₀ hp]
  have hh := uniform_projection L (fun z => if z ∈ s then 1 else 0)
  exact hh.le.trans (rare_scale r s h)

theorem projection_scale (r : Nat) (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if badProjection L s u then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  apply le_trans _ (projected_scale r L s h)
  apply sum_le_sum
  intro u _
  by_cases hu : projected L u ∈ s
  · rw [ite_eq_left hu,ite_eq_left (show badProjection L s u from hu)]
  · rw [ite_eq_right hu,ite_eq_right (show ¬badProjection L s u from hu)]

def multi (r : Nat) := badProjection [] (three [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2))

theorem fewer (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 3) :
    ¬ Repeats r (point l u) := by
  rw [← point_empty]
  unfold multi badProjection three multiSetAt at h
  simp only [mem_union,mem_product,mem_univ,mem_filter,true_and,and_true] at h
  fin_cases l
  · exact fun hr => h (.inl (.inl hr))
  · exact fun hr => h (.inl (.inr hr))
  · exact fun hr => h (.inr hr)

theorem multi_bound (r : Nat) :
    (∑ u : Assignment keys, if multi r u then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  have h := three_scale r [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)
    (multi_count r 0) (multi_count r 1) (multi_count r 2)
  exact projection_scale r [] (three [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)) h

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

theorem few_redundant {n r : Nat} {S : Type} (x : Fin n → S) (h : ¬ Repeats r x) :
    (redundant x).card < r := by
  by_contra! hlarge
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(redundant x) by
      simpa only [Fintype.card_fin,Fintype.card_coe] using hlarge)
  have ex (i : Fin r) := (mem_filter.mp (a i).property).2
  choose b hb using ex
  exact h ⟨fun i => (a i).val,b,fun _ _ he => a.injective (Subtype.ext he),hb⟩

theorem fewer_card (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 3) :
    (redundant (point l u)).card < r := by
  exact few_redundant _ (fewer r h l)

def maskLimit (u : Assignment keys) : Nat := if multi 2 u then 32768 else if multi 1 u then 2 else 1

theorem mask_limit (u : Assignment keys) (good : ¬ crowded u) (l : Fin 3) :
    (masks (point l u)).card ≤ maskLimit u := by
  obtain ⟨a,b⟩ := masks_card _ (sparse good l)
  unfold maskLimit
  split
  · exact b
  next h2 =>
    split
    · exact a.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show
        (redundant (point l u)).card ≤ 1 from Nat.le_of_lt_succ (fewer_card 2 h2 l)))
    next h1 =>
      have hz := fewer_card 1 h1 l
      rw [show (redundant (point l u)).card = 0 by omega] at a
      exact a

def cheap : ℝ≥0 := 2021 / 2^139

def allowance (u : Assignment keys) : ℝ≥0 :=
  if multi 1 u then (maskLimit u : ℝ≥0) * rate else cheap

def charge (u : Assignment keys) : ℝ≥0 := if crowded u then 1 else allowance u

theorem charge_aux (C A B : Prop) [Decidable C] [Decidable A] [Decidable B] :
    (if C then 1 else if A then ((if B then 32768 else if A then 2 else 1 : Nat) : ℝ≥0) * rate else cheap) ≤
      cheap + (if A then (1:ℝ≥0) else 0) * (2 * rate) +
      (if B then (1:ℝ≥0) else 0) * (32768 * rate) + (if C then (1:ℝ≥0) else 0) := by
  by_cases hc : C
  · simp only [ite_eq_left hc]
    exact le_add_of_nonneg_left bot_le
  simp only [ite_eq_right hc,add_zero]
  by_cases h : A
  · simp only [ite_eq_left h,one_mul]
    by_cases h2 : B
    · simp only [ite_eq_left h2,one_mul,Nat.cast_ofNat]
      exact le_add_of_nonneg_left bot_le
    · simp only [ite_eq_right h2,Nat.cast_ofNat]
      exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  · simp only [ite_eq_right h]
    exact (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)

set_option linter.constructorNameAsVariable false in
theorem charge_le (u : Assignment keys) :
    charge u ≤ cheap + (if multi 1 u then (1:ℝ≥0) else 0) * (2 * rate) +
      (if multi 2 u then (1:ℝ≥0) else 0) * (32768 * rate) + (if crowded u then (1:ℝ≥0) else 0) := by
  exact charge_aux (crowded u) (multi 1 u) (multi 2 u)

theorem charge_avg :
    (∑ u, charge u) ≤ Fintype.card (Assignment keys) * rate := by
  refine le_trans (sum_le_sum (fun u _ => charge_le u)) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,← sum_mul]
  refine le_trans (add_le_add (add_le_add (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (multi_bound 1) bot_le))
    (mul_le_mul_of_nonneg_right (multi_bound 2) bot_le)) crowded_bound) ?_
  rw [mul_assoc,mul_assoc,← mul_add,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  norm_num [cheap,rate,slack]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.OpeningDraw
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

/-- Arithmetic only. The glue term is a reserved allowance, whose
probabilistic justification remains a separate obligation. -/
theorem cheap_budget (l : Fin 3) :
    threshold l * (((ceilingRows l - 14))^draws l * 2^128 + glue l * (2^Roots.height l)^draws l) * 2^139 ≤
      2021 * (2^64 * ((2^Roots.height l)^draws l * 2^128)) := by
  fin_cases l <;> decide +kernel

theorem cheap_opening (l : Fin 3) (S : Finset Nat) (A : Finset (Answers l))
    (small : S.card ≤ (ceilingRows l - 14))
    (ok : ∀ x ∈ A, ∃ a : Wire.Answers,
      (∀ i, a[start l + i.val]?.getD default = x i) ∧
      grind (x ⟨0,(frozen l).2.2.1⟩) < threshold l ∧
      ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S) :
    (A.card : ℝ≥0) / Fintype.card (Answers l) +
      (threshold l / (2:ℝ≥0)^64) * (glue l / (2:ℝ≥0)^128) ≤ 2021 / 2^139 := by
  refine le_trans (add_le_add (opening_probability l S A ok) (le_refl _)) ?_
  rw [← mul_add,div_pow,div_add_div _ _ (by positivity) (by positivity),
    div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := cheap_budget l
  have sm := Nat.pow_le_pow_left small (draws l)
  have hc := (Nat.mul_le_mul_right (2^139) (Nat.mul_le_mul_left (threshold l)
    (Nat.add_le_add (Nat.mul_le_mul_right (2^128) sm) (le_refl _)))).trans h
  rw [mul_comm (((2:ℝ≥0)^Roots.height l) ^ draws l) (glue l : ℝ≥0)]
  exact_mod_cast hc

end Lvm6.Balanced.OpeningDraw

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X LeanVM.Parameters Finset Deferred
open Table (rest Assignment complete)
open OpeningDraw (start ceilingRows)
open Wire (Answers Front)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Samples (Position)

def siteCap (u : Assignment keys) (l : Fin 3) : Nat :=
  if multi 1 u then ceilingRows l else ceilingRows l - 14

def limited (u : Assignment keys) (low : LowRule) : Sites := fun l R t q =>
  let S := sitesFor u low l R t q
  if S.card ≤ siteCap u l then S else ∅

theorem limited_size (u : Assignment keys) (low : LowRule) (l : Fin 3) (R t : Log) (q : ByteArray) :
    (limited u low l R t q).card ≤ siteCap u l := by
  unfold limited
  dsimp only
  split
  · assumption
  · simp

theorem cap_le (u : Assignment keys) (l : Fin 3) : siteCap u l ≤ ceilingRows l := by
  unfold siteCap
  split <;> omega

theorem capped_coverage {L : Log} {f : Front} {a : Answers} {l : Fin 3} {p : Proof} {v : Input}
    (u : Assignment keys) (good : ¬ crowded (complete L u))
    (big : siteCap (complete L u) l <
      (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v))).card) :
    Coverage l p L f a v (blockAt l (projected L u)) := by
  have hn : Rows.quota l + 26 ≤ ceilingRows l - 14 + 1 := by fin_cases l <;> decide
  have hc : ceilingRows l - 14 ≤ siteCap (complete L u) l := by unfold siteCap; split <;> omega
  refine point_coverage u (List.prefix_refl L) (sparse good l)
    (agreements l (complete L u) L f a (Basis.rowTarget l p v))
    (Nat.le_trans (by omega : Rows.quota l + 26 ≤ siteCap (complete L u) l + 1)
      (Nat.le_trans big Finset.card_image_le)) ?_
  exact fun _ h => (mem_filter.mp h).2

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}

theorem area_loss (x : Position l → Word) {S : Finset (Position l)} (hs : S ∈ masks x)
    (D : Finset (Position l)) : (D \ area x S).card ≤ (redundant x).card := by
  let skipped := univ.filter fun i => i ∉ redundant x ∧ x i ∈ S.image x
  have b : skipped.card ≤ S.card := by
    have inj : Set.InjOn x ↑skipped := (representative_inj x).mono
      (by intro i hi; exact (mem_filter.mp hi).2.1)
    rw [← card_image_of_injOn inj]
    refine le_trans (card_le_card ?_) (show (S.image x).card ≤ S.card from card_image_le)
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hi).2.2
  have sub : D \ area x S ⊆ (redundant x \ S) ∪ skipped := by
    intro i hi
    have no := (mem_sdiff.mp hi).2
    by_cases h : i ∈ redundant x
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun hn => no (mem_union_left _ hn)⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,?_⟩)
    by_contra hn
    exact no (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,hn⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add_left b _).trans
    (le_of_eq (card_sdiff_add_card_eq_card (mem_powerset.mp (mem_filter.mp hs).1)))))

theorem chart_count (u : Assignment keys) (good : ¬ crowded u)
    {S : Finset (Position l)} (hs : S ∈ masks (point l u))
    (big : siteCap u l < (indices (agreements l u L f a (rowTarget l p v))).card) :
    agreementFloor l + rounds l ≤
      (agree (chart (point l u) hs) (fun _ : Fin 0 → Bool => rowTarget l p v)
        (foldAll (chart (point l u) hs) (rounds l) (wireRounds f a l)
          (rowWord (point l u) S L f))).card := by
  let x := point l u
  let D := agreements l u L f a (rowTarget l p v)
  let E := D ∩ area x S
  have loss := area_loss x hs D
  have card : siteCap u l < D.card := lt_of_lt_of_le big card_image_le
  have size : agreementFloor l + rounds l ≤ E.card := by
    have e := card_sdiff_add_card_inter D (area x S)
    unfold siteCap OpeningDraw.ceilingRows at card
    dsimp only [E]
    split at card
    · have h : (redundant x).card ≤ 15 := redundant_bound _ (sparse good l)
      omega
    next hn =>
      have h : (redundant x).card < 1 := fewer_card 1 hn l
      omega
  let embed : ↥E → Fin (area x S).card := fun i =>
    (rowAt x S).symm ⟨i.val,(mem_inter.mp i.property).2⟩
  have pos (i : ↥E) : (rowAt x S (embed i)).val = i.val := by simp [embed]
  have inj : Function.Injective embed := by
    intro i j eq
    exact Subtype.ext ((pos i).symm.trans (eq ▸ pos j))
  rw [← card_attach] at size
  refine size.trans (card_le_card_of_injOn embed ?_ inj.injOn)
  intro i _
  apply (mem_agree _ _ _ _).mpr
  intro b
  change (rowTarget l p v).eval (algebraMap K E2 (wK (x (rowAt x S (embed i)).val))) =
    foldAll (chart x hs) _ _ (rowWord x S L f) _ _
  have hh := (mem_filter.mp (mem_inter.mp i.property).1).2
  rw [folded_chart,pos,chartPayload,ite_eq_left hh.1]
  exact hh.2.symm

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}

def cut (l : Fin 3) (m : Nat) := agreementFloor l + rounds l - m

def ChartInvariant (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (B : Tup E2 (rounds l) → Prop) (W : Tup E2 0 → E2) (σ : E2) : Prop :=
  ∀ S, ∀ hs : S ∈ masks (point l u),
    let dom := chart (point l u) hs
    let Q := rowWord (point l u) S L f
    TViol dom (foldAll dom (rounds l) (wireRounds f a l) Q) W σ
      (agreementFloor l + rounds l) (Samples.degree l)
      (pullAll dom (cut l) (Samples.degree l) (rounds l) (wireRounds f a l) Q B)

theorem invariant_recovery (u : Assignment keys) (good : ¬ crowded (complete L u))
    (big : siteCap (complete L u) l <
      (indices (agreements l (complete L u) L f a (rowTarget l p v))).card)
    {B : Tup E2 (rounds l) → Prop} {W : Tup E2 0 → E2} {σ : E2}
    (inv : ChartInvariant l (complete L u) L f a B W σ)
    (claim : W (fun _ => rowTarget l p v) = σ) :
    ∃ T : Tup E2 (rounds l), DegLE (Samples.degree l) T ∧ ¬ B T ∧
      Deferred.ErasedRows l p L f a v (blockAt l (projected L u)) (T ∘ lanes l) := by
  refine recover_chart u (capped_coverage u good big) (cut l) B ?_
  rintro ⟨S,hs,hb⟩
  refine inv S hs (fun _ => rowTarget l p v) ?_ (chart_count _ good hs big) hb claim
  intro b
  have positive : 0 < RowFold.terms l := by unfold RowFold.terms; split_ifs <;> decide
  have bound := (RowFold.terms_bound l).1
  exact Nat.le_sub_one_of_lt (message_lt positive (by omega) (inputCoeff l p v))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete frozen total)
open OpeningDraw (blocks start threshold grind draws ceilingRows)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def ScheduledHit (s : Sites) (R : Log) : Prop :=
  ∃ k, ∃ hk : k < R.length,
    let q := R[k].1
    let t := history (R.take k) q
    t.length = start (level t.length) ∧ Seen q (openingPlan s (R.take k) q).accept R

theorem escape_scheduled {s : Sites} {L : Log} (h : Escape (restricted s) L) :
    ScheduledHit s (rest keys L) := by
  obtain ⟨clean,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,small,inside⟩ := h
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have prior : ∀ j < 358, Entry (rest keys L) f a j := fun j hj => rest_entry seed (all j hj)
  have nd : ¬FullBad (rest keys L) := sublog_clean clean List.filter_sublist
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [eq]; exact chain_outside seed a _)
  have key : (rest keys L)[k].1 = request f a (start l) := (congrArg Prod.fst hq).trans eq
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  have hist := history_eq nd seed cap prior (start l) (by omega) k hk key
  have sel : openingPlan s ((rest keys L).take k) (rest keys L)[k].1 =
      ⟨blocks l,accepted l (s l (rest keys (L.take i)) (past f a (start l)) L[i].1)⟩ := by
    unfold openingPlan
    rw [hist]
    dsimp only
    rw [past_length,level_start,hpre,hq]
  refine ⟨k,hk,?_,?_⟩
  · rw [hist,past_length,level_start]
  rw [sel]
  have gr := (verified_segment ok hd rep l).2
  refine ⟨nd,segment a (start l) (blocks l),?_,?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,small,a,fun _ => rfl,gr,inside⟩
  · rw [key]; exact segment_recorded prior _ _ bound (squeeze_empty layout l)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X LeanVM.Parameters Finset Deferred
open Table (rest Assignment complete)
open OpeningDraw (start ceilingRows)
open Wire (Answers Front)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}

theorem forced_large (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys)
    (low : LowRule) (l : Fin 3) (v : Input)
    (fixed : ∀ i, ∀ hi : i < L.length, L[i].1 = request f a (start l) →
      SameLow l (low l (rest keys (L.take i)) (past f a (start l)) L[i].1) v)
    (opened : Inside l a (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v)))) :
    ¬ ScheduledHit (limited (complete L u) low) (rest keys L) →
    siteCap (complete L u) l < (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v))).card := by
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep (start l) (by omega)).1
  have eq : L[i].1 = request f a (start l) := congrArg Prod.fst he
  intro no
  by_contra! small
  have nd : ¬ FullBad L := fun h => clean (.inl h)
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
  have hist := past_history nd seed cap (verified_trace ok hd rep) (start l)
    (by omega) i hi eq i le_rfl
  have hv := fixed i hi eq
  rw [eq] at hv
  apply no
  apply escape_scheduled
  refine ⟨nd,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,?_⟩
  dsimp only [restricted,limited]
  rw [eq,sites_fixed hd a _ low l _ hv,prefix_agreement clean hist]
  rw [ite_eq_left small]
  exact ⟨small.trans (cap_le _ _),opened⟩

theorem forced_top (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (low : LowRule)
    (no : ¬ ScheduledHit (limited (complete L u) low) (rest keys L)) :
    siteCap (complete L u) 2 < (indices (agreements 2 (complete L u) L f a
      (Basis.rowTarget 2 p (fun _ _ => 0)))).card := by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  obtain ⟨x,y,z,dec,_,_,hz⟩ := accepted_openings uniq hd rep ok
  refine forced_large clean ok hd rep u low 2 _ (fun _ _ _ => top_low _ _) (inside_logged hz u _ ?_) no
  exact fun r hr => (final_row dec r hr).trans (final_eval hd _)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Deferred (ErasedRows)
open Table (rest)
open OpeningDraw (start ceilingRows)

abbrev LanePolys (l : Fin 3) := Fin (2^rounds l) → E2[X]

def LayerClaim (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (p : Proof) (v : Input) (post : LanePolys l → Prop) : Prop :=
  ∃ (B : Tup E2 (rounds l) → Prop) (W : Tup E2 0 → E2) (σ : E2),
    ChartInvariant l u L f a B W σ ∧ W (fun _ => rowTarget l p v) = σ ∧
    ∀ T, DegLE (Samples.degree l) T → ¬ B T → post (T ∘ lanes l)

def OpeningClaim (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (p : Proof) (v : Input) (low : LowRule) : Prop :=
  (∀ i, ∀ hi : i < L.length, L[i].1 = request f a (start l) →
    SameLow l (low l (rest keys (L.take i)) (past f a (start l)) L[i].1) v) ∧
  Inside l a (indices (agreements l u L f a (rowTarget l p v)))

theorem layer_recovery (u : Assignment keys) (good : ¬ crowded (complete L u))
    (big : siteCap (complete L u) l < (indices (agreements l (complete L u) L f a (rowTarget l p v))).card)
    {post : LanePolys l → Prop} (claim : LayerClaim l (complete L u) L f a p v post) :
    ∃ P, DegLE (Samples.degree l) P ∧ post P ∧ ErasedRows l p L f a v (blockAt l (projected L u)) P := by
  obtain ⟨B,W,σ,inv,eq,out⟩ := claim
  obtain ⟨T,ht,hb,er⟩ := invariant_recovery u good big inv eq
  exact ⟨T ∘ lanes l,fun r => ht (lanes l r),out T ht hb,er⟩

theorem lower_recovery {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u)) (low : LowRule)
    (no : ¬ ScheduledHit (limited (complete L u) low) (rest keys L))
    (op : OpeningClaim l (complete L u) L f a p v low)
    {post : LanePolys l → Prop} (claim : LayerClaim l (complete L u) L f a p v post) :
    ∃ P, DegLE (Samples.degree l) P ∧ post P ∧ ErasedRows l p L f a v (blockAt l (projected L u)) P :=
  layer_recovery u good (forced_large clean ok hd rep u low l v op.1 op.2 no) claim

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Lvm6.CompactB
open Table (rest)

def PublicLanes (vk c : Digest) (p : Proof) (P : LanePolys 0) : Prop :=
  ∃ (q : Stack) (x : Hdr), x.n.toNat = 131072 ∧ x.c' = Wire.digest p 35 ∧ x.h = Wire.digest p 3 ∧
    Rel (Wire.probe.acc vk) c (XB.witOfB x q) ∧ Message 0 P (childMessage q)

def MiddleLanes (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (low : LowRule) (P : LanePolys 1) : Prop :=
  ∃ mid, Message 1 P mid ∧ OpeningClaim 0 u L f a p mid low ∧
    LayerClaim 0 u L f a p mid (PublicLanes vk c p)

def TopLanes (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (low : LowRule) (P : LanePolys 2) : Prop :=
  ∃ top, Message 2 P top ∧ OpeningClaim 1 u L f a p top low ∧
    LayerClaim 1 u L f a p top (MiddleLanes vk c p u L f a low)

def ChainClaim (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (low : LowRule) : Prop :=
  LayerClaim 2 u L f a p (fun _ _ => 0) (TopLanes vk c p u L f a low)

theorem evidence_of_chain {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u)) (low : LowRule)
    (no : ¬ ScheduledHit (limited (complete L u) low) (rest keys L))
    (claim : ChainClaim vk c p (complete L u) L f a low) :
    Deferred.Evidence vk c p L f a (projected L u) := by
  obtain ⟨P,dP,⟨top,mP,op1,h1⟩,eP⟩ :=
    layer_recovery u good (forced_top clean ok hd rep u low no) claim
  obtain ⟨Q,dQ,⟨mid,mQ,op0,h0⟩,eQ⟩ :=
    lower_recovery clean ok hd rep u good low no op1 h1
  obtain ⟨R,dR,⟨q,x,hx,hc,hh,rel,mR⟩,eR⟩ :=
    lower_recovery clean ok hd rep u good low no op0 h0
  exact ⟨q,x,hx,hc,hh,rel,top,mid,⟨P,dP,mP,eP⟩,⟨Q,dQ,mQ,eQ⟩,⟨R,dR,mR,eR⟩⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete frozen total)
open OpeningDraw (blocks start threshold grind draws ceilingRows)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Deferred (density)
open OpeningDraw (glue)

def glueRate (l : Fin 3) : ℝ≥0 := (threshold l / (2:ℝ≥0)^64) * (glue l / (2:ℝ≥0)^128)

theorem reserved (l : Fin 3) (S : Finset Nat) :
    density (accepted l S) + glueRate l ≤ regularRate := by
  by_cases hs : S.card ≤ ceilingRows l
  · exact OpeningDraw.strict_opening l S (accepted l S) hs (fun _ hx => (mem_filter.mp hx).2.2)
  have he : accepted l S = ∅ := by simp [accepted,hs]
  rw [he]
  exact OpeningDraw.strict_opening l ∅ ∅ (by simp) (by simp)

def extraRate (u : Assignment keys) (l : Fin 3) : ℝ≥0 :=
  if multi 1 u then (maskLimit u : ℝ≥0) * glueRate l else glueRate l

theorem union_aux (A : Prop) [Decidable A] (m : Nat) (pos : 1 ≤ m)
    (l : Fin 3) (S : Finset Nat) (small : S.card ≤ if A then ceilingRows l else ceilingRows l - 14) :
    density (accepted l S) + (if A then (m : ℝ≥0) * glueRate l else glueRate l) ≤
      (if A then (m : ℝ≥0) * Deferred.rate else cheap) := by
  by_cases hm : A
  · simp only [ite_eq_left hm]
    have pm : 1 ≤ (m : ℝ≥0) := by exact_mod_cast pos
    have h := (reserved l S).trans ((le_add_of_nonneg_right bot_le).trans regular_budget)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left bot_le pm) (le_refl _)
  · simp only [ite_eq_right hm] at small ⊢
    exact OpeningDraw.cheap_opening l S (accepted l S) small (fun _ hx => (mem_filter.mp hx).2.2)

theorem union_budget (u : Assignment keys) (l : Fin 3) (S : Finset Nat)
    (small : S.card ≤ siteCap u l) :
    density (accepted l S) + extraRate u l ≤ allowance u :=
  union_aux (multi 1 u) (maskLimit u) (by unfold maskLimit; split_ifs <;> decide) l S small

theorem union_rate (u : Assignment keys) (l : Fin 3) (S : Finset Nat) (G : Finset (Draw (blocks l)))
    (small : S.card ≤ siteCap u l)
    (h : density G ≤ extraRate u l) : density (accepted l S ∪ G) ≤ allowance u := by
  refine le_trans ?_ ((add_le_add (le_refl _) h).trans (union_budget u l S small))
  unfold density
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le (accepted l S) G) bot_le

structure SidePlan where
  other : Plan
  extra : (l : Fin 3) → Log → ByteArray → Finset (Draw (blocks l))

def mixed (s : Sites) (P : SidePlan) (R : Log) (q : ByteArray) : Attempt :=
  let t := history R q
  let l := level t.length
  if t.length = start l then ⟨blocks l,accepted l (s l R t q) ∪ P.extra l R q⟩
  else P.other R q

def side (P : SidePlan) (R : Log) (q : ByteArray) : Attempt :=
  let t := history R q
  let l := level t.length
  if t.length = start l then ⟨blocks l,P.extra l R q⟩ else P.other R q

def LocalRates (u : Assignment keys) (P : SidePlan) : Prop :=
  ∀ R q, let t := history R q
         let l := level t.length
         (t.length = start l → density (P.extra l R q) ≤ extraRate u l) ∧
         (t.length ≠ start l → density (P.other R q).accept ≤ allowance u)

theorem mixed_rate (u : Assignment keys) (low : LowRule) (P : SidePlan) (h : LocalRates u P) (R : Log) (q : ByteArray) :
    density (mixed (limited u low) P R q).accept ≤ allowance u := by
  unfold mixed
  dsimp only
  by_cases eq : (history R q).length = start (level (history R q).length)
  · rw [ite_eq_left eq]
    exact union_rate u _ _ _ (limited_size u low _ _ _ _) ((h R q).1 eq)
  · rw [ite_eq_right eq]
    exact (h R q).2 eq

theorem scheduled_mixed {s : Sites} {R : Log} (P : SidePlan) (h : ScheduledHit s R) :
    Hit (mixed s P) 0 R := by
  obtain ⟨i,hi,eq,clean,x,hx,rec⟩ := h
  refine ⟨i,Nat.zero_le _,hi,?_⟩
  unfold mixed
  dsimp only
  rw [ite_eq_left eq]
  exact ⟨clean,x,mem_union_left _ hx,rec⟩

theorem side_mixed (s : Sites) {P : SidePlan} {R : Log} (h : Hit (side P) 0 R) :
    Hit (mixed s P) 0 R := by
  obtain ⟨i,lo,hi,hx⟩ := h
  refine ⟨i,lo,hi,?_⟩
  unfold side at hx
  unfold mixed
  dsimp only at hx ⊢
  let n := (history (R.take i) R[i].1).length
  by_cases eq : n = start (level n)
  · rw [ite_eq_left eq] at hx ⊢
    obtain ⟨clean,x,mem,rec⟩ := hx
    exact ⟨clean,x,mem_union_right _ mem,rec⟩
  · rw [ite_eq_right eq] at hx ⊢
    exact hx

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete frozen total)
open OpeningDraw (blocks start threshold grind draws ceilingRows)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Lvm6.Balanced.Wire

set_option linter.constructorNameAsVariable false in
def withMasks {vk : Digest} (strategy : Assignment keys → Plan)
    (bound : ∀ u, ¬ crowded u → ∀ R q, Deferred.density (strategy u R q).accept ≤ allowance u)
    (cover : ∀ (y : Digest × Proof) L u, Deferred.Failure vk y.1 y.2 L (projected L u) →
      ¬ crowded (complete L u) → Hit (strategy (complete L u)) 0 (rest keys L)) : Joint vk where
  plan := strategy
  cost := charge
  avg := charge_avg
  localBound := fun u hu => by
    by_cases h : crowded u
    · simp [charge,h] at hu
    · rw [charge,ite_eq_right h]; exact bound u h
  covers := fun y L u h => by
    by_cases hc : crowded (complete L u)
    · exact Or.inl (by simp [charge,hc])
    · exact Or.inr (cover y L u h hc)

structure ChainPlan (vk : Digest) where
  low : Assignment keys → LowRule
  attempts : Assignment keys → SidePlan
  rates : ∀ u, ¬ crowded u → LocalRates u (attempts u)
  chain : ∀ (c : Digest) (p : Proof) (L : Log) (f : Front) (a : Answers) (u : Assignment keys),
    ¬ Merkle.Bad L → isS p = true → tag p = true → 12082 ≤ p.size → p.size ≤ 50674 →
    digest p 67 = vk → highGuard p = true → (verify decision vk c p).runLog L = some true →
    decode vk c p = some f → Merkle.replay L f 358 0 .empty #[] = some a → a.size = 358 →
    let t := complete L u
    ¬ crowded t → ¬ ScheduledHit (limited t (low t)) (rest keys L) →
    ¬ Hit (side (attempts t)) 0 (rest keys L) → ChainClaim vk c p t L f a (low t)
  fallback : ∀ (c : Digest) (p : Proof) (L : Log) (u : Assignment keys),
    ¬ Merkle.Bad L → isS p = true → tag p = false → p.size = pz6F →
    (Cert.VSc6 vk c p).runLog L = some true →
    ¬ (∃ w, FallbackE balancedRecovery c p L = some w ∧ Rel (probe.acc vk) c w) →
    ¬ crowded (complete L u) → Hit (side (attempts (complete L u))) 0 (rest keys L)

def joint_of_chain {vk : Digest} (P : ChainPlan vk) : Joint vk := by
  refine withMasks (fun t => mixed (limited t (P.low t)) (P.attempts t))
    (fun t ht => mixed_rate _ _ _ (P.rates t ht)) ?_
  rintro ⟨c,p⟩ L u ⟨clean,hs,h⟩ good
  let t := complete L u
  by_cases op : ScheduledHit (limited t (P.low t)) (rest keys L)
  · exact scheduled_mixed _ op
  apply side_mixed
  rcases h with ⟨tagged,lo,hi,key,guard,ok,f,a,hd,rep,len,miss⟩ | ⟨tagged,len,ok,miss⟩
  · by_contra hn
    have chain := P.chain c p L f a u clean hs tagged lo hi key guard ok hd rep len good op hn
    exact miss (evidence_of_chain clean ok hd rep u good (P.low t) op chain)
  · exact P.fallback c p L u clean hs tagged len ok miss good

theorem certificate_of_chain (plans : ∀ vk, Nonempty (ChainPlan vk)) :
    CertificateR XB.declared6B balanced := by
  apply Deferred.certificate_of_erased
  apply erased_of_joint
  intro vk
  exact (plans vk).map joint_of_chain

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Table (rest)
variable {L : Log} {f : Front} {a : Answers} {l : Fin 3} {i : Nat}

theorem before_root (clean : ¬ Merkle.Bad L) (hi : i < L.length)
    (req : L[i].1 = request f a (rootStep l)) (p : Nat) {r : List UInt8}
    (h : Merkle.rowAt L (Roots.height l) (Roots.root f l) p = some r) :
    Merkle.rowAt (L.take i) (Roots.height l) (Roots.root f l) p = some r := by
  obtain ⟨hp,_,off,pos,_,hr⟩ := root_data f l
  refine Merkle.earlier_row (fun h => clean (.inl h)) _ _ _ ?_ h
  intro e hm eq hs
  exact Merkle.earlier_root (fun h => clean (.inr h)) hi off hm (hs pos) (by
    rw [req,eq,hr]
    simp only [request,previous,ite_eq_right (Nat.ne_of_gt hp),Merkle.root_window])

theorem committed_payload (clean : ¬ Merkle.Bad L) (hi : i < L.length)
    (req : L[i].1 = request f a (rootStep l)) (p : Position l) :
    chartPayload (rest keys (L.take i)) f p = chartPayload L f p := by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  have sub : (rest keys (L.take i)).Sublist L :=
    List.filter_sublist.trans (List.take_sublist _ _)
  have size := (root_data f l).2.2.2.2.1
  unfold chartPayload RowFold.payload
  by_cases left : Rows.shape l (Rows.atRow L f p)
  · have old := before_root clean hi req _ (shaped_row L f p left)
    have hit := transfer_row (uniq.sublist (sub.map _))
      (fun e he hs => List.mem_filter.mpr ⟨he,decide_eq_true fun h => hs (key_size h)⟩)
      _ _ _ (by rw [left.1]; exact size) old
    have same : Rows.atRow (rest keys (L.take i)) f p = Rows.atRow L f p := by
      unfold Rows.atRow
      rw [hit,shaped_row L f p left]
    rw [same]
  · have right : ¬ Rows.shape l (Rows.atRow (rest keys (L.take i)) f p) := by
      intro hr
      have hit := transfer_row uniq (fun _ he _ => sub.subset he) _ _ _
        (by rw [hr.1]; exact size) (shaped_row _ _ _ hr)
      apply left
      unfold Rows.atRow
      rw [hit]
      exact hr
    rw [ite_eq_right right,ite_eq_right left]

theorem committed_word (clean : ¬ Merkle.Bad L) (hi : i < L.length)
    (req : L[i].1 = request f a (rootStep l)) (x : Position l → Word) (S : Finset (Position l)) :
    rowWord x S (rest keys (L.take i)) f = rowWord x S L f := by
  funext b j
  unfold rowWord
  rw [committed_payload clean hi req]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Table (rest)
variable {L : Log} {f : Front} {a : Answers} {l : Fin 3} {i : Nat}

def requestPayload (R : Log) (q : ByteArray) (j : Position l) : ByteArray :=
  let d := xWin q (32 + rootOffset l)
  let r := (Merkle.rowAt R (Roots.height l) d j.val).getD []
  if Rows.shape l r then ⟨(r.drop 1).toArray⟩ else .empty

def requestWord (x : Position l → Word) (S : Finset (Position l)) (R : Log) (q : ByteArray) :
    Wd E2 (area x S).card (rounds l) :=
  fun b j => (Wire.lane l.val (requestPayload R q (rowAt x S j).val) (laneNo (rounds l) b)).toE2

theorem request_word_eq (clean : ¬ Merkle.Bad L) (hi : i < L.length)
    (req : L[i].1 = request f a (rootStep l)) (x : Position l → Word) (S : Finset (Position l)) :
    requestWord x S (rest keys (L.take i)) L[i].1 = rowWord x S L f := by
  rw [← committed_word clean hi req x S]
  have root : xWin L[i].1 (32 + rootOffset l) = Roots.root f l := by
    obtain ⟨pos,_,_,_,_,hr⟩ := root_data f l
    rw [req,hr]
    simp only [request,previous,ite_eq_right (Nat.ne_of_gt pos),Merkle.root_window]
  funext b j
  unfold requestWord requestPayload rowWord
  rw [root]
  rfl

theorem accepted_words {vk c : Digest} {p : Proof} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a) (l : Fin 3) :
    ∃ i, ∃ hi : i < L.length, L[i].1 = request f a (rootStep l) ∧
      ∀ (x : Position l → Word) (S : Finset (Position l)),
        requestWord x S (rest keys (L.take i)) L[i].1 = rowWord x S L f := by
  have bound : rootStep l < 358 := by fin_cases l <;> decide
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep _ bound).1
  have eq : L[j].1 = request f a (rootStep l) := congrArg Prod.fst he
  exact ⟨j,hj,eq,request_word_eq clean hj eq⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

theorem mask_union {α : Type} [Fintype α] [DecidableEq α] (u : Assignment keys)
    (good : ¬ crowded u) (l : Fin 3) (bad : Finset (Position l) → Finset α)
    (r : ℝ≥0) (h : ∀ S ∈ masks (point l u), density (bad S) ≤ r) :
    density ((masks (point l u)).biUnion bad) ≤
      if multi 1 u then (maskLimit u : ℝ≥0) * r else r := by
  let M := masks (point l u)
  have bound : density (M.biUnion bad) ≤ (M.card : ℝ≥0) * r := by
    refine le_trans ?_ ((sum_le_sum h).trans (le_of_eq (by rw [sum_const,nsmul_eq_mul])))
    unfold density
    rw [← sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) bot_le
  split
  · exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mask_limit u good l)) bot_le)
  next hn =>
    have zero := fewer_card 1 hn l
    have one : M.card ≤ 1 := by
      have m := (masks_card _ (sparse good l)).1
      rw [show (redundant (point l u)).card = 0 by omega] at m
      exact m
    exact bound.trans (mul_le_of_le_one_left bot_le (by exact_mod_cast one))

theorem extra_union (u : Assignment keys) (good : ¬ crowded u) (l : Fin 3)
    (bad : Finset (Position l) → Finset (Draw (OpeningDraw.blocks l)))
    (h : ∀ S ∈ masks (point l u), density (bad S) ≤ glueRate l) :
    density ((masks (point l u)).biUnion bad) ≤ extraRate u l :=
  mask_union u good l bad _ h

theorem other_union {n : Nat} (u : Assignment keys) (good : ¬ crowded u) (l : Fin 3)
    (bad : Finset (Position l) → Finset (Draw n))
    (h : ∀ S ∈ masks (point l u), density (bad S) ≤ cheap) :
    density ((masks (point l u)).biUnion bad) ≤ allowance u := by
  refine le_trans (mask_union u good l bad _ h) ?_
  unfold allowance
  split
  · apply mul_le_mul_of_nonneg_left _ bot_le
    exact div_le_div_of_nonneg_right (by norm_num : (2021:ℝ≥0) ≤ 2022) bot_le
  · exact le_rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters
open Lvm6.Subfield32.Whir Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem extension_factor (a : E2) (rs : List FK) (x : FE2) (i : Nat)
    (hx : x.toE2 = aeval a (vanishing i))
    (hr : ∀ j < rs.length, (rs.getD j 0).toBF64 = vanishingAt (i+j) (basisVec (i+j)))
    (j : Nat) (hj : j < rs.length) :
    ((factorList rs x).getD j 0).toE2 = aeval a (normVanishing (i+j)) := by
  induction rs generalizing i x j with
  | nil => simp at hj
  | cons r rs ih =>
    have root : r.toBF64 = vanishingAt i (basisVec i) := by simpa using hr 0 (by simp)
    cases j with
    | zero =>
      rw [factorList,List.getD_cons_zero,m2B_mul,toE2_mul',hx,toE2_ofK',FK.toBF64_inv,root,
        Nat.add_zero,normVanishing,map_mul,aeval_C,mul_comm]
    | succ j =>
      have step : (m2B x (x + FE2.ofK r)).toE2 = aeval a (vanishing (i+1)) := by
        rw [m2B_mul,toE2_mul',toE2_add',hx,toE2_ofK',root,vanishing_succ,map_mul,map_add,aeval_C]
      rw [factorList,List.getD_cons_succ,show i+j.succ = i+1+j by omega]
      refine ih _ _ step ?_ _ (by simpa using hj)
      intro k hk
      have h := hr (k+1) (by simp; omega)
      rw [List.getD_cons_succ,show i+(k+1) = i+1+k by omega] at h
      exact h

theorem extension_at (w : FE2) (j : Nat) (hj : j < 17) :
    ((Wire.factors w).getD j 0).toE2 =
      aeval w.toE2 (normVanishing j) := by
  have hr := Lvm6.Subfield32.Fast.rootsUpTo_spec 20
  rw [factors_list]
  conv => rhs; rw [show j = 0+j from (Nat.zero_add j).symm]
  refine extension_factor w.toE2 _ _ 0 ?_ ?_ j ?_
  · rw [vanishing_zero,aeval_X]
  · intro k hk
    rw [List.length_take,Lvm6.Subfield32.Fast.rootsN,hr.1] at hk
    rw [Nat.zero_add,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD]
    exact hr.2 k (by omega)
  · rw [List.length_take,Lvm6.Subfield32.Fast.rootsN,hr.1]
    omega

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset Polynomial
open Lvm6.Subfield32.Whir
open Wire (Answers Front)
open Table (Assignment)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem extension_weight (w : FE2) (k : Nat) (hk : k ≤ 17) {j : Nat} (hj : j < 2^k) :
    bitWeight ((Wire.factors w).take k) j =
      ((novel j).map (algebraMap K E2)).eval w.toE2 := by
  rw [eval_map,← aeval_def,novel,map_prod,bitWeight,List.length_take,
    factors_length,min_eq_left hk]
  refine Eq.trans ?_ (Finset.prod_subset (range_subset_range.mpr (show k ≤ 64 by omega)) ?_)
  · refine prod_congr rfl fun i hi => ?_
    have lt := mem_range.mp hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt lt,
      ← List.getD_eq_getElem?_getD,extension_at w i (by omega)]
    split <;> simp
  · intro i _ hn
    have le : k ≤ i := le_of_not_gt (fun h => hn (mem_range.mpr h))
    have ht := Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by decide) le))
    simp [ht]

theorem final_extension {vk c : Digest} {p : Proof} {f : Front} (hd : Wire.decode vk c p = some f) :
    ∀ w : FE2, (finalValue f w).toE2 =
      (Basis.rowTarget 2 p (fun _ _ => 0)).eval w.toE2 := by
  intro w
  rw [finalValue,contract_sum,List.length_take,factors_length,show min 9 17 = 9 by decide,
    Basis.rowTarget,Basis.message,eval_finsetSum]
  have sub : range (RowFold.terms 2) ⊆ range (2^9) := range_subset_range.mpr (by decide)
  refine Eq.trans (Finset.sum_subset sub ?_).symm ?_
  · intro i _ hn
    have he : ¬ i < 260 := fun h => hn (mem_range.mpr h)
    rw [top_array hd,ite_eq_right he,zero_mul]
  · refine sum_congr rfl fun j hj => ?_
    have lt : j < 260 := mem_range.mp hj
    rw [top_array hd,ite_eq_left lt,extension_weight w 9 (by decide) (by omega),eval_mul,eval_C]

def ChecksHold (cs : List Wire.Check) (P : E2[X]) : Prop :=
  ∀ c ∈ cs, P.eval c.z.toE2 = c.y.toE2

theorem terminal_samples {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    {x y z : Wire.Opened} (hd : Wire.decode vk c p = some f)
    (ok : Wire.decision f a x y z = true) :
    ChecksHold (lastChecks f a) (Basis.rowTarget 2 p (fun _ _ => 0)) := by
  intro d hd'
  rw [← final_extension hd,final_checks ok d (List.mem_append_left _ hd')]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}

def SampledInvariant (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (B : Tup E2 (rounds l) → Prop) (W : Tup E2 0 → E2) (σ : E2) (cs : List Wire.Check) : Prop :=
  ∀ S, ∀ hs : S ∈ masks (point l u),
    let dom := chart (point l u) hs
    let Q := rowWord (point l u) S L f
    TViol dom (foldAll dom (rounds l) (wireRounds f a l) Q) W σ
      (agreementFloor l + rounds l) (Samples.degree l)
      (fun U => pullAll dom (cut l) (Samples.degree l) (rounds l) (wireRounds f a l) Q B U ∧
        ChecksHold cs (U Fin.elim0))

theorem sampled_layer {u : Assignment keys} {cs : List Wire.Check}
    {B : Tup E2 (rounds l) → Prop} {W : Tup E2 0 → E2} {σ : E2}
    (inv : SampledInvariant l u L f a B W σ cs)
    (eq : W (fun _ => rowTarget l p v) = σ)
    (checks : ChecksHold cs (rowTarget l p v))
    {post : LanePolys l → Prop}
    (out : ∀ T, DegLE (Samples.degree l) T → ¬ B T → post (T ∘ lanes l)) :
    LayerClaim l u L f a p v post := by
  let G := fun U : Tup E2 0 => if ChecksHold cs (U Fin.elim0) then W U else σ + 1
  refine ⟨B,G,σ,?_,?_,out⟩
  · intro S hs dom Q U d many pull
    unfold G
    split
    next h => exact inv S hs U d many ⟨pull,h⟩
    next => simp
  · exact (ite_eq_left checks).trans eq

theorem terminal_chain {vk c : Digest} {u : Assignment keys} {low : LowRule}
    {x y z : Wire.Opened} (hd : Wire.decode vk c p = some f)
    (ok : Wire.decision f a x y z = true)
    {B : Tup E2 (rounds 2) → Prop} {W : Tup E2 0 → E2} {σ : E2}
    (inv : SampledInvariant 2 u L f a B W σ (lastChecks f a))
    (eq : W (fun _ => rowTarget 2 p (fun _ _ => 0)) = σ)
    (out : ∀ T, DegLE (Samples.degree 2) T → ¬ B T →
      TopLanes vk c p u L f a low (T ∘ lanes 2)) :
    ChainClaim vk c p u L f a low :=
  sampled_layer inv eq (terminal_samples hd ok) out

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Wire
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four.Fast
set_option autoImplicit false


def finalState (f : Front) (a : Answers) (x y : Opened) (base : Base) : FE2 × FE2 :=
  let (r0,c0) := rounds f a 6 (samples f a 3 6 45 6)
    [(220,0,0,0),(228,1,222,1),(235,1,230,1),(241,1,237,1),(246,1,243,1),(250,1,248,1)]
  let (r2,c2) := rounds f a 4 (samples f a 252 4 282 6)
    [(288,0,0,0),(294,1,290,1),(299,1,296,1),(303,1,301,1)]
  let (r3,c3) := rounds f a 4 (samples f a 305 4 335 6)
    [(339,0,0,0),(345,1,341,1),(350,1,347,1),(354,1,352,1)]
  let hi0 := ((List.range 6).map (msg f 252)).toArray
  let hi1 := ((List.range 4).map (msg f 305)).toArray
  let s := (List.range 260).map (msg f 356)
  let sa := (s.take 256).toArray
  let top := alphasF 6 r0
  let last := alphasF 4 r3
  let lo := alphasF 4 r2 ++ last
  let (claim,weight) := initial base (draw a 219) lo top s
  let state := (foldsCF 6 r0 claim,weight)
  let state := switchEq 16 (draw a 287) (c0 ++ rowChecks 0 r0 x) hi0 lo sa state
  let state := switchEq 12 (draw a 338) (c2 ++ rowChecks 1 r2 y) hi1 last sa
    (foldsCF 4 r2 state.1,state.2)
  state

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}


def finalClaim (f : Front) (a : Answers) (s : FE2 × FE2) : E2 :=
  Lvm6.Whir.foldsC 4 ((wireRounds f a 2).map RndF.dec) s.1.toE2

theorem terminal_equation {x y z : Wire.Opened} (ok : Wire.decision f a x y z = true) :
    ∃ b, Wire.front f a = some b ∧
      finalClaim f a (Wire.finalState f a x y b) = (Wire.finalState f a x y b).2.toE2 := by
  unfold Wire.decision at ok
  cases he : Wire.front f a with
  | none => rw [he] at ok; contradiction
  | some base =>
    simp only [he,Id.run,pure,Bool.and_eq_true_iff] at ok
    refine ⟨base,rfl,?_⟩
    rw [finalClaim,foldsC_eq]
    exact congrArg FE2.toE2 (eq_of_beq ok.2)

theorem chain_of_terminal {vk c : Digest} {u : Assignment keys} {low : LowRule}
    {x y z : Wire.Opened} (hd : Wire.decode vk c p = some f)
    (ok : Wire.decision f a x y z = true)
    (forward : ∀ b, Wire.front f a = some b →
      let s := Wire.finalState f a x y b
      ∃ (B : Tup E2 (rounds 2) → Prop) (W : Tup E2 0 → E2),
        SampledInvariant 2 u L f a B W (finalClaim f a s) (lastChecks f a) ∧
        W (fun _ => rowTarget 2 p (fun _ _ => 0)) = s.2.toE2 ∧
        ∀ T, DegLE (Samples.degree 2) T → ¬ B T →
          TopLanes vk c p u L f a low (T ∘ lanes 2)) :
    ChainClaim vk c p u L f a low := by
  obtain ⟨b,hb,eq⟩ := terminal_equation ok
  obtain ⟨B,W,inv,weight,out⟩ := forward b hb
  exact terminal_chain hd ok inv (weight.trans eq.symm) out

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
variable {m : Nat}

def axes : (m : Nat) → List FE2 → Fin m → E2
  | 0, _ => Fin.elim0
  | m+1, us => Fin.cons (us.headD 0).toE2 (axes m us.tail)

def passes (cs : List Check) (P : Tup E2 m) : Prop :=
  ∀ c ∈ cs, tensor c.z.toE2 (axes m c.us) P = c.y.toE2

theorem passes_zero (cs : List Check) (P : Tup E2 0) :
    passes cs P ↔ ChecksHold cs (P Fin.elim0) := by
  rfl

theorem passes_append (cs ds : List Check) (P : Tup E2 m) :
    passes (cs ++ ds) P ↔ passes cs P ∧ passes ds P := by
  simp only [passes,List.mem_append,or_imp,forall_and]

def updateOne (a b advice : FE2) (c : Check) : Check :=
  ⟨c.z,c.us.tail,c.y + m2B (a + m2B b c.z + c.us.headD 0) advice⟩

def advance (cs : List Check) (a b : FE2) (advice : Nat → FE2) : List Check :=
  cs.zipIdx.map fun ci => updateOne a b (advice ci.2) ci.1

abbrev LiveIndex (cs : List Check) := {ci : Check × Nat // ci ∈ cs.zipIdx}

def sampleAt (m : Nat) (cs : List Check) (advice : Nat → FE2) (j : LiveIndex cs) :
    Sample E2 (Fin m → Bool) :=
  let c := j.val.1
  live c.z.toE2 (c.us.headD 0).toE2 c.y.toE2 (advice j.val.2).toE2 (axes m c.us.tail)

theorem incoming_iff (cs : List Check) (advice : Nat → FE2) (P : Tup E2 (m+1)) :
    Incoming (sampleAt m cs advice) P ↔ passes cs P := by
  have eq : cs.zipIdx.map Prod.fst = cs := by simp
  constructor
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc : c ∈ cs.zipIdx.map Prod.fst)
    simpa only [axes,tensor,Fin.tail_cons,Fin.cons_zero,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      Valid,sampleAt,live] using h ⟨j,hj⟩
  · intro h j
    have hc : j.val.1 ∈ cs := by
      simpa only [eq] using List.mem_map_of_mem (f := Prod.fst) j.property
    simpa only [axes,tensor,Fin.tail_cons,Fin.cons_zero,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      Valid,sampleAt,live] using h _ hc

theorem updated_iff (cs : List Check) (a b : FE2) (advice : Nat → FE2) (P : Tup E2 m) :
    Updated (sampleAt m cs advice) (a.toE2,b.toE2) P ↔ passes (advance cs a b advice) P := by
  constructor
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    simpa only [updateOne,m2B_mul,toE2_add',toE2_mul',sampleAt,live,CharTwo.sub_eq_add]
      using h ⟨j,hj⟩
  · intro h j
    have hc := h _ (List.mem_map_of_mem (f := fun ci : Check × Nat =>
      updateOne a b (advice ci.2) ci.1) j.property)
    simpa only [updateOne,m2B_mul,toE2_add',toE2_mul',sampleAt,live,CharTwo.sub_eq_add] using hc

end
end Lvm6.Balanced.Adaptive

