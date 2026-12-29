import ProjectedSample
import QuadClaim
import ProjectedGeometry

-- ProjectedLow.lean
section
/- Adapted from the low-rank estimates in profile 111680622. -/


section SourceQuadTaskLowFlag
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {r d:Nat}
def covered (S:Finset (Scalar H)) (d:Nat):Prop :=
  ∃ (b:Scalar H) (w:Fin d→Scalar H),
    ∀ x∈S,x - b∈Submodule.span H (Set.range w)
structure Flag (S:Finset (Scalar H)) (r:Nat) where
  b:Scalar H
  hb:b∈S
  v:Fin r→Scalar H
  hv:LinearIndependent H v
  rep : ∀ i,b + v i∈S
  covers : ∀ x∈S,x - b∈Submodule.span H (Set.range v)
variable {S:Finset (Scalar H)}
theorem directions_le [Fintype H] (v:Fin r→Scalar H) (hv:LinearIndependent H v)
    (w:Fin d→Scalar H) (hw : ∀ i,v i∈Submodule.span H (Set.range w)) :
    r≤d:=by
  have hle:Submodule.span H (Set.range v)≤Submodule.span H (Set.range w) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hw)
  have h (a:Fin r→H) : ∃ c:Fin d→H,∑ i,c i • w i = ∑ i,a i • v i :=
    (Submodule.mem_span_range_iff_exists_fun H).mp (hle
      ((Submodule.mem_span_range_iff_exists_fun H).mpr ⟨a,rfl⟩))
  choose c hc using h
  have hinj:Function.Injective c:=by
    intro a b hab
    apply funext
    apply Fintype.linearIndependent_iffₛ.mp hv
    rw [← hc a,← hc b,hab]
  have hcard:=Fintype.card_le_of_injective c hinj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard
theorem flag_exists [Fintype H] (hs:covered S d) (hne:S.Nonempty) :
    ∃ r≤d,Nonempty (Flag S r):=by
  obtain ⟨b,hb⟩:=hne
  obtain ⟨b₀,w,hw⟩:=hs
  have hbound {k:Nat} (v:Fin k→Scalar H) (hv:LinearIndependent H v)
      (hr : ∀ i,b + v i∈S):k≤d:=by
    apply directions_le v hv w
    intro i
    have hm:=Submodule.sub_mem _ (hw _ (hr i)) (hw _ hb)
    simpa only [sub_sub_sub_cancel_right,add_sub_cancel_left] using hm
  have grow (k:Nat) (hk:k≤d) (v:Fin k→Scalar H) (hv:LinearIndependent H v)
      (hr : ∀ i,b + v i∈S) : ∃ r≤d,Nonempty (Flag S r):=by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨d,le_rfl,⟨⟨b,hb,v,hv,hr,?_⟩⟩⟩
      intro x hx
      by_contra hn
      have h:=hbound _ (Sample.independent_cons v hv (x-b) hn) (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero,add_sub_cancel] using hx
        · simpa only [Fin.cons_succ] using hr j)
      omega
    | of_succ k hk ih =>
      by_cases h : ∀ x∈S,x - b∈Submodule.span H (Set.range v)
      · exact ⟨k,hk.le,⟨⟨b,hb,v,hv,hr,h⟩⟩⟩
      push Not at h
      obtain ⟨x,hx,hn⟩:=h
      apply ih _ (Sample.independent_cons v hv (x-b) hn)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero,add_sub_cancel] using hx
      · simpa only [Fin.cons_succ] using hr j
  exact grow 0 (Nat.zero_le _) Fin.elim0 linearIndependent_empty_type (fun i => Fin.elim0 i)
def spanAt (v:Fin r→Scalar H) (t:Nat):Submodule H (Scalar H) :=
  Submodule.span H (v '' {i | i.val < t})
theorem spanAt_mono (v:Fin r→Scalar H) {t u:Nat} (h:t≤u) :
    spanAt v t≤spanAt v u :=
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)
theorem spanAt_zero (v:Fin r→Scalar H):spanAt v 0 = ⊥ := by
  simp [spanAt]
theorem spanAt_full (v:Fin r→Scalar H):spanAt v r=Submodule.span H (Set.range v):=by
  have he:{i:Fin r | i.val < r}=Set.univ:=Set.eq_univ_of_forall fun i => i.isLt
  rw [spanAt,he,Set.image_univ]
theorem spanAt_eq (v:Fin r→Scalar H) {t:Nat} (ht:t≤r) :
    spanAt v t=Submodule.span H (Set.range fun j:Fin t => v (j.castLE ht)):=by
  unfold spanAt
  congr 1
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i.val,hi⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,j.isLt,rfl⟩
namespace Flag
variable (F:Flag S r)
def part (i:Fin r):Finset (Scalar H) :=
  S.filter fun x => x - F.b∈spanAt F.v (i.val+1)∧x - F.b∉spanAt F.v i.val
theorem part_rep (i:Fin r):F.b + F.v i∈F.part i:=by
  rw [part,mem_filter,add_sub_cancel_left]
  refine ⟨F.rep i,Submodule.subset_span ⟨i,Nat.lt_succ_self _,rfl⟩,?_⟩
  intro h
  apply F.hv.notMem_span i
  refine Submodule.span_mono (Set.image_mono ?_) h
  rintro j hj (he:j=i)
  exact (ne_of_lt hj) (congrArg Fin.val he)
theorem part_covered (i:Fin r):covered (F.part i) (i.val+1):=by
  refine ⟨F.b,fun j => F.v (j.castLE i.isLt),?_⟩
  intro x hx
  rw [← spanAt_eq F.v i.isLt]
  exact (mem_filter.mp hx).2.1
theorem part_lt (i:Fin r):(F.part i).card < S.card:=by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  have hn:=(mem_filter.mp (h F.hb)).2.2
  exact hn (by rw [sub_self]; exact Submodule.zero_mem _)
theorem disjoint_parts:(↑(univ:Finset (Fin r)):Set (Fin r)).PairwiseDisjoint F.part:=by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨hi₁,hi₂⟩:=(mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩:=(mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj₂ (spanAt_mono _ h hi₁)
  · exact hi₂ (spanAt_mono _ h hj₁)
theorem anchor_out:F.b∉univ.biUnion F.part:=by
  intro h
  obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
  apply (mem_filter.mp hi).2.2
  rw [sub_self]
  exact Submodule.zero_mem _
theorem split:S=insert F.b (univ.biUnion F.part):=by
  ext x
  rw [mem_insert,mem_biUnion]
  constructor
  · intro hx
    by_cases he:x=F.b
    · exact Or.inl he
    have hh : ∃ t,x - F.b∈spanAt F.v t:=⟨r,by rw [spanAt_full]; exact F.covers x hx⟩
    have hb:Nat.find hh≤r:=Nat.find_min' hh (by rw [spanAt_full]; exact F.covers x hx)
    have hpos:Nat.find hh≠0:=by
      intro h
      have hm:=Nat.find_spec hh
      rw [h,spanAt_zero,Submodule.mem_bot,sub_eq_zero] at hm
      exact he hm
    have hs:Nat.find hh - 1 + 1=Nat.find hh:=by omega
    refine Or.inr ⟨⟨Nat.find hh - 1,by omega⟩,mem_univ _,mem_filter.mpr ⟨hx,?_,?_⟩⟩
    · change x - F.b∈spanAt F.v (Nat.find hh - 1 + 1)
      rw [hs]
      exact Nat.find_spec hh
    · exact Nat.find_min hh (show Nat.find hh - 1 < Nat.find hh by omega)
  · rintro (rfl | ⟨i,_,hi⟩)
    · exact F.hb
    · exact (mem_filter.mp hi).1
theorem card_eq:S.card=(∑ i,(F.part i).card) + 1:=by
  calc
    S.card=(insert F.b (univ.biUnion F.part)).card:=congrArg Finset.card F.split
    _=_:=by rw [card_insert_of_notMem F.anchor_out,card_biUnion F.disjoint_parts]
end Flag
end
end Lvm6.ProjectedCode.Width25.Low
end SourceQuadTaskLowFlag
section SourceQuadTaskLowExcess
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {S:Finset (Scalar H)} {r:Nat}
def count (L:Scalar H →ₗ[H] H) (z:H) (A:Finset (Scalar H)):Nat :=
  (A.filter fun x => L x=z).card
def occupied (L:Scalar H →ₗ[H] H) (z:H) (b:Scalar H) (A:Fin r→Finset (Scalar H)) :=
  (if L b=z then 1 else 0) + ∑ i,if 0 < count L z (A i) then 1 else 0
def total (P:Domain H) (u:Table H) (y:Row→H) (A:Finset (Scalar H)) :=
  ∑ j,(count (Outer.rows P u j) (y j) A - 1)
theorem split_nat (a:Nat) (f:Fin r→Nat) :
    a + ∑ i,f i - 1 =
      (a + (∑ i,if 0 < f i then 1 else 0) - 1) + ∑ i,(f i - 1):=by
  have he : ∑ i,f i=(∑ i,if 0 < f i then 1 else 0) + ∑ i,(f i - 1):=by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  by_cases hz:(∑ i,if 0 < f i then 1 else 0)=0
  · have hf : ∑ i,(f i - 1)=0:=by
      apply sum_eq_zero_iff.mpr
      intro i hi
      have h:=sum_eq_zero_iff.mp hz i hi
      split at h <;> omega
    omega
  · omega
namespace Flag
variable (F:Flag S r)
theorem split_row (L:Scalar H →ₗ[H] H) (z:H) :
    count L z S - 1 =
      (occupied L z F.b F.part - 1) + ∑ i,(count L z (F.part i) - 1):=by
  have h:count L z S=(if L F.b=z then 1 else 0) + ∑ i,count L z (F.part i):=by
    unfold count
    conv_lhs => rw [F.split,filter_insert]
    split
    · rw [card_insert_of_notMem (show F.b∉(univ.biUnion F.part).filter (fun x => L x=z) from
          fun h => F.anchor_out (mem_filter.mp h).1),
        filter_biUnion,card_biUnion (pairwiseDisjoint_filter F.disjoint_parts _),add_comm]
    · rw [filter_biUnion,card_biUnion (pairwiseDisjoint_filter F.disjoint_parts _),zero_add]
  rw [h]
  exact split_nat _ _
def shifted (i:Fin r):Finset (Scalar H) :=
  (F.part i).image fun x => x - F.b
theorem shifted_card (i:Fin r):(F.shifted i).card=(F.part i).card :=
  card_image_of_injective _ sub_left_injective
theorem shifted_rep (i:Fin r):F.v i∈F.shifted i :=
  mem_image.mpr ⟨_,F.part_rep i,add_sub_cancel_left _ _⟩
theorem shifted_mem (i:Fin r) (x:Scalar H) (hx:x∈F.shifted i) :
    x∈spanAt F.v (i.val+1)∧x∉spanAt F.v i.val:=by
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
  exact (mem_filter.mp ha).2
theorem translate (L:Scalar H →ₗ[H] H) (z:H) :
    occupied L z F.b F.part=occupied L (z - L F.b) 0 F.shifted:=by
  have hc (i:Fin r):count L (z - L F.b) (F.shifted i)=count L z (F.part i):=by
    rw [count,shifted,filter_image,card_image_of_injective _ sub_left_injective,count]
    simp only [map_sub,sub_left_inj]
  simp only [occupied,hc,map_zero,eq_comm (a:=(0:H)),sub_eq_zero,eq_comm (a:=z)]
end Flag
variable [Fintype H]
def crossing (P:Domain H) (u:Table H) (A:Fin r→Finset (Scalar H)) :=
  ∑ j,univ.sup fun z:H => occupied (Outer.rows P u j) z 0 A - 1
theorem Flag.split_total (F:Flag S r) (P:Domain H) (u:Table H) (y:Row→H) :
    total P u y S≤crossing P u F.shifted + ∑ i,total P u y (F.part i):=by
  unfold total crossing
  rw [sum_comm (s:=(univ:Finset (Fin r))),← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [F.split_row,F.translate]
  apply Nat.add_le_add_right
  exact le_sup (f:=fun z:H => occupied (Outer.rows P u j) z 0 F.shifted - 1) (mem_univ _)
def manyZeros (P:Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ v:Scalar H,v≠0 ∧
    84121 < (univ.filter fun j => Outer.rows P u j v=0).card
omit [Fintype H] in
theorem line_row (F:Flag S 1) (L:Scalar H →ₗ[H] H) (z:H) :
    count L z S - 1≤ if L (F.v default)=0 then S.card - 1 else 0:=by
  split
  · exact Nat.sub_le_sub_right (card_le_card (filter_subset _ _)) _
  · rename_i hn
    have h:count L z S≤1:=by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hxz⟩:=mem_filter.mp hx
      obtain ⟨hy,hyz⟩:=mem_filter.mp hy
      have hm:=Submodule.sub_mem _ (F.covers x hx) (F.covers y hy)
      rw [sub_sub_sub_cancel_right,Set.range_unique,Submodule.mem_span_singleton] at hm
      obtain ⟨a,ha⟩:=hm
      have he:=congrArg L ha
      rw [map_smul,smul_eq_mul,map_sub,hxz,hyz,sub_self] at he
      have hz:=(mul_eq_zero.mp he).resolve_right hn
      rw [hz,zero_smul,eq_comm,sub_eq_zero] at ha
      exact ha
    omega
theorem line (F:Flag S 1) (P:Domain H) (u:Table H) (hu:u∉manyZeros P)
    (y:Row→H):total P u y S≤(S.card-1) * 84121:=by
  have h:(univ.filter fun j => Outer.rows P u j (F.v default)=0).card≤84121:=by
    by_contra! hh
    apply hu
    rw [manyZeros,mem_filter_univ]
    exact ⟨F.v default,F.hv.ne_zero _,hh⟩
  apply (sum_le_sum (s:=univ) (fun j _ => line_row F (Outer.rows P u j) (y j))).trans
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ h
end
end Lvm6.ProjectedCode.Width25.Low
end SourceQuadTaskLowExcess
section SourceQuadTaskLowProfile
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def plane:List Nat :=
  [0,0,84121,171992,261127,352470,444290,537834,631527,726705,821851,918339,1014679,1112265,1209622,1308156,1406402,1505772,1604809,1704929,1804680,1905480,2005882,2107306,2208307,2310307,2411864,2514400,2616475,2719513,2822073,2925583,3028600,3132555,3236005,3340381,3444242,3549019]
def envelope:List Nat :=
  [0,0,84121,171992,262070,353702,446525,540303,634871,730107,825912,922210,1018935,1116032,1213684,1311875,1410344,1510191,1608691,1709972,1809250,1910883,2011068,2112771,2213845,2316487,2417457,2520705,2625226,2726701,2830041,2936039,3037967,3142112,3248501,3350813,3455890,3562384]
def cap (d j:Nat) :=
  max ((j-1) * 84121)
    (max (if 2≤d then plane.getD j 0 else 0) (if 3≤d then envelope.getD j 0 else 0))
theorem cap_mono {d e:Nat} (h:d≤e) (j:Nat):cap d j≤cap e j:=by
  unfold cap
  split_ifs <;> omega
theorem cap_37:cap 24 37=3562384:=by decide
def bump:List Nat→List Nat
  | [] => []
  | a :: l => (a+1) :: l
def profiles:Nat→Finset (List Nat)
  | 0 => {[1]}
  | n+1 => (profiles n).image (1 :: ·)∪(profiles n).image bump
theorem profile_count (n:Nat):(profiles n).card≤2^n:=by
  induction n with
  | zero => simp [profiles]
  | succ n ih =>
    rw [profiles,pow_succ,mul_two]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans ih) (card_image_le.trans ih)
def positive (c:List Nat) := ∀ a∈c,0 < a
theorem pos_cons (a:Nat) (l:List Nat) :
    positive (a :: l)↔0 < a∧positive l:=by
  simp [positive]
theorem profile_spec (n:Nat) (c:List Nat) :
    c∈profiles n↔positive c∧c.sum=n+1:=by
  induction n generalizing c with
  | zero =>
    rw [profiles,mem_singleton]
    constructor
    · rintro rfl
      simp [positive]
    · rintro ⟨hp,hs⟩
      cases c with
      | nil => simp at hs
      | cons a l =>
        rw [pos_cons] at hp
        rw [List.sum_cons] at hs
        cases l with
        | nil =>
          simp only [List.sum_nil] at hs
          rw [show a=1 by omega]
        | cons b l =>
          rw [pos_cons] at hp
          rw [List.sum_cons] at hs
          omega
  | succ n ih =>
    rw [profiles,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩) <;> rw [ih] at hl
      · rw [pos_cons,List.sum_cons]
        exact ⟨⟨by decide,hl.1⟩,by omega⟩
      · cases l with
        | nil => simp at hl
        | cons b l =>
          rw [pos_cons,List.sum_cons] at hl
          rw [bump,pos_cons,List.sum_cons]
          exact ⟨⟨Nat.succ_pos _,hl.1.2⟩,by omega⟩
    · rintro ⟨hp,hs⟩
      cases c with
      | nil => simp at hs
      | cons b l =>
        rw [pos_cons] at hp
        rw [List.sum_cons] at hs
        by_cases he:b=1
        · subst b
          exact Or.inl ⟨l,(ih _).mpr ⟨hp.2,by omega⟩,rfl⟩
        · refine Or.inr ⟨(b-1) :: l,(ih _).mpr ?_,?_⟩
          · rw [pos_cons,List.sum_cons]
            exact ⟨⟨by omega,hp.2⟩,by omega⟩
          · rw [bump,Nat.sub_add_cancel hp.1]
variable {r:Nat}
def fits (B:List Nat→Nat):Prop :=
  ∀ {r:Nat},2≤r→ r≤24 → ∀ p:Fin r→Nat,(∀ i,0 < p i)→(∑ i,p i)≤36 →
    B (List.ofFn p) + (∑ i,cap (i.val+1) (p i))≤cap r ((∑ i,p i) + 1)
variable {H:Type} [Field H] [Fintype H]
def violation (P:Domain H) (B:List Nat→Nat) (c:List Nat) :
    Finset (Table H) :=
  univ.filter fun u => ∃ (r:Nat) (v:Fin r→Scalar H) (A:Fin r→Finset (Scalar H)),
    2≤r∧r≤24∧LinearIndependent H v ∧
    (∀ i,v i∈A i) ∧
    (∀ i,∀ x∈A i,x∈spanAt v (i.val+1)∧x∉spanAt v i.val) ∧
    List.ofFn (fun i => (A i).card)=c∧B c < crossing P u A
def rare (P:Domain H) (B:List Nat→Nat):Prop :=
  ∀ c,positive c→c.sum≤36→2≤c.length→c.length≤24 →
    (violation P B c).card * 2^(173+c.sum)≤Fintype.card (Table H)
def failures (P:Domain H) (B:List Nat→Nat) (n:Nat) :=
  (profiles (n+1)).biUnion (violation P B)
def exceptions (P:Domain H) (B:List Nat→Nat) :=
  manyZeros P∪(range 35).biUnion (failures P B)
theorem failures_bound (P:Domain H) (B:List Nat→Nat) (h:rare P B)
    (n:Nat) (hn:n < 35) :
    (failures P B n).card * 2^174≤Fintype.card (Table H):=by
  have hh (c:List Nat) (hc:c∈profiles (n+1)) :
      (violation P B c).card * (2^174 * 2^(n+1))≤Fintype.card (Table H):=by
    obtain ⟨hp,hs⟩:=(profile_spec _ _).mp hc
    by_cases ht:2≤c.length∧c.length≤24
    · rw [← pow_add,show 174 + (n+1)=173 + c.sum by omega]
      exact h c hp (by omega) ht.1 ht.2
    · have he:violation P B c = ∅ := by
        rw [violation,filter_eq_empty_iff]
        intro u _ hu
        obtain ⟨r,v,A,h₁,h₂,_,_,_,rfl,_⟩:=hu
        rw [List.length_ofFn] at ht
        exact ht ⟨h₁,h₂⟩
      rw [he,card_empty,zero_mul]
      exact Nat.zero_le _
  have hb:=Quad.Setup.sum_bound _ _ _ _ hh
  rw [← mul_assoc] at hb
  apply Nat.le_of_mul_le_mul_right _ (by positivity:0 < 2^(n+1))
  rw [mul_comm (Fintype.card (Table H))]
  exact hb.trans (Nat.mul_le_mul_right _ (profile_count _))
theorem exceptions_bound (P:Domain H) (B:List Nat→Nat) (h:rare P B)
    (hz:(manyZeros P).card * 2^174≤Fintype.card (Table H)) :
    (exceptions P B).card * 2^174≤36 * Fintype.card (Table H):=by
  apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
  rw [add_mul]
  have hh:=Quad.Setup.sum_bound (range 35) (failures P B) _ _
    (fun n hn => failures_bound P B h n (mem_range.mp hn))
  rw [card_range] at hh
  apply (Nat.add_le_add hz hh).trans
  rw [show 36=1 + 35 by decide,add_mul,one_mul]
end
end Lvm6.ProjectedCode.Width25.Low
end SourceQuadTaskLowProfile
section SourceQuadTaskLow
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] {P:Domain H}
  {B:List Nat→Nat} {u:Table H} {S:Finset (Scalar H)} {r:Nat}
theorem no_crossing (hu:u∉exceptions P B) (F:Flag S r) (hr:2≤r) (hr':r≤24)
    (hs:S.card≤37) :
    crossing P u F.shifted≤B (List.ofFn fun i => (F.part i).card):=by
  let p:=fun i => (F.part i).card
  have hp (i:Fin r):0 < p i:=card_pos.mpr ⟨_,F.part_rep i⟩
  have hc:S.card=(∑ i,p i) + 1:=F.card_eq
  have ht:r ≤ ∑ i,p i:=by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
      (sum_le_sum (s:=univ) (f:=fun _ => 1) (g:=p) fun i _ => hp i)
  by_contra! h
  apply hu
  rw [exceptions,mem_union,mem_biUnion]
  refine Or.inr ⟨(∑ i,p i) - 2,mem_range.mpr (by omega),?_⟩
  rw [failures,mem_biUnion]
  refine ⟨List.ofFn p,(profile_spec _ _).mpr ⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    exact hp i
  · rw [List.sum_ofFn]
    omega
  · rw [violation,mem_filter_univ]
    refine ⟨r,F.v,F.shifted,hr,hr',F.hv,F.shifted_rep,F.shifted_mem,?_,h⟩
    simp only [F.shifted_card,p]
theorem total_le (hf:fits B) (hu:u∉exceptions P B) (y:Row→H)
    {d:Nat} (hd:d≤24) (hs:S.card≤37) (hc:covered S d) :
    total P u y S≤cap d S.card:=by
  induction hn:S.card using Nat.strong_induction_on generalizing d S with
  | ind n ih =>
    by_cases hsmall:S.card≤1
    · have he:total P u y S=0:=by
        apply sum_eq_zero_iff.mpr
        intro j _
        exact Nat.sub_eq_zero_of_le ((card_le_card (filter_subset _ _)).trans hsmall)
      rw [he]
      exact Nat.zero_le _
    obtain ⟨r,hr,⟨F⟩⟩:=flag_exists hc (card_pos.mp (by omega))
    have hr₀:r≠0:=by
      intro he
      subst r
      have he:=F.card_eq
      rw [univ_eq_empty,sum_empty] at he
      omega
    rw [← hn]
    by_cases hr₂:2≤r
    · let p:=fun i => (F.part i).card
      have hp (i:Fin r):0 < p i:=card_pos.mpr ⟨_,F.part_rep i⟩
      have he:S.card=(∑ i,p i) + 1:=F.card_eq
      have hfit:=hf hr₂ (hr.trans hd) p hp (by omega)
      rw [← he] at hfit
      apply (F.split_total P u y).trans
      refine (Nat.add_le_add (no_crossing hu F hr₂ (hr.trans hd) hs) ?_).trans
        (hfit.trans (cap_mono hr S.card))
      apply sum_le_sum
      intro i _
      have hlt:=F.part_lt i
      exact ih (F.part i).card (by rw [← hn]; exact hlt) (i.isLt.trans_le (hr.trans hd)) (hlt.le.trans hs)
        (F.part_covered i) rfl
    · have he:r=1:=by omega
      subst r
      rw [exceptions,mem_union,not_or] at hu
      exact (line F P u hu.1 y).trans (le_max_left _ _)
omit [Fintype H] in
theorem count_image [DecidableEq (Scalar H)] {n:Nat} (L:Scalar H →ₗ[H] H) (z:H)
    (f:Fin n→Scalar H) (hf:Function.Injective f) (q:Fin n→Prop) [DecidablePred q]
    (h : ∀ i,L (f i)=z↔q i):count L z (univ.image f)=(univ.filter q).card:=by
  rw [count,filter_image,card_image_of_injective _ hf]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter_univ,h]
variable [DecidableEq H]
omit [Fintype H] in
theorem total_image {n:Nat} (P:Domain H) (u:Table H) (y:Row→H)
    (f:Fin n→Scalar H) (hf:Function.Injective f) :
    total P u y (univ.image f) = ∑ j,(hits (matchSet P u y f) j - 1):=by
  apply sum_congr rfl
  intro j _
  apply congrArg (· - 1)
  apply count_image _ _ _ hf
  intro i
  simp only [mem_filter_univ,matchSet]
theorem filter_le {A:Type} (s:Finset A) (p:A→Prop) [DecidablePred p] (t:Finset A)
    (h : ∀ x,p x→x∈t):s.filter p ⊆ t :=
  fun x hx => h x (mem_filter.mp hx).2
theorem subset_exceptions (P:Domain H) (hf:fits B) :
    lowRank P ⊆ exceptions P B:=by
  unfold lowRank
  refine filter_le (univ:Finset (Table H)) _ (exceptions P B) ?_
  intro u hu
  by_contra hn
  refine hu.elim fun y hy => hy.elim fun f h => ?_
  have hi:=h.1
  have he:=h.2.2
  refine h.2.1.elim fun b hb => hb.elim fun v hv => ?_
  have hc:covered (univ.image f) 24:=by
    refine ⟨b,v,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨a,ha⟩:=hv i
    rw [ha,add_sub_cancel_left]
    exact (Submodule.mem_span_range_iff_exists_fun H).mpr ⟨a,rfl⟩
  have hs:(univ.image f).card=37:=by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have ht:=total_le hf hn y le_rfl hs.le hc
  rw [hs,cap_37,total_image P u y f hi] at ht
  exact he.not_ge ht
theorem lowRank_bound (P:Domain H) (hf:fits B) (hr:rare P B)
    (hz:(manyZeros P).card * 2^174≤Fintype.card (Table H)) :
    (lowRank P).card * 2^174≤36 * Fintype.card (Table H) :=
  (Nat.mul_le_mul_right _ (card_le_card (subset_exceptions P hf))).trans
    (exceptions_bound P B hr hz)
theorem lowRank_budget (P:Domain H) (hf:fits B) (hr:rare P B)
    (hz:(manyZeros P).card * 2^174≤Fintype.card (Table H)) :
    (lowRank P).card * 2^174≤59 * Fintype.card (Table H) :=
  (lowRank_bound P hf hr hz).trans (Nat.mul_le_mul_right _ (by decide:36≤59))
end
end Lvm6.ProjectedCode.Width25.Low
end SourceQuadTaskLow
end

-- ProjectedCrossingsCheck.lean
section
/- Adapted from the low-rank estimates in profile 111680622. -/


section SourceQuadTaskLowChoices
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} {r:Nat}
abbrev Coeff (H:Type) (p:Fin r→Nat) :=
  (i:Fin r)→Fin (p i - 1)→Fin (i.val + 1)→H
def extra (p:Fin r→Nat) := ∑ i,(i.val + 1) * (p i - 1)
theorem coeff_count [Fintype H] (p:Fin r→Nat) :
    Fintype.card (Coeff H p)=Fintype.card H ^ extra p:=by
  unfold Coeff
  rw [Fintype.card_pi,extra,← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fun,Fintype.card_fin,pow_mul]
variable [Field H] {p:Fin r→Nat}
def decode (v:Fin r→Scalar H) (a:Coeff H p) (i:Fin r):Finset (Scalar H) :=
  insert (v i) (univ.image fun k => ∑ j,a i k j • v (j.castLE i.isLt))
theorem encode (v:Fin r→Scalar H) (A:Fin r→Finset (Scalar H))
    (hv : ∀ i,v i∈A i) (hc : ∀ i,(A i).card=p i)
    (hm : ∀ i,∀ x∈A i,x∈spanAt v (i.val+1)) :
    ∃ a:Coeff H p,decode v a=A:=by
  let D:=fun i => (A i).erase (v i)
  have hd (i:Fin r):Fintype.card ↥(D i)=p i - 1:=by
    rw [Fintype.card_coe]
    exact (card_erase_of_mem (hv i)).trans (congrArg (· - 1) (hc i))
  let e:=fun i => (Fintype.equivFinOfCardEq (hd i)).symm
  have h (i:Fin r) (k:Fin (p i - 1)) :
      ∃ c:Fin (i.val+1)→H,∑ j,c j • v (j.castLE i.isLt)=(e i k).val:=by
    have hx:=hm i _ (mem_erase.mp (e i k).property).2
    rw [spanAt_eq v i.isLt] at hx
    exact (Submodule.mem_span_range_iff_exists_fun H).mp hx
  choose a ha using h
  refine ⟨a,?_⟩
  funext i
  have he:(univ.image fun k => ∑ j,a i k j • v (j.castLE i.isLt))=D i:=by
    ext x
    simp only [mem_image,mem_univ,true_and,ha]
    constructor
    · rintro ⟨k,rfl⟩
      exact (e i k).property
    · intro hx
      obtain ⟨k,hk⟩:=(e i).surjective ⟨x,hx⟩
      exact ⟨k,congrArg Subtype.val hk⟩
  rw [decode,he]
  exact insert_erase (hv i)
variable [Fintype H]
def fixedViolation (P:Domain H) (B:List Nat→Nat) (p:Fin r→Nat)
    (a:Coeff H p):Finset (Table H) :=
  univ.filter fun u => ∃ v:Fin r→Scalar H,LinearIndependent H v ∧
    (∀ i,∀ x∈decode v a i,x∉spanAt v i.val) ∧
    B (List.ofFn p) < crossing P u (decode v a)
def fixedRare (P:Domain H) (B:List Nat→Nat):Prop :=
  ∀ {r:Nat},2≤r→ r≤24 → ∀ p:Fin r→Nat,(∀ i,0 < p i) →
    (∑ i,p i)≤36 → ∀ a:Coeff H p,
    (fixedViolation P B p a).card * (2^(173 + ∑ i,p i) * Fintype.card H ^ extra p) ≤
      Fintype.card (Table H)
theorem violation_subset (P:Domain H) (B:List Nat→Nat) (p:Fin r→Nat) :
    violation P B (List.ofFn p) ⊆ univ.biUnion (fixedViolation P B p):=by
  unfold violation
  refine filter_le (univ:Finset (Table H)) _ _ ?_
  intro u hu
  rw [mem_biUnion]
  obtain ⟨k,v,A,_,_,hv,ha,hm,he,h⟩:=hu
  have hk:=congrArg List.length he
  rw [List.length_ofFn,List.length_ofFn] at hk
  subst k
  have hc:=List.ofFn_injective he
  obtain ⟨a,rfl⟩:=encode v A ha (fun i => congrFun hc i) (fun i x hx => (hm i x hx).1)
  refine ⟨a,mem_univ _,?_⟩
  rw [fixedViolation,mem_filter_univ]
  exact ⟨v,hv,fun i x hx => (hm i x hx).2,h⟩
theorem rare_of_fixed {P:Domain H} {B:List Nat→Nat} (h:fixedRare P B) :
    rare P B:=by
  intro c hp hs h₂ h₃
  have he : ∑ i,c.get i=c.sum:=by rw [← List.sum_ofFn,List.ofFn_get]
  have hi (a:Coeff H c.get):(fixedViolation P B c.get a).card *
      (2^(173+c.sum) * Fintype.card (Coeff H c.get))≤Fintype.card (Table H):=by
    rw [← he,coeff_count]
    exact h h₂ h₃ c.get (fun i => hp _ (c.get_mem i)) (he.le.trans hs) a
  have hh:=Quad.Setup.sum_bound univ _ _ _ (fun a _ => hi a)
  rw [card_univ,← mul_assoc,mul_comm (Fintype.card (Coeff H c.get))] at hh
  have hsub:=violation_subset P B c.get
  rw [List.ofFn_get] at hsub
  apply (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
  exact Nat.le_of_mul_le_mul_right hh Fintype.card_pos
end
end Lvm6.ProjectedCode.Width25.Low
end SourceQuadTaskLowChoices
section SourceQuadTaskCap
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def allowance (c:List Nat) :=
  cap c.length (c.sum+1) - ∑ i:Fin c.length,cap (i.val+1) (c.get i)
private theorem incremental : ∀ i:Fin 37,∀ r:Fin 4,2≤r.val →
    cap r i * (i.val+1)≤cap r (i.val+1) * i.val:=by decide +kernel
private theorem advance {n r:Nat} (hn:n < 37) (hr:2≤r) :
    cap r n * (n+1)≤cap r (n+1) * n:=by
  by_cases h:r=2
  · subst r
    exact incremental ⟨n,hn⟩ 2 le_rfl
  have he : ∀ i,cap r i=cap 3 i:=by
    intro i
    unfold cap
    simp only [hr,show 3≤r by omega,show 2≤3 by decide,le_refl,ite_true]
  rw [he,he]
  exact incremental ⟨n,hn⟩ 3 (by decide)
private theorem ratio {n r t:Nat} (hn:0 < n) (ht:n≤t)
    (ht':t≤37) (hr:2≤r):cap r n * t≤cap r t * n:=by
  induction t,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    apply Nat.le_of_mul_le_mul_right _ (hn.trans_le h)
    calc
      _=cap r n * i * (i+1):=by ac_rfl
      _≤cap r i * n * (i+1):=Nat.mul_le_mul_right _ (ih (by omega))
      _=cap r i * (i+1) * n:=by ac_rfl
      _≤cap r (i+1) * i * n:=Nat.mul_le_mul_right _ (advance ht' hr)
      _=_:=by ac_rfl
theorem allowance_fits:fits allowance:=by
  intro r hr _ p hp hs
  let n:=(∑ i,p i) + 1
  have hb:(∑ i,cap (i.val+1) (p i))≤cap r n:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos _:0 < n)
    rw [sum_mul]
    calc
      _ ≤ ∑ i,cap r n * p i:=by
        refine sum_le_sum fun i _ => ?_
        have hi:=single_le_sum (s:=univ) (f:=p) (fun j _ => Nat.zero_le (p j)) (mem_univ i)
        exact (Nat.mul_le_mul_right _ (cap_mono i.isLt _)).trans
          (ratio (hp i) (hi.trans (Nat.le_succ _)) (by omega) hr)
      _=cap r n * ∑ i,p i:=(mul_sum _ _ _).symm
      _≤_:=Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hh:allowance (List.ofFn p) =
      cap r n - ∑ i,cap (i.val+1) (p i):=by
    unfold allowance n
    simp [List.sum_ofFn]
    congr 1
    exact Fintype.sum_equiv (finCongr (List.length_ofFn (f:=p))) _ _ (fun _ => rfl)
  rw [hh,Nat.sub_add_cancel hb]
variable {H:Type} [Field H] [DecidableEq H] [Fintype H]
omit [Field H] [DecidableEq H] in
theorem card_field (lift:Fin (2^32) ≃ H):Fintype.card H=2^32:=by
  rw [← Fintype.card_congr lift,Fintype.card_fin]
attribute [local irreducible] Fintype.card Finset.univ
open scoped Classical in
omit [DecidableEq H] in
theorem manyZeros_bound (P:Domain H) (hi:Outer.interp P) (hq:Fintype.card H=2^32) :
    (manyZeros P).card * 2^174≤Fintype.card (Table H):=by
  obtain ⟨B,hB,h⟩:=Outer.setup P hi hq
  have he:manyZeros P ⊆ B:=by
    intro u hu
    rw [manyZeros,mem_filter_univ] at hu
    obtain ⟨x,hx,hc⟩:=hu
    by_contra hn
    exact hc.not_ge (h u hn x hx)
  exact (Nat.mul_le_mul (card_le_card he) (by decide:2^174≤2^178)).trans hB
theorem low_of_crossings (P:Domain H) (lift:Fin (2^32) ≃ H)
    (hi:Outer.interp P) (h:fixedRare P allowance) :
    (lowRank P).card * 2^174≤59 * Fintype.card (Table H) :=
  lowRank_budget P allowance_fits (rare_of_fixed h)
    (manyZeros_bound P hi (card_field lift))
end
end Lvm6.ProjectedCode.Width25.Low
end SourceQuadTaskCap
section SourceProjectedCrossingsCheck
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
noncomputable section
set_option maxRecDepth 8192
variable {r:Nat}
def profileExtra (m r h:Nat):Nat :=
  let e:=m - 1 - r
  r * e - ∑ j∈Ico 1 r,(e - j * (h - 1))
theorem extras_sum (p:Fin r→Nat) (hp : ∀ i,0 < p i) :
    (∑ i,(p i - 1)) + r = ∑ i,p i:=by
  have one : ∑ _i:Fin r,(1:Nat)=r:=by simp
  calc
    _=(∑ i,(p i - 1)) + ∑ _i:Fin r,(1:Nat):=by rw [one]
    _=_:=by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hp i)
private theorem outside_suffix (x:Fin r→Nat) {b:Nat} (hb : ∀ i,x i≤b) (j:Nat) :
    (∑ i,x i) - j * b ≤ ∑ i,if j < r - i.val then x i else 0:=by
  let S:=univ.filter fun i:Fin r => ¬j < r - i.val
  have hc:S.card≤j:=by
    rw [← card_range j]
    apply card_le_card_of_injOn (fun i:Fin r => r - 1 - i.val)
    · intro i hi
      have h:=(mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp only; omega)
    · intro i _ k _ e
      dsimp only at e
      exact Fin.ext (by omega)
  have hs : ∑ i∈S,x i≤j * b:=by
    refine (sum_le_card_nsmul S x b (fun i _ => hb i)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  rw [← sum_filter]
  apply Nat.sub_le_iff_le_add.mpr
  exact (sum_filter_add_sum_filter_not univ (fun i => j < r - i.val) x).symm.le.trans
    (Nat.add_le_add_left hs _)
theorem extra_le_profile (p:Fin r→Nat) (hp : ∀ i,0 < p i)
    {h:Nat} (hh : ∀ i,p i≤h) :
    extra p≤profileExtra ((∑ i,p i)+1) r h:=by
  let x:=fun i => p i - 1
  have he:(∑ i,p i) + 1 - 1 - r = ∑ i,x i:=by
    rw [← extras_sum p hp,Nat.add_sub_cancel,Nat.add_sub_cancel]
  have hs:=sum_le_sum (s:=Ico 1 r) fun j _ =>
    outside_suffix x (fun i => Nat.sub_le_sub_right (hh i) 1) j
  rw [sum_comm] at hs
  unfold profileExtra
  dsimp only
  rw [he]
  suffices extra p + ∑ j∈Ico 1 r,((∑ i,x i) - j * (h - 1))≤r * ∑ i,x i by omega
  apply (Nat.add_le_add_left hs (extra p)).trans
  rw [extra,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have hc:(Ico 1 r).filter (fun j => j < r - i.val)=Ico 1 (r - i.val):=by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  rw [← sum_filter,hc,sum_const,Nat.card_Ico,smul_eq_mul]
  change (i.val + 1) * x i + _≤_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
theorem extra_plane (p:Fin 2→Nat) :
    let m:=(∑ i,p i)+1
    let g:=p 0 + 1
    extra p=(g - 2) + 2 * (m - g - 1):=by
  simp only [extra,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  omega
theorem profile_range (p:Fin r→Nat) (hp : ∀ i,0 < p i) (hr:2≤r) :
    let m:=(∑ i,p i) + 1
    let h:=univ.sup p
    r < m∧(m+r-2)/r≤h∧h≤m-r:=by
  obtain ⟨i,hi,he⟩:=exists_mem_eq_sup univ
    (show (univ:Finset (Fin r)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩) p
  have hx:=single_le_sum (s:=univ) (f:=fun k => p k - 1) (fun k _ => Nat.zero_le _) hi
  have hm:=sum_le_card_nsmul univ p (univ.sup p) (fun k hk => le_sup (f:=p) hk)
  rw [smul_eq_mul,card_univ,Fintype.card_fin,mul_comm] at hm
  change (∑ k,p k)≤univ.sup p * r at hm
  have ha:=extras_sum p hp
  dsimp only
  rw [Nat.div_le_iff_le_mul (by omega:0 < r)]
  omega
def witnessExtra (m r h g:Nat):Nat :=
  if r=2 then g-2 + 2*(m-g-1) else profileExtra m r h
theorem profile_index (p:Fin r→Nat) (hp : ∀ i,0 < p i) :
    let m:=(∑ i,p i) + 1
    let h:=univ.sup p
    ∃ g,(if r=2 then 2≤g∧g < m∧h=max (g-1) (m-g) ∧
      (∃ i:Fin r,i.val=0∧g=p i + 1) else g=0) ∧
      extra p≤witnessExtra m r h g:=by
  dsimp only
  by_cases hn:r=2
  · subst r
    refine ⟨p 0 + 1,?_,?_⟩
    · have he:univ.sup p=max (p 0) (p 1):=by
        apply le_antisymm
        · refine Finset.sup_le ?_
          intro i _
          have:i=0∨i=1:=by omega
          rcases this with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (le_sup (f:=p) (mem_univ _)) (le_sup (f:=p) (mem_univ _))
      rw [ite_eq_left rfl,he,Fin.sum_univ_two]
      have h₀:=hp 0
      have h₁:=hp 1
      exact ⟨by omega,by omega,by omega,0,rfl,rfl⟩
    · rw [witnessExtra,ite_eq_left rfl]
      exact (extra_plane p).le
  · refine ⟨0,by simp [hn],?_⟩
    rw [witnessExtra,ite_eq_right hn]
    exact extra_le_profile p hp (fun i => le_sup (f:=p) (mem_univ i))
open scoped Classical NNReal
theorem crossing_charge {N D m r u v B:Nat} {z y:ℝ≥0}
    (hu:v≤u) (hy:0 < y)
    (hc:(N:ℝ≥0) * y^(B+1)≤D * 2^(32*(r*65536)) * z)
    (ht:(2:ℝ≥0)^(172+m+32*(r*65536+u)) * z≤y^(B+1)) :
    N * (2^(172+m) * (2^32)^v)≤D:=by
  have hpow:(2:ℝ≥0)^(172+m) * (2^32)^v * 2^(32*(r*65536)) ≤
      2^(172+m+32*(r*65536+u)):=by
    rw [← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h:(N:ℝ≥0) * (2^(172+m) * (2^32)^v)≤D:=by
    apply (mul_le_mul_iff_left₀ (pow_pos hy (B+1))).mp
    calc
      _=N * y^(B+1) * (2^(172+m) * (2^32)^v):=by ac_rfl
      _≤D * 2^(32*(r*65536)) * z * (2^(172+m) * (2^32)^v):=mul_le_mul_left hc _
      _=D * ((2^(172+m) * (2^32)^v * 2^(32*(r*65536))) * z):=by ac_rfl
      _≤_:=mul_le_mul_right ((mul_le_mul_left hpow z).trans ht) _
  exact_mod_cast h
structure Transfer where
  bound:Nat
  x:ℝ≥0
  Z:ℝ≥0
def Transfer.check (w:Transfer) (m r h g:Nat):Prop :=
  1 < 2^32 * w.x ∧
    (2:ℝ≥0)^(172+m+32*(r*65536+witnessExtra m r h g)) * ((r+1:ℝ≥0) * w.Z^4194304)
      ≤ (2^32 * w.x)^(w.bound+1)
variable {H:Type} [Field H] [Fintype H]
def Transfer.count (w:Transfer) (P:Domain H) (p:Fin r→Nat)
    (a:Coeff H p):Prop :=
  ((fixedViolation P allowance p a).card:ℝ≥0) * (2^32 * w.x)^(allowance (List.ofFn p)+1) ≤
    Fintype.card (Table H) * 2^(32*(r*65536)) * ((r+1:ℝ≥0) * w.Z^4194304)
theorem fixedRare_of_transfer (P:Domain H) (lift:Fin (2^32) ≃ H)
    (W:Nat→Nat→Nat→Nat→Transfer)
    (test : ∀ m r h g,2≤r→ r≤24→ r < m→m≤37 →
      (m+r-2)/r≤h→h≤m-r →
      (if r=2 then 2≤g∧g < m∧h=max (g-1) (m-g) else g=0) →
      (W m r h g).check m r h g)
    (rows : ∀ {r:Nat},2≤r→ r≤24 → ∀ p:Fin r→Nat,(∀ i,0 < p i) →
      (∑ i,p i)≤36 → ∀ g,(if r=2 then ∃ i:Fin r,i.val=0∧g=p i + 1 else g=0) →
      let w:=W ((∑ i,p i)+1) r (univ.sup p) g
      w.bound≤allowance (List.ofFn p) ∧ ∀ a,w.count P p a) :
    fixedRare P allowance:=by
  intro r hr hr' p hp hs a
  obtain ⟨g,hg,hu⟩:=profile_index p hp
  obtain ⟨hm,hl,hh⟩:=profile_range p hp hr
  obtain ⟨hy,ht⟩:=test _ _ _ g hr hr' hm (by omega) hl hh (by
    by_cases hr₂:r=2 <;> simp only [hr₂,ite_true,ite_false] at hg ⊢
    · exact ⟨hg.1,hg.2.1,hg.2.2.1⟩
    · exact hg)
  obtain ⟨hb,hc⟩:=rows hr hr' p hp hs g (by
    by_cases hr₂:r=2 <;> simp only [hr₂,ite_true,ite_false] at hg ⊢
    · exact hg.2.2.2
    · exact hg)
  have h:=crossing_charge hu (zero_lt_one.trans hy) (hc a)
    (ht.trans (pow_le_pow_right₀ hy.le (Nat.succ_le_succ hb)))
  rw [card_field lift,show 173 + (∑ i,p i)=172 + ((∑ i,p i)+1) by omega]
  exact h
end
end Lvm6.ProjectedCode.Width25.Low
end SourceProjectedCrossingsCheck
end
