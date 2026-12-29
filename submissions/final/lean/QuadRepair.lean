import QuadPair
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import ProjectedSchedule
section SourceQuadSyndrome
namespace Quad.Outer
open Finset
variable {F I:Type} [Field F] [Fintype I] [DecidableEq I] {d:Nat}
abbrev Col (F:Type) (d:Nat):=Fin d→F
def syn (D:I→Col F d) (e:I→F):Col F d :=
  fun r => ∑ i,e i * D i r
def few (b:Nat) (e:I→F) :=
  ∃ S:Finset I,S.card≤b ∧ ∀ i∉S,e i=0
def separates (D:I→Col F d):Prop :=
  ∀ e,few 4 e→syn D e=0→e=0
theorem unique {D:I→Col F d} (hd:separates D) {e u:I→F}
    (h:few 2 e) (k:few 2 u) (hs:syn D e=syn D u):e=u:=by
  obtain ⟨A,hA,ha⟩:=h
  obtain ⟨B,hB,hb⟩:=k
  apply sub_eq_zero.mp
  apply hd
  · refine ⟨A∪B,(card_union_le A B).trans (by omega),?_⟩
    intro i hi
    simp only [mem_union,not_or] at hi
    simp [ha i hi.1,hb i hi.2]
  · funext r
    have he:=congrFun hs r
    simp only [syn] at he
    simp only [syn,Pi.sub_apply,sub_mul,sum_sub_distrib,he,sub_self,Pi.zero_apply]
omit [Fintype I] [DecidableEq I] in
theorem zero_few:few 2 (0:I→F) :=
  ⟨∅,by simp,fun _ _ => rfl⟩
def two (i j:I) (x y:F):I→F :=
  fun t => (if t=i then x else 0) + (if t=j then y else 0)
omit [Fintype I] in
theorem two_few (i j:I) (x y:F):few 2 (two i j x y):=by
  refine ⟨{i,j},?_,?_⟩
  · by_cases he:i=j <;> simp [he]
  · intro t ht
    simp only [mem_insert,mem_singleton,not_or] at ht
    simp [two,ht.1,ht.2]
theorem syn_two (D:I→Col F d) (i j:I) (x y:F) (r:Fin d) :
    syn D (two i j x y) r=x * D i r + y * D j r:=by
  simp [syn,two,add_mul,ite_mul,sum_add_distrib]
def residual (s:Col F d) (r:Fin d) (v:Col F d):Col F d :=
  fun k => v k - (v r / s r) * s k
section Normalize
variable [DecidableEq F]
def lead (v:Col F d) :=
  (List.finRange d).find? fun r => decide (v r≠0)
def unit (v:Col F d):=((lead v).map v).getD 0
def normCol (v:Col F d):Col F d:=fun r => v r / unit v
theorem lead_none {v:Col F d} (h:lead v=none):v=0:=by
  unfold lead at h
  funext i
  have hh:=List.find?_eq_none.mp h i (by simp)
  simpa using hh
theorem lead_nonzero {v:Col F d} {r:Fin d} (h:lead v=some r) :
    v r≠0:=by
  unfold lead at h
  simpa using List.find?_some h
theorem unit_ne {v:Col F d} (h:v≠0):unit v≠0:=by
  cases he:lead v with
  | none => exact (h (lead_none he)).elim
  | some r => exact (show unit v=v r by simp [unit,he]).symm ▸ lead_nonzero he
theorem norm_scale {v w:Col F d} {a:F} (ha:a≠0)
    (h : ∀ i,v i=a * w i):normCol v=normCol w:=by
  have hh:lead v=lead w:=by
    have he:(fun r => decide (v r≠0))=(fun r => decide (w r≠0)):=by
      funext r
      simp [h r,ha]
    unfold lead
    rw [he]
  have hu:unit v=a * unit w:=by
    unfold unit
    rw [hh]
    cases lead w <;> simp [h]
  funext i
  rw [normCol,normCol,hu,h i,mul_div_mul_left _ _ ha]
omit [DecidableEq F] in
def oneCorrection (D:I→Col F d) (s:Col F d) (r:Fin d) (i:I) :=
  two i i (s r / D i r) 0
omit [DecidableEq F] in
theorem one_ok {D:I→Col F d} (hd:separates D)
    (s:Col F d) (r:Fin d) (i:I) (hs:s r≠0)
    (hi:residual s r (D i)=0) :
    syn D (oneCorrection D s r i)=s:=by
  have hv : ∀ k,D i k=D i r / s r * s k :=
    fun k => sub_eq_zero.mp (congrFun hi k)
  have hn:D i r≠0:=by
    intro hz
    have hh:syn D (two i i 1 0)=0:=by
      funext k
      rw [syn_two,hv k]
      simp [hz]
    obtain ⟨S,hS,hf⟩:=two_few i i (1:F) 0
    have he:=congrFun (hd _ ⟨S,by omega,hf⟩ hh) i
    simp [two] at he
  funext k
  rw [oneCorrection,syn_two,hv k,zero_mul,add_zero]
  field_simp
def divisor (D:I→Col F d) (s:Col F d) (r:Fin d) (i j:I) :=
  D i r / s r / unit (residual s r (D i)) -
  D j r / s r / unit (residual s r (D j))
def twoCorrection (D:I→Col F d) (s:Col F d) (r:Fin d) (i j:I) :=
  let den:=divisor D s r i j
  two i j ((unit (residual s r (D i)))⁻¹ / den)
    (- (unit (residual s r (D j)))⁻¹ / den)
theorem two_ok {D:I→Col F d} (hd:separates D) (s:Col F d) (r:Fin d)
    (i j:I) (hij:i≠j) (hi:residual s r (D i)≠0)
    (he:normCol (residual s r (D i))=normCol (residual s r (D j))) :
    syn D (twoCorrection D s r i j)=s:=by
  let a:=(unit (residual s r (D i)))⁻¹
  let b := -(unit (residual s r (D j)))⁻¹
  let c:=divisor D s r i j
  have ha:a≠0:=inv_ne_zero (unit_ne hi)
  have eq : ∀ k,a * D i k + b * D j k=c * s k:=by
    intro k
    calc
      _=c * s k + (normCol (residual s r (D i)) k - normCol (residual s r (D j)) k):=by
        unfold a b c divisor
        simp only [normCol,residual,div_eq_mul_inv]
        ring
      _=c * s k:=by rw [he,sub_self,add_zero]
  have hn:c≠0:=by
    intro hc
    have hs:syn D (two i j a b)=0:=by
      funext k
      rw [syn_two,eq k,hc,zero_mul]
      rfl
    obtain ⟨S,hS,hf⟩:=two_few i j a b
    have hq:=congrFun (hd _ ⟨S,by omega,hf⟩ hs) i
    exact ha (by simpa [two,hij] using hq)
  funext k
  change syn D (two i j (a/c) (b/c)) k=s k
  rw [syn_two,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq k,mul_div_cancel_left₀ _ hn]
end Normalize
end Quad.Outer
end SourceQuadSyndrome
section SourceQuadOuter
namespace Quad.Outer
open Finset
variable {F I:Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] {d:Nat}
omit [Fintype I] in
theorem cases2 {e:I→F} (h:few 2 e) :
    e=0∨(∃ i x,x≠0∧e=two i i x 0) ∨
    ∃ i j x y,i≠j∧x≠0∧y≠0∧e=two i j x y:=by
  obtain ⟨S,hS,hs⟩:=h
  let T:=S.filter fun i => e i≠0
  have ht : ∀ i,i∈T↔e i≠0:=by
    intro i
    exact ⟨fun hm => (mem_filter.mp hm).2,fun he =>
      mem_filter.mpr ⟨Decidable.byContradiction (fun hh => he (hs i hh)),he⟩⟩
  have hc:T.card≤2:=(card_filter_le S _).trans hS
  have:T.card=0∨T.card=1∨T.card=2:=by omega
  rcases this with hz | ho | hp
  · left
    funext i
    have he:=ht i
    rw [card_eq_zero.mp hz] at he
    simpa using he.symm
  · obtain ⟨i,hi⟩:=card_eq_one.mp ho
    right; left
    refine ⟨i,e i,(ht i).mp (by simp [hi]),?_⟩
    funext j
    by_cases hj:j=i
    · simp [two,hj]
    · have he:=ht j
      simp [hi,hj] at he
      simp [two,hj,he]
  · obtain ⟨i,j,hij,hT⟩:=card_eq_two.mp hp
    right; right
    refine ⟨i,j,e i,e j,hij,(ht i).mp (by simp [hT]),(ht j).mp (by simp [hT]),?_⟩
    funext k
    by_cases hki:k=i
    · simp [two,hki,hij]
    by_cases hkj:k=j
    · simp [two,hkj,hij.symm]
    have he:=ht k
    simp [hT,hki,hkj] at he
    simp [two,hki,hkj,he]
omit [DecidableEq F] [Fintype I] [DecidableEq I] in
theorem relation (D:I→Col F d) (s:Col F d) (r:Fin d) (hs:s r≠0)
    (i j:I) (x y:F) (h : ∀ t,x * D i t + y * D j t=s t) (k:Fin d) :
    x * residual s r (D i) k + y * residual s r (D j) k=0:=by
  calc
    _=(x * D i k + y * D j k) - (x * D i r + y * D j r) / s r * s k:=by
      simp only [residual,div_eq_mul_inv]
      ring
    _=0:=by rw [h k,h r,div_self hs,one_mul,sub_self]
theorem collision (D:I→Col F d) (e:I→F) (he:few 2 e)
    (s:Col F d) (eq:syn D e=s) (r:Fin d) (hr:s r≠0)
    (hn : ∀ i,residual s r (D i)≠0) :
    ∃ i j,i≠j∧normCol (residual s r (D i))=normCol (residual s r (D j)):=by
  rcases cases2 he with hz | ⟨i,x,hx,ho⟩ | ⟨i,j,x,y,hij,hx,hy,hp⟩
  · exact (hr (by rw [← eq,hz]; simp [syn])).elim
  · subst e
    have rel:=relation D s r hr i i x 0 (fun k => (syn_two D i i x 0 k).symm.trans (congrFun eq k))
    exfalso
    apply hn i
    funext k
    simpa [hx] using rel k
  · subst e
    have rel:=relation D s r hr i j x y (fun k => (syn_two D i j x y k).symm.trans (congrFun eq k))
    refine ⟨i,j,hij,norm_scale (show -y/x≠0 from div_ne_zero (neg_ne_zero.mpr hy) hx) ?_⟩
    intro k
    rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm,neg_mul]
    exact eq_neg_of_add_eq_zero_left (rel k)
def key (encode:F→Fin (2^32)) (v:Col F d):Nat :=
  (finFunctionFinEquiv (fun r => encode (v r))).val
omit [Field F] [DecidableEq F] in
theorem key_injective {encode:F→Fin (2^32)} (h:Function.Injective encode) :
    Function.Injective (key (d:=d) encode):=by
  intro x y he
  have hh:=(finFunctionFinEquiv (m:=2^32) (n:=d)).injective (Fin.ext he)
  exact funext (fun r => h (congrFun hh r))
variable {n:Nat}
def locate (D:Fin n→Col F d) (pack:Col F d→Nat)
    (s:Col F d) (r:Fin d):Option (Fin n→F) :=
  let R:=fun i => residual s r (D i)
  let xs:=List.finRange n
  match xs.find? (fun i => decide (R i=0)) with
  | some i => some (oneCorrection D s r i)
  | none =>
    match Pair.find (fun i => pack (normCol (R i))) xs with
    | none => none
    | some (i,j) => some (twoCorrection D s r i j)
def correctErrors (D:Fin n→Col F d) (pack:Col F d→Nat) (s:Col F d) :
    Option (Fin n→F) :=
  match lead s with
  | none => some 0
  | some r => locate D pack s r
theorem locate_ok (D:Fin n→Col F d) (hd:separates D)
    (pack:Col F d→Nat) (hinj:Function.Injective pack)
    (e:Fin n→F) (he:few 2 e) (s:Col F d) (eq:syn D e=s)
    (r:Fin d) (hr:s r≠0):locate D pack s r=some e:=by
  let R:=fun i => residual s r (D i)
  let xs:=List.finRange n
  have hmem : ∀ i,i∈xs:=by simp [xs]
  unfold locate
  dsimp only
  cases hf:xs.find? (fun i => decide (R i=0)) with
  | some i =>
    have hh:=List.find?_some hf
    have hi:R i=0:=of_decide_eq_true hh
    have hu:oneCorrection D s r i=e :=
      unique hd (two_few _ _ _ _) he ((one_ok hd s r i hr hi).trans eq.symm)
    exact congrArg some hu
  | none =>
    have hn : ∀ i,R i≠0:=by
      intro i
      simpa using (List.find?_eq_none.mp hf i (hmem i))
    let f:=fun i => pack (normCol (R i))
    change (match Pair.find f xs with
      | none => none
      | some (i,j) => some (twoCorrection D s r i j))=some e
    cases hp:Pair.find f xs with
    | none =>
      obtain ⟨i,j,hij,hh⟩:=collision D e he s eq r hr hn
      exact (hij (Pair.missing f xs hp i j (hmem i) (hmem j) (congrArg pack hh))).elim
    | some pair =>
      obtain ⟨i,j⟩:=pair
      obtain ⟨hij,hh⟩:=Pair.found f xs (List.nodup_finRange _) i j hp
      have ht:=two_ok hd s r i j hij (hn i) (hinj hh)
      exact congrArg some (unique hd (two_few _ _ _ _) he (ht.trans eq.symm))
theorem recover (D:Fin n→Col F d) (hd:separates D)
    (pack:Col F d→Nat) (hinj:Function.Injective pack)
    (e:Fin n→F) (he:few 2 e):correctErrors D pack (syn D e)=some e:=by
  rw [correctErrors]
  cases h:lead (syn D e) with
  | none =>
    have hs:=lead_none h
    have hz:syn D 0=syn D e:=by rw [hs]; funext; simp [syn]
    exact congrArg some (unique hd zero_few he hz)
  | some r => exact locate_ok D hd pack hinj e he _ rfl r (lead_nonzero h)
def restore (D:Fin 84186→Col F 12) (encode:F→Fin (2^32))
    (y:Fin 75→Fin 84186→F) (l:Fin 75) :=
  (correctErrors D (key encode) (syn D (y l))).map fun e => y l - e
theorem restore_outer (D:Fin 84186→Col F 12) (hd:separates D)
    (encode:F→Fin (2^32)) (hi:Function.Injective encode)
    (x y:Fin 75→Fin 84186→F) (hcode : ∀ l,syn D (x l)=0)
    (bad:Finset (Fin 84186)) (hb:bad.card≤2)
    (hgood : ∀ l i,i∉bad→y l i=x l i) (l:Fin 75) :
    restore D encode y l=some (x l):=by
  have he:few 2 (y l - x l):=⟨bad,hb,by
    intro i h
    exact sub_eq_zero.mpr (hgood l i h)⟩
  have hs:syn D (y l - x l)=syn D (y l):=by
    funext r
    have hz:=congrFun (hcode l) r
    simp only [syn] at hz
    simp only [syn,Pi.sub_apply,sub_mul,sum_sub_distrib,hz,Pi.zero_apply,sub_zero]
  unfold restore
  rw [← hs,recover D hd _ (key_injective hi) _ he,Option.map_some,sub_sub_cancel]
end Quad.Outer
end SourceQuadOuter
section SourceQuadSparse
namespace Quad.Sparse
open Outer Finset
variable {H:Type} [Field H] [DecidableEq H] [Fintype H]
    {n:Nat} [NeZero n]
def first (S:Finset (Fin n)):=if h:S.Nonempty then S.min' h else 0
theorem first_mem {S:Finset (Fin n)} (h:S.Nonempty):first S∈S:=by
  simp only [first,h,↓reduceDIte]
  exact min'_mem _ _
def extend (S:Finset (Fin n)) (a : ↥(S.erase (first S))→H) (i:Fin n):H :=
  if i=first S then 1 else if h:i∈S.erase (first S) then a ⟨i,h⟩ else 0
def entries (H:Type) [Field H] [DecidableEq H] [Fintype H]
    (S:Finset (Fin n)):Finset (Fin n→H) :=
  image (extend S) univ
def patterns (H:Type) [Field H] [DecidableEq H] [Fintype H] (n:Nat) [NeZero n] :=
  (range 4).biUnion fun j =>
    ((univ:Finset (Fin n)).powersetCard (j+1)).biUnion (entries H)
def bound (n a:Nat) := ∑ j∈range 4,n.choose (j+1) * a^j
theorem pattern_count :
    (patterns H n).card≤bound n (Fintype.card H):=by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  apply le_trans (card_biUnion_le_card_mul _ _ (Fintype.card H ^ j) ?_)
  · simp
  intro S hS
  have hc:=(mem_powersetCard.mp hS).2
  have hm:=first_mem (S:=S) (card_pos.mp (by omega))
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,card_erase_of_mem hm,hc,
    Nat.add_sub_cancel]
theorem pattern_valid {e:Fin n→H} (h:e∈patterns H n):few 4 e∧e≠0:=by
  obtain ⟨j,hj,hs⟩:=mem_biUnion.mp h
  obtain ⟨S,hS,ha⟩:=mem_biUnion.mp hs
  obtain ⟨a,_,rfl⟩:=mem_image.mp ha
  have hc:=(mem_powersetCard.mp hS).2
  have hm:=first_mem (S:=S) (card_pos.mp (by omega))
  rw [mem_range] at hj
  constructor
  · refine ⟨S,by omega,?_⟩
    intro i hi
    have he:i≠first S:=fun h => hi (h ▸ hm)
    simp [extend,he,hi]
  · intro hh
    have:=congrFun hh (first S)
    simp [extend] at this
theorem witness {d:Nat} {D:Fin n→Col H d} (h : ¬ separates D) :
    ∃ v∈patterns H n,syn D v=0:=by
  unfold separates at h
  push Not at h
  obtain ⟨e,⟨B,hB,he⟩,hz,hne⟩:=h
  let S:=B.filter fun i => e i≠0
  have hm : ∀ i,i∈S↔e i≠0:=by
    intro i
    exact ⟨fun h => (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨Decidable.byContradiction (fun hi => h (he i hi)),h⟩⟩
  have hn:S.Nonempty:=by
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
    exact ⟨i,(hm i).mpr hi⟩
  have hp:=(hm _).mp (first_mem hn)
  have hc:=card_pos.mpr hn
  have hu:=(card_filter_le B (fun i => e i≠0)).trans hB
  change S.card≤4 at hu
  let c:=(e (first S))⁻¹
  let v:=fun i => c * e i
  refine ⟨v,?_,?_⟩
  · refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ S,by omega⟩,?_⟩
    refine mem_image.mpr ⟨fun i => v i.val,mem_univ _,?_⟩
    funext i
    by_cases hi:i=first S
    · simp [hi,extend,v,c,hp]
    by_cases hm':i∈S
    · simp [extend,hi,hm']
    have he':e i=0:=by simpa [hm i] using hm'
    simp [extend,hi,hm',v,he']
  · funext r
    change (∑ i,c * e i * D i r)=0
    simp_rw [mul_assoc]
    rw [← mul_sum]
    change c * syn D e r=0
    rw [hz]
    simp
end Quad.Sparse
end SourceQuadSparse
section SourceQuadCompress
namespace Quad.Compress
open Finset Outer Probe Sparse MvPolynomial
noncomputable section
variable {H F:Type} [Field H] [Field F] [Algebra H F] {n d:Nat}
def mix (e:Fin n→H) (A:Fin n→Table F d):Table F d :=
  fun b => ∑ i,algebraMap H F (e i) * A i b
def value (A:Fin n→Table F d) (z:Point F d) (i:Fin n) :=
  eval z (poly (A i))
theorem value_sum (A:Fin n→Table F d) (e:Fin n→H) (z:Point F d) :
    eval z (poly (mix e A)) = ∑ i,e i • value A z i:=by
  simp only [poly,mix,value,map_sum,map_mul,eval_C,Algebra.smul_def,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]
def checks (split:F →ₗ[H] Col H 4) (A:Fin n→Table F d)
    (z:Triple F d) (i:Fin n):Col H 12 :=
  Fin.append (split (value A z.1 i))
    (Fin.append (split (value A z.2.1 i)) (split (value A z.2.2 i)))
theorem kill (split:F →ₗ[H] Col H 4) (hs:Function.Injective split)
    (A:Fin n→Table F d) (e:Fin n→H) (z:Point F d)
    (h : ∀ j,(∑ i,e i * split (value A z i) j)=0) :
    eval z (poly (mix e A))=0:=by
  apply hs
  rw [map_zero,value_sum,map_sum]
  funext j
  simpa [Finset.sum_apply] using h j
variable [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [NeZero n]
omit [Fintype H] [DecidableEq H] [NeZero n] in
theorem missed (split:F →ₗ[H] Col H 4) (hs:Function.Injective split)
    (A:Fin n→Table F d) (e:Fin n→H) (z:Triple F d)
    (h:syn (checks split A z) e=0):z∈misses (mix e A):=by
  simp only [misses,zeros,mem_product,mem_filter,mem_univ,true_and]
  refine ⟨kill split hs A e z.1 ?_,kill split hs A e z.2.1 ?_,kill split hs A e z.2.2 ?_⟩
  · intro j
    simpa only [syn,checks,Fin.append_left,Pi.zero_apply] using congrFun h (j.castAdd 8)
  · intro j
    simpa only [syn,checks,Fin.append_right,Fin.append_left,Pi.zero_apply] using
      congrFun h (Fin.natAdd 4 (j.castAdd 4))
  · intro j
    simpa only [syn,checks,Fin.append_right,Pi.zero_apply] using
      congrFun h (Fin.natAdd 4 (Fin.natAdd 4 j))
def faithful (H:Type) [Field H] [Algebra H F] (A:Fin n→Table F d):Prop :=
  ∀ e:Fin n→H,few 4 e→e≠0→mix e A≠0
open scoped Classical in
def failures (split:F →ₗ[H] Col H 4) (A:Fin n→Table F d):Finset (Triple F d) :=
  univ.filter fun z => ¬ separates (checks split A z)
omit [Fintype H] [DecidableEq H] [DecidableEq F] [NeZero n] in
theorem fails_iff (split:F →ₗ[H] Col H 4) (A:Fin n→Table F d) (z:Triple F d) :
    z∈failures split A ↔ ¬ separates (checks split A z):=by
  simp [failures]
theorem failures_count (split:F →ₗ[H] Col H 4) (hs:Function.Injective split)
    (A:Fin n→Table F d) (h:faithful H A) :
    (failures split A).card * Fintype.card F ^ 3 ≤
    bound n (Fintype.card H) * (d^3 * Fintype.card (Triple F d)):=by
  have hb:failures split A ⊆ (patterns H n).biUnion (fun e => misses (mix e A)):=by
    intro z hz
    obtain ⟨v,hv,he⟩:=witness ((fails_iff _ _ _).mp hz)
    exact mem_biUnion.mpr ⟨v,hv,missed split hs A v z he⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hb).trans card_biUnion_le))
  rw [sum_mul]
  calc
    _ ≤ ∑ _e∈patterns H n,d^3 * Fintype.card (Triple F d):=by
      apply sum_le_sum
      intro e he
      exact three_count (h e (pattern_valid he).1 (pattern_valid he).2)
    _≤_:=by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ pattern_count
end
end Quad.Compress
end SourceQuadCompress
section SourceQuadFamily
namespace Quad.Family
open Finset Outer Probe Sparse Compress
noncomputable section
set_option maxRecDepth 4096
def options (l n:Nat):Finset (Fin l × Finset (Fin n)) :=
  univ ×ˢ ((range 3).biUnion fun i => (univ:Finset (Fin n)).powersetCard i)
theorem mem_options {l n:Nat} (i:Fin l) (S:Finset (Fin n)) :
    (i,S)∈options l n↔S.card≤2:=by
  simp only [options,mem_product,mem_univ,true_and,mem_biUnion,mem_range,
    mem_powersetCard,subset_univ]
  exact ⟨fun ⟨_,_,h⟩ => by omega,fun h => ⟨S.card,by omega,rfl⟩⟩
theorem options_count (l n:Nat) :
    (options l n).card≤l * ∑ i∈range 3,n.choose i:=by
  rw [options,card_product,card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  apply card_biUnion_le.trans
  simp [card_powersetCard]
theorem options_bound {l n:Nat} (I:Finset (Fin l × Finset (Fin n)))
    (hi : ∀ i∈I,i.2.card≤2):I.card≤l * ∑ i∈range 3,n.choose i:=by
  apply le_trans _ (options_count l n)
  apply card_le_card
  rintro ⟨i,S⟩ hm
  exact (mem_options i S).mpr (hi _ hm)
theorem arithmetic :
    (2500 * ∑ i∈range 3,Nat.choose 2097152 i) * bound 84186 (2^32) * 20^3 =
    ProjectedRS.compression 2097152 2500 2:=by
  simp only [bound,sum_range_succ,sum_range_zero,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
abbrev Index:=Fin 2500 × Finset (Fin 2097152)
abbrev Parity (F:Type):=Fin 84186→Table F 20
variable {F H:Type} [Field H] [Field F] [Algebra H F] [DecidableEq H] [Fintype H]
  [DecidableEq F] [Fintype F]
def bad (split:F →ₗ[H] Col H 4) (I:Finset Index) (A:Index→Parity F) :=
  I.biUnion fun i => failures split (A i)
theorem uniform (split:F →ₗ[H] Col H 4) (hs:Function.Injective split)
    (hH:Fintype.card H=2^32) (hF:Fintype.card F=2^128)
    (I:Finset Index) (hi : ∀ i∈I,i.2.card≤2)
    (A:Index→Parity F) (ha : ∀ i∈I,faithful H (A i)) :
    (bad split I A).card * (2^128)^3 ≤
      ProjectedRS.compression 2097152 2500 2 * Fintype.card (Triple F 20):=by
  have hn:=options_bound I hi
  rw [← arithmetic,← hF,← hH]
  apply (Nat.mul_le_mul_right _ (card_biUnion_le (s:=I)
    (t:=fun i => failures split (A i)))).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _i∈I,bound 84186 (Fintype.card H) * (20^3 * Fintype.card (Triple F 20)):=by
      apply sum_le_sum
      intro i h
      exact failures_count split hs (A i) (ha i h)
    _≤_:=by
      rw [sum_const,smul_eq_mul]
      simpa only [mul_assoc] using Nat.mul_le_mul_right
        (bound 84186 (Fintype.card H) * (20^3 * Fintype.card (Triple F 20))) hn
theorem compression_lt :
    ProjectedRS.compression 2097152 2500 2 * 2^161 < (2^128)^3:=by
  decide +kernel
omit [Fintype H] in
theorem all_rows (split:F →ₗ[H] Col H 4)
    (I:Finset Index) (A:Index→Parity F) (z:Triple F 20)
    (hz:z∉bad split I A) (i:Index) (hi:i∈I)
    (encode:H→Fin (2^32)) (hinj:Function.Injective encode)
    (x y:Fin 75→Fin 84186→H)
    (hc : ∀ l,syn (checks split (A i) z) (x l)=0)
    (S:Finset (Fin 84186)) (hs:S.card≤2)
    (hg : ∀ l a,a∉S→y l a=x l a) (l:Fin 75) :
    restore (checks split (A i) z) encode y l=some (x l):=by
  have hd:separates (checks split (A i) z):=by
    by_contra h
    exact hz (mem_biUnion.mpr ⟨i,hi,(fails_iff _ _ _).mpr h⟩)
  exact restore_outer _ hd encode hinj x y hc S hs hg l
end
end Quad.Family
end SourceQuadFamily
section SourceQuadParity
namespace Quad.Parity
open Finset Outer Probe Compress Family
variable {H F:Type} [Field H] [Field F] [Algebra H F] {k n d:Nat}
structure Plan (H:Type) [Field H] (k n d:Nat) where
  enc:(Fin k→H) →ₗ[H] (Fin n→H)
  row:Fin k→Fin n
  inv:(Fin k→H) →ₗ[H] (Fin k→H)
  left : ∀ x,inv (fun i => enc x (row i))=x
  right : ∀ y i,enc (inv y) (row i)=y i
  slot:(Fin d→Bool)→Option (Fin n)
  covers : ∀ j,(∃ i,row i=j) ∨ ∃ b,slot b=some j
def unpack (P:Plan H k n d) (y:Fin n→H):=P.inv (fun i => y (P.row i))
def residual (P:Plan H k n d):(Fin n→H) →ₗ[H] Table H d where
  toFun y b:=match P.slot b with
    | some j => y j - P.enc (unpack P y) j
    | none => 0
  map_add' x y:=by
    have hu:unpack P (x+y)=unpack P x + unpack P y :=
      map_add P.inv (fun i => x (P.row i)) (fun i => y (P.row i))
    funext b
    cases hs:P.slot b <;> simp [hu,map_add,hs,sub_add_sub_comm]
  map_smul' a x:=by
    have hu:unpack P (a • x)=a • unpack P x :=
      map_smul P.inv a (fun i => x (P.row i))
    funext b
    cases hs:P.slot b <;> simp [hu,map_smul,hs,mul_sub]
theorem residual_zero (P:Plan H k n d) (y:Fin n→H) :
    residual P y=0↔P.enc (unpack P y)=y:=by
  constructor
  · intro h
    funext j
    rcases P.covers j with ⟨i,rfl⟩ | ⟨b,hb⟩
    · exact P.right (fun t => y (P.row t)) i
    have he:=congrFun h b
    apply Eq.symm
    simpa [residual,hb,sub_eq_zero] using he
  · intro h
    funext b
    cases hs:P.slot b <;> simp [residual,hs,h]
def columns (P:Plan H k n d):Fin n→Table F d :=
  fun i b => algebraMap H F (residual P (Pi.single i 1) b)
theorem column_eq (P:Plan H k n d) (y:Fin n→H) (b:Fin d→Bool) :
    mix y (columns P:Fin n→Table F d) b=algebraMap H F (residual P y b):=by
  have he : ∑ i,y i • (Pi.single i 1:Fin n→H)=y:=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hr:=congrArg (fun x => algebraMap H F (residual P x b)) he
  simpa [mix,columns,map_sum,Finset.sum_apply,map_smul] using hr
theorem from_distance (P:Plan H k n d)
    (dist : ∀ x,few 4 (P.enc x)→x=0) :
    faithful H (columns P:Fin n→Table F d):=by
  intro e he hn hm
  have h0:residual P e=0:=by
    funext b
    have hb:=column_eq (F:=F) P e b
    rw [hm] at hb
    exact (algebraMap H F).injective (by simpa using hb.symm)
  have hx:=(residual_zero P e).mp h0
  have he0:=dist (unpack P e) (hx.symm ▸ he)
  rw [he0,map_zero] at hx
  exact hn hx.symm
noncomputable section
theorem checks_zero (split:F →ₗ[H] Col H 4) (A:Fin n→Table F d)
    (y:Fin n→H) (hy:mix y A=0) (z:Triple F d) :
    syn (checks split A z) y=0:=by
  have he : ∀ u:Point F d,∀ j:Fin 4,(∑ i,y i * split (value A u i) j)=0:=by
    intro u j
    have hm:=congrArg split (value_sum A y u)
    rw [hy,map_sum] at hm
    have hz:poly (0:Table F d)=0:=by simp [poly]
    rw [hz,map_zero,map_zero] at hm
    simpa [Finset.sum_apply] using congrFun hm.symm j
  funext j
  refine Fin.addCases (m:=4) (n:=8) ?_ ?_ j
  · intro i
    simpa only [syn,checks,Fin.append_left,Pi.zero_apply] using he z.1 i
  · intro a
    refine Fin.addCases (m:=4) (n:=4) ?_ ?_ a
    · intro i
      simpa only [syn,checks,Fin.append_right,Fin.append_left,Pi.zero_apply] using he z.2.1 i
    · intro i
      simpa only [syn,checks,Fin.append_right,Pi.zero_apply] using he z.2.2 i
theorem check_code (P:Plan H k n d) (split:F →ₗ[H] Col H 4) (z:Triple F d)
    (x:Fin k→H):syn (checks split (columns P) z) (P.enc x)=0:=by
  apply checks_zero
  have he:=(residual_zero P (P.enc x)).mpr (congrArg P.enc (P.left x))
  funext b
  rw [column_eq,he]
  simp
end
end Quad.Parity
end SourceQuadParity
section SourceQuadRepair
namespace Quad.Repair
open Finset Outer Probe Compress Family Parity
noncomputable section
variable {H F:Type} [Field H] [DecidableEq H] [Field F] [Algebra H F] {k:Nat}
abbrev Selected (H:Type) [Field H] (k:Nat):=Plan H k 84186 20
def distance (P:Selected H k):Prop :=
  ∀ x,x≠0→(univ.filter fun i => P.enc x i=0).card≤84121
theorem separates_full (P:Selected H k) (hd:distance P) :
    faithful H (columns P:Parity F):=by
  apply from_distance
  intro x h
  obtain ⟨S,hs,he⟩:=h
  by_contra hn
  have h₁:Sᶜ ⊆ univ.filter (fun i => P.enc x i=0):=by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,he i (mem_compl.mp hi)⟩
  have h₂:=(card_le_card h₁).trans (hd x hn)
  rw [card_compl,Fintype.card_fin] at h₂
  omega
def recover (P:Selected H k) (split:F →ₗ[H] Col H 4) (z:Triple F 20)
    (encode:H→Fin (2^32)) (y:Fin 75→Fin 84186→H) (l:Fin 75) :=
  (restore (checks split (columns P) z) encode y l).map (unpack P)
variable [Fintype H] [Fintype F] [DecidableEq F]
theorem v15 (split:F →ₗ[H] Col H 4) (hs:Function.Injective split)
    (hH:Fintype.card H=2^32) (hF:Fintype.card F=2^128)
    (encode:H→Fin (2^32)) (hinj:Function.Injective encode)
    (I:Finset Index) (hi : ∀ i∈I,i.2.card≤2)
    (P:Index→Selected H k) (hd : ∀ i∈I,distance (P i)) :
    ∃ E:Finset (Triple F 20),
      E.card * (2^128)^3≤ProjectedRS.compression 2097152 2500 2 * Fintype.card (Triple F 20) ∧
      E.card * 2^161 < Fintype.card (Triple F 20) ∧
      ∀ z∉E,∀ i∈I,∀ (m:Fin 75→Fin k→H) (y:Fin 75→Fin 84186→H)
        (S:Finset (Fin 84186)),S.card≤2 →
        (∀ l j,j∉S→y l j=(P i).enc (m l) j) →
        ∀ l,recover (P i) split z encode y l=some (m l):=by
  let A:Index→Parity F:=fun i => columns (P i)
  have he:=uniform split hs hH hF I hi A (fun i h => separates_full (P i) (hd i h))
  refine ⟨bad split I A,he,?_,?_⟩
  · have ht:=Nat.mul_lt_mul_of_pos_right compression_lt (Fintype.card_pos (α:=Triple F 20))
    have hl:=Nat.mul_le_mul_right (2^161) he
    rw [mul_right_comm,mul_right_comm _ _ (2^161)] at hl
    rw [mul_comm ((2^128:Nat)^3) (Fintype.card (Triple F 20))] at ht
    exact Nat.lt_of_mul_lt_mul_right (hl.trans_lt ht)
  · intro z hz i h m y S hS hg l
    have hr:=all_rows split I A z hz i h encode hinj
      (fun l => (P i).enc (m l)) y (fun a => check_code (P i) split z (m a)) S hS hg l
    unfold recover
    change restore (checks split (columns (P i)) z) encode y l=some ((P i).enc (m l)) at hr
    rw [hr,Option.map_some]
    exact congrArg some ((P i).left (m l))
end
end Quad.Repair
end SourceQuadRepair
