import ProjectedShort
import ProjectedPaths

-- ProjectedAuthentication.lean
section
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Lvm.FS (win)
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def Loc.parent (l:Loc):Loc:=⟨l.stage,l.depth-1,l.idx/2⟩
def Loc.sub (l:Loc) (r:ℕ):Loc:=⟨l.stage,l.depth+1,2*l.idx+r⟩
def Loc.b (l:Loc):=widthAt l.stage l.depth
def Loc.g (l:Loc):=2 ^ (height l.stage - l.depth)
def Loc.small (l:Loc):Prop:=l.valid∧l.b < 252
theorem profile {l:Loc} (h:l.small) :
    0 < l.depth∧(l.g,l.b)∈short l.stage:=by
  have he (a:Stage) : ∀ d:Fin 23,d.val≤height a→widthAt a d.val < 252 →
      0 < d.val∧(2^(height a - d.val),widthAt a d.val)∈short a:=by
    cases a <;> decide +kernel
  exact he l.stage ⟨l.depth,(dimensions h.1).1.trans_lt (by decide)⟩ h.1.1 h.2
theorem parse_leaf {a:Stage} {p body:Lvm.FS.Bytes} (h:decodeBody a p=some body)
    {j:ℕ} (hj:j < a.n) (ds:List Digest) :
    parse (leafKey a j ds body)=some ⟨a,height a,j⟩:=by
  rw [parse_iff]
  have hv:(Loc.mk a (height a) j).valid:=⟨le_rfl,by rwa [← (tree_spec a).2.1]⟩
  refine ⟨hv,.inl (leaf_role h _ _),?_⟩
  have hh:=header_lt _ hv
  simp only [Loc.hdr,↓reduceIte] at hh ⊢
  unfold leafKey
  simp only [List.append_assoc]
  exact word_at _ [] _ rfl hh
theorem parse_parent (a:Stage) {d j:ℕ} (hd:d < height a) (hj:j < 2^d)
    (u v:Digest):parse (parentKey a d j u v)=some ⟨a,d,j⟩:=by
  rw [parse_iff]
  have hv:(Loc.mk a d j).valid:=⟨hd.le,hj⟩
  refine ⟨hv,.inr (parent_role ..),?_⟩
  have hh:=header_lt _ hv
  simp only [Loc.hdr,ite_eq_right hd.ne] at hh ⊢
  rw [parentKey_eq]
  simp only [List.append_assoc]
  exact word_at _ [] _ rfl hh
theorem nonce_none (d:Digest) (i:ℕ) (hi:i < 2^32) :
    parse (coinKey d i)=none:=by
  cases he:parse (coinKey d i) with
  | none => rfl
  | some l =>
    have h:=((parse_iff _ _).mp he).2.1
    simp [select_nonce _ hi] at h
theorem children (a:Stage) (d j:ℕ) (u v:Digest) :
    win (parentKey a d j u v) 8=u∧win (parentKey a d j u v) 40=v:=by
  rw [parentKey_eq]
  refine ⟨?_,?_⟩
  · rw [List.append_assoc _ v.toList _]
    apply win_at
    simp
  · apply win_at
    simp
def blocked (l:Loc) (e:ByteArray × Digest):Option (Fin (2^l.b)) :=
  if parse e.1=some l then some (retain l.b e.2)
  else if parse e.1=some l.parent then
    some (retain l.b (win e.1 (if l.idx%2=0 then 8 else 40)))
  else none
def count (l:Loc) (L:Log):=(L.filterMap (blocked l)).length
def forbids (l:Loc) (L:Log):=(L.filterMap (blocked l)).toFinset
theorem count_le (l:Loc) (L:Log):count l L≤L.length:=List.length_filterMap_le _ _
theorem card_le (l:Loc) (L:Log):(forbids l L).card≤count l L :=
  List.toFinset_card_le _
def scan (l:Loc):Log→Prop
  | [] => False
  | (q,d)::R => (parse q=some l∧d∈hits l.b (forbids l R.reverse))∨scan l R
def hit (l:Loc) (L:Log):=scan l L.reverse
theorem hit_append (l:Loc) (L:Log) (q:ByteArray) (d:Digest) :
    hit l (L ++ [(q,d)])↔hit l L∨(parse q=some l∧d∈hits l.b (forbids l L)):=by
  simp [hit,scan,or_comm]
theorem hit_at {l:Loc} {P:Log} {q:ByteArray} {d:Digest}
    (S:Log) (hp:parse q=some l) (hd:d∈hits l.b (forbids l P)) :
    hit l (P ++ (q,d)::S):=by
  induction S using List.reverseRec with
  | nil => exact (hit_append _ _ _ _).mpr (.inr ⟨hp,hd⟩)
  | append_singleton T e ih =>
    obtain ⟨k,a⟩:=e
    rw [← List.cons_append,← List.append_assoc,hit_append]
    exact .inl ih
theorem hit_earlier {l:Loc} {P:Log} {q:ByteArray} {d:Digest}
    (S:Log) (hp:parse q=some l) {e:ByteArray × Digest} (he:e∈P)
    (href:blocked l e=some (retain l.b d)):hit l (P ++ (q,d)::S) :=
  hit_at S hp (mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mpr
    (List.mem_filterMap.mpr ⟨e,he,href⟩)⟩)
def updates (q:ByteArray):Finset Loc :=
  match parse q with
  | none => ∅
  | some l => {l,l.sub 0,l.sub 1}
theorem updates_card (q:ByteArray):(updates q).card≤3:=by
  unfold updates
  split
  · simp
  · apply (card_insert_le _ _).trans
    exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
theorem mem_updates {l:Loc} {q:ByteArray} (hd:0 < l.depth)
    (h:parse q=some l∨parse q=some l.parent):l∈updates q:=by
  rcases h with he | he
  · simp [updates,he]
  · unfold updates
    rw [he]
    apply mem_insert_of_mem
    cases l
    simp only [mem_insert,mem_singleton,Loc.sub,Loc.parent,Loc.mk.injEq,true_and] at *
    omega
theorem count_step (l:Loc) (hd:0 < l.depth) (L:Log) (q:ByteArray) (d:Digest) :
    count l L≤count l (L ++ [(q,d)]) ∧
      count l (L ++ [(q,d)])≤count l L + if l∈updates q then 1 else 0:=by
  simp only [count,List.filterMap_append,List.length_append]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
  split
  · exact (List.length_filterMap_le _ _).trans (by simp)
  · rename_i hn
    have h:=mt (mem_updates (l:=l) (q:=q) hd) hn
    rw [not_or] at h
    simp [blocked,h.1,h.2]
@[irreducible] def locations:Finset Loc :=
  ((({Stage.outer,Stage.middle}:Finset Stage) ×ˢ range 23 ×ˢ range (2^22)).image
    (fun t => Loc.mk t.1 t.2.1 t.2.2)).filter Loc.small
theorem mem_locations {l:Loc}:l∈locations↔l.small:=by
  rw [locations,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  obtain ⟨hd,hi⟩:=dimensions h.1
  refine mem_image.mpr ⟨(l.stage,l.depth,l.idx),?_,rfl⟩
  simp only [mem_product,mem_range,mem_insert,mem_singleton]
  exact ⟨by cases l.stage <;> simp,by omega,hi⟩
def piece (L:Log) (l:Loc):=loc l.stage l.g (count l L) (hit l L)
def V (L:Log) := ∏ l∈locations,piece L l
theorem initial:V []=1:=by
  apply prod_eq_one
  intro l _
  have hK:=factor_ge l.stage l.g
  simp [piece,loc,count,hit,scan,hK]
theorem piece_ge (L:Log) (l:Loc):1≤piece L l:=loc_ge ..
theorem V_ge (L:Log):1≤V L:=one_le_prod₀ (by
  intro l _
  exact piece_ge _ _)
def inc (q:ByteArray) (l:Loc):ℝ:=if l∈updates q then 1+c else 1
def spike (L:Log) (q:ByteArray) (d:Digest) (l:Loc):ℝ :=
  if parse q=some l then
    1+if d∈hits l.b (forbids l L) then bonus l.stage l.g (count l L) else 0
  else 1
theorem spike_ge (L:Log) (q:ByteArray) (d:Digest) (l:Loc) :
    1≤spike L q d l:=by
  unfold spike
  split_ifs
  · exact le_add_of_nonneg_right (le_max_left _ _)
  · simp
  · exact le_rfl
theorem inc_ge (q:ByteArray) (l:Loc):1≤ inc q l:=by
  unfold inc
  split
  · exact le_add_of_nonneg_right c_pos.le
  · exact le_rfl
theorem piece_step (L:Log) (q:ByteArray) (d:Digest) {l:Loc} (hl:l∈locations) :
    piece L l≤piece (L ++ [(q,d)]) l ∧
    piece (L ++ [(q,d)]) l≤piece L l * inc q l * spike L q d l:=by
  obtain ⟨hd,_⟩:=profile (mem_locations.mp hl)
  obtain ⟨hu,hv⟩:=count_step l hd L q d
  have hn:piece L l≤piece L l * inc q l * spike L q d l :=
    (le_mul_of_one_le_right (zero_le_one.trans (piece_ge _ _)) (inc_ge _ _)).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (piece_ge _ _))
        (zero_le_one.trans (inc_ge _ _))) (spike_ge ..))
  by_cases he:count l (L ++ [(q,d)])=count l L
  · have hf:parse q≠some l:=by
      intro hh
      simp [count,blocked,hh] at he
    have hm:piece (L ++ [(q,d)]) l=piece L l:=by
      simp [piece,he,hit_append,hf]
    exact ⟨hm.ge,hm.le.trans hn⟩
  · have hj:l∈updates q:=by by_contra hh; rw [ite_eq_right hh] at hv; omega
    rw [ite_eq_left hj] at hv
    have hk:count l (L ++ [(q,d)])=count l L+1:=by omega
    have h:=loc_step l.stage l.g (count l L) (hit l L)
      (parse q=some l∧d∈hits l.b (forbids l L))
    simp only [piece,hit_append,hk,inc,ite_eq_left hj]
    by_cases hp:parse q=some l
    · simpa only [spike,hp,ite_true,true_and] using h
    · simpa only [spike,hp,ite_false,false_and,add_zero] using h
theorem inc_prod (q:ByteArray):(∏ l∈locations,inc q l)≤(1+c)^3:=by
  unfold inc
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one]
  apply pow_le_pow_right₀ (le_add_of_nonneg_right c_pos.le)
  exact (card_le_card (fun l h => (mem_filter.mp h).2)).trans (updates_card q)
theorem product_step (L:Log) (q:ByteArray) (d:Digest) :
    V L≤V (L ++ [(q,d)]) ∧
    V (L ++ [(q,d)])≤V L * (1+c)^3 * ∏ l∈locations,spike L q d l:=by
  refine ⟨prod_le_prod₀ (fun _ _ => zero_le_one.trans (piece_ge ..))
    (fun l hl => (piece_step L q d hl).1),?_⟩
  refine (prod_le_prod₀ (fun _ _ => zero_le_one.trans (piece_ge ..))
    (fun l hl => (piece_step L q d hl).2)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inc_prod q) (zero_le_one.trans (V_ge L)))
    (zero_le_one.trans (one_le_prod₀ (fun _ _ => spike_ge ..)))
def potential (L:Log):=cost L.length (V L)
theorem empty:potential []=0:=by
  simp [potential,initial,cost,G]
theorem active {L:Log} (hl:L.length < logCap) {q:ByteArray} {l:Loc}
    (hq:parse q=some l) (hs:l.small) :
    mean (fun d => potential (L ++ [(q,d)])) + 24 / (2048 * 2^128) ≤
      potential L + (charge .shortLabel:ℝ):=by
  have hm (d:Digest) : ∏ j∈locations,spike L q d j=spike L q d l:=by
    refine prod_eq_single_of_mem l (mem_locations.mpr hs) ?_
    intro j _ hj
    simp [spike,hq,Ne.symm hj]
  have hn:=(count_le l L).trans hl.le
  simp only [potential,List.length_append,List.length_singleton]
  refine short_charge L.length l.stage l.g l.b (profile hs).2 (count l L) hn
    (forbids l L) (card_le ..) (V L) (zero_le_one.trans (V_ge _)) _
    (fun d => (product_step L q d).1) ?_
  intro d
  have h:=(product_step L q d).2
  rw [hm,spike,ite_eq_left hq] at h
  exact h
theorem inactive (L:Log) (q:ByteArray) (d:Digest)
    (hq : ∀ l,parse q=some l → ¬l.small) :
    potential (L ++ [(q,d)])≤potential L:=by
  have hm : ∏ j∈locations,spike L q d j=1:=by
    refine prod_eq_one ?_
    intro j hj
    have ht:parse q≠some j:=fun h => hq j h (mem_locations.mp hj)
    simp [spike,ht]
  have hc:(1+c)^3≤1+(rho:ℝ):=by
    unfold c rho
    norm_num
  have h:=(product_step L q d).2
  rw [hm,mul_one,mul_comm] at h
  simp only [potential,List.length_append,List.length_singleton]
  exact quiet _ _ _ (h.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (V_ge _))))
theorem nonce_quiet (L:Log) (seed d:Digest) (i:ℕ) (hi:i < 2^32) :
    potential (L ++ [(coinKey seed i,d)])≤potential L :=
  inactive L _ _ (by simp [nonce_none _ _ hi])
def affected (a:Stage) (L:Log):Finset Loc :=
  locations.filter fun l => l.stage=a∧hit l L
def leaves (a:Stage) (l:Loc):Finset (Site a) :=
  univ.filter fun j => j.val / l.g=l.idx
def prior (a:Stage) (L:Log):Finset (Site a) :=
  (affected a L).biUnion (leaves a)
theorem leaves_card (a:Stage) (l:Loc):(leaves a l).card≤l.g:=by
  have hp:0 < l.g:=by unfold Loc.g; positivity
  refine le_trans ?_ (card_range l.g).le
  refine card_le_card_of_injOn (fun j:Site a => j.val % l.g) (t:=range l.g)
    (fun j _ => mem_range.mpr (Nat.mod_lt _ hp)) ?_
  intro j hj i hi hj'
  have he:=(mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  apply Fin.ext
  have hu:=Nat.mod_add_div j.val l.g
  dsimp only at hj'
  rw [he,hj',Nat.mod_add_div] at hu
  exact hu.symm
theorem coverage (a:Stage) (L:Log) :
    (factor a (prior a L).card:ℝ)≤V L:=by
  apply covers a (affected a L) (leaves a) Loc.g (fun l _ => leaves_card a l)
  have hs:=filter_subset (fun l => l.stage=a∧hit l L) locations
  have he:(∏ j∈affected a L,(factor a j.g:ℝ)) =
      ∏ j∈affected a L,piece L j:=by
    apply prod_congr rfl
    intro j hj
    obtain ⟨he,hh⟩:=(mem_filter.mp hj).2
    simp [piece,loc,hh,he]
  rw [he]
  exact prod_le_prod_of_subset_of_one_le₀ hs
    (fun _ _ => zero_le_one.trans (piece_ge ..)) (fun _ _ _ => piece_ge ..)
theorem prior_bound (a:Stage) {L:Log} (hl:L.length≤logCap) (hc:potential L < 1) :
    (prior a L).card < a.drift :=
  drift_bound a L.length hl (V L) hc _ (coverage a L)
theorem nonroot_fee {q:ByteArray} {l:Loc} (hq:parse q=some l)
    (hd:0 < l.depth):fee q=0:=by
  obtain ⟨hv,ht,he⟩:=(parse_iff q l).mp hq
  apply fee_plain
  · apply suffixed_class
    by_contra hn
    simp only [select,ite_eq_right hn] at ht
    split_ifs at ht <;> simp at ht
  · intro hh
    have hj:=hh.2.2
    rw [he] at hj
    rcases hj with hj|hj
    · have h0:l=⟨.outer,0,0⟩:=header_inj hv (by unfold Loc.valid; decide +kernel) hj
      rw [h0] at hd
      exact Nat.lt_irrefl _ hd
    · have h0:l=⟨.middle,0,0⟩:=header_inj hv (by unfold Loc.valid; decide +kernel) hj
      rw [h0] at hd
      exact Nat.lt_irrefl _ hd
def Wide (L:Log) := ∃ l:Loc,l.valid∧l.b=252∧hit l L
def wideBad (L:Log) (q:ByteArray):Finset Digest :=
  univ.filter fun d => Wide (L ++ [(q,d)])
theorem neighbors {L:Log} (hw : ¬Wide L) {q:ByteArray} {d:Digest}
    (h:d∈wideBad L q) :
    ∃ l:Loc,parse q=some l∧l.b=252∧d∈hits l.b (forbids l L):=by
  obtain ⟨l,hv,hb,hh⟩:=(mem_filter.mp h).2
  have ha:=(hit_append ..).mp hh
  exact ⟨l,(ha.resolve_left (fun h => hw ⟨l,hv,hb,h⟩)).1,hb,
    (ha.resolve_left (fun h => hw ⟨l,hv,hb,h⟩)).2⟩
theorem wide_step {L:Log} {q:ByteArray} {l:Loc} (hw : ¬Wide L)
    (hq:parse q=some l) (hb:l.b=252) (hc : ¬Bad L)
    (hf:q∉L.map Prod.fst) (hl:L.length < logCap) :
    mass (badAnswers L q∪wideBad L q)≤nn (charge .longLabel):=by
  have hd:0 < l.depth:=by
    by_contra! hh
    simp [Loc.b,widthAt,Nat.eq_zero_of_le_zero hh] at hb
  have hs:wideBad L q ⊆ hits l.b (forbids l L):=by
    intro d h
    obtain ⟨l',he,_,hm⟩:=neighbors hw h
    have he':=Option.some.inj (hq.symm.trans he)
    exact he' ▸ hm
  have hc':=budget hc hf hl
  rw [nonroot_fee hq hd,Nat.cast_zero,mul_zero,add_zero] at hc'
  refine (mass_union _ _).trans ((add_le_add hc' (mass_mono hs)).trans ?_)
  rw [add_comm]
  have hκ : ∀ b,b=252 → ∀ f:Finset (Fin (2^b)),f.card≤logCap →
      mass (hits b f) + 24 / (2048*2^128)≤nn (charge .longLabel):=by
    intro b he
    subst b
    exact wide_budget
  exact hκ _ hb _ ((card_le _ _).trans ((count_le _ _).trans hl.le))
theorem small_step {L:Log} {q:ByteArray} {l:Loc} (hs:l.small)
    (hq:parse q=some l) (hc : ¬Bad L) (hf:q∉L.map Prod.fst) (hl:L.length < logCap) :
    mean (fun d => potential (L ++ [(q,d)])) + (mass (badAnswers L q):ℝ) ≤
      potential L + (charge .shortLabel:ℝ):=by
  have hc':=budget hc hf hl
  rw [nonroot_fee hq (profile hs).1,Nat.cast_zero,mul_zero,add_zero] at hc'
  have ht:=NNReal.coe_le_coe.mpr hc'
  push_cast at ht
  apply le_trans _ (active hl hq hs)
  exact add_le_add_right ht _
end
end Lvm6.ProjectedShort
end

-- ProjectedDiscrepancy.lean
section
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Lvm.FS (win)
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
abbrev Entry:=ByteArray × Digest
def child (j:ℕ) (p:Entry):=win p.1 (if j%2=0 then 8 else 40)
def first (P:Log) (l:Loc) (p e:Entry):Prop :=
  e∈P∧parse e.1=some l∧trim l.b e.2=child l.idx p ∧
    P.idxOf e < P.idxOf p ∧
    ∀ f∈P,parse f.1=some l→trim l.b f.2=child l.idx p→P.idxOf e≤P.idxOf f
def named (P:Log) (a:Stage) (root:Digest):ℕ→ℕ→Entry→Prop
  | 0,j,e => j=0∧e∈P∧e.2=root
  | d+1,j,e => ∃ p,named P a root d (j/2) p∧first P ⟨a,d+1,j⟩ p e
theorem named_mem {P:Log} {a:Stage} {root:Digest} {d j:ℕ} {e:Entry}
    (h:named P a root d j e):e∈P:=by
  cases d with
  | zero => exact h.2.1
  | succ d =>
    obtain ⟨p,_,he⟩:=h
    exact he.1
theorem idx_inj {P:Log} {e f:Entry} (he:e∈P) (hf:f∈P)
    (h:P.idxOf e=P.idxOf f):e=f:=by
  have h1:=List.idxOf_lt_length_of_mem he
  have h2:=List.idxOf_lt_length_of_mem hf
  have hx:P[P.idxOf e]? = P[P.idxOf f]? := by rw [h]
  rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,List.getElem_idxOf,List.getElem_idxOf] at hx
  exact Option.some.inj hx
theorem named_unique {P:Log} (hP : ¬ Bad P) {a:Stage} {root:Digest}
    {d j:ℕ} {e f:Entry} (he:named P a root d j e) (hf:named P a root d j f) :
    e=f:=by
  induction d generalizing j e f with
  | zero =>
    refine idx_inj he.2.1 hf.2.1 (unique_answer hP
      (List.idxOf_lt_length_of_mem he.2.1) (List.idxOf_lt_length_of_mem hf.2.1) ?_)
    rw [List.getElem_idxOf,List.getElem_idxOf,he.2.2,hf.2.2]
  | succ d ih =>
    obtain ⟨p,hp,he⟩:=he
    obtain ⟨u,hu,hf⟩:=hf
    obtain rfl:=ih hp hu
    exact idx_inj he.1 hf.1 (le_antisymm
      (he.2.2.2.2 f hf.1 hf.2.1 hf.2.2.1) (hf.2.2.2.2 e he.1 he.2.1 he.2.2.1))
theorem chronological_hit {P:Log} {l:Loc} {e f:Entry} (he:e∈P) (hf:f∈P)
    (hp:parse e.1=some l) (hlt:P.idxOf f < P.idxOf e)
    (hb:blocked l f=some (retain l.b e.2)):hit l P:=by
  have h1:=List.idxOf_lt_length_of_mem he
  have h2:=List.idxOf_lt_length_of_mem hf
  have hmem:f∈P.take (P.idxOf e):=by
    have hl:P.idxOf f < (P.take (P.idxOf e)).length:=by rw [List.length_take]; omega
    have hm:=List.getElem_mem hl
    rw [List.getElem_take,List.getElem_idxOf] at hm
    exact hm
  have hx:P=P.take (P.idxOf e) ++ e::P.drop (P.idxOf e+1):=by
    have h:=(List.take_append_drop (P.idxOf e) P).symm
    rw [List.drop_eq_getElem_cons h1,List.getElem_idxOf] at h
    exact h
  exact hx.symm ▸ hit_earlier (P:=P.take (P.idxOf e)) (q:=e.1)
    (P.drop (P.idxOf e+1)) hp hmem hb
theorem width_ok {l:Loc} (hv:l.valid) (hd:0 < l.depth):l.b≤252:=by
  obtain ⟨ht,_⟩:=dimensions hv
  have he (a:Stage) : ∀ d:Fin 23,0 < d.val→d.val≤height a→widthAt a d.val≤252:=by
    cases a <;> decide +kernel
  exact he l.stage ⟨l.depth,ht.trans_lt (by decide)⟩ hd hv.1
theorem at_parent {l:Loc} (hv:l.valid) (hd:0 < l.depth) {e p:Entry}
    (hp:parse p.1=some l.parent) (he:trim l.b e.2=child l.idx p) :
    blocked l p=some (retain l.b e.2):=by
  have hn:parse p.1≠some l:=by
    intro h
    have h':=congrArg Loc.depth (Option.some.inj (hp.symm.trans h))
    simp only [Loc.parent] at h'
    omega
  rw [blocked,ite_eq_right hn,ite_eq_left hp]
  change some (retain l.b (child l.idx p))=_
  rw [← he,trim_retain ((width_ok hv hd).trans (by decide))]
theorem first_of_clean {l:Loc} (hv:l.valid) (hd:0 < l.depth)
    {P:Log} {e p:Entry} (he:e∈P) (hp:p∈P)
    (pe:parse e.1=some l) (pp:parse p.1=some l.parent)
    (ht:trim l.b e.2=child l.idx p) (h : ¬ hit l P) :
    first P l p e:=by
  refine ⟨he,pe,ht,?_,?_⟩
  · rcases lt_trichotomy (P.idxOf e) (P.idxOf p) with hf | hf | hf
    · exact hf
    · have heq:=idx_inj he hp hf
      have hl:=congrArg Loc.depth (Option.some.inj
        (pe.symm.trans ((congrArg (fun x:Entry => parse x.1) heq).trans pp)))
      simp only [Loc.parent] at hl
      omega
    · exact False.elim (h (chronological_hit he hp pe hf (at_parent hv hd pp ht)))
  · intro f hf hq hz
    by_contra! hl
    apply h
    apply chronological_hit he hf pe hl
    rw [blocked,ite_eq_left hq]
    have hb:=(width_ok hv hd).trans (by decide:252≤256)
    have heq:=congrArg (retain l.b) (hz.trans ht.symm)
    rw [trim_retain hb,trim_retain hb] at heq
    exact congrArg some heq
def target (P:Log) (root:Digest) (l:Loc) (y:Fin (2^l.b)):Prop :=
  ∃ p,named P l.stage root (l.depth-1) (l.idx/2) p∧retain l.b (child l.idx p)=y
theorem target_unique {P:Log} (hp : ¬Bad P) {root:Digest} {l:Loc} {u v:Fin (2^l.b)}
    (hu:target P root l u) (hv:target P root l v):u=v:=by
  obtain ⟨p,hp',rfl⟩:=hu
  obtain ⟨q,hq',rfl⟩:=hv
  rw [named_unique hp hp' hq']
def later (P T:Log) (root:Digest) (l:Loc):Prop :=
  ∃ e∈T,parse e.1=some l∧target P root l (retain l.b e.2)
def changed (P T:Log) (a:Stage) (root:Digest) (u:Site a):Prop :=
  u∈prior a P ∨ ∃ l:Loc,l.stage=a∧l.small∧u∈leaves a l∧later P T root l
def BoundRoot (P:Log) (root:Digest) := ∃ z∈P,rootSlot z.1=root
theorem root_before {P T:Log} (h : ¬Bad (P ++ T)) {e:Entry}
    (hs:BoundRoot P e.2) (hr:projRoot e.1) (he:e∈P ++ T):e∈P:=by
  rcases List.mem_append.mp he with hm|hm
  · exact hm
  · obtain ⟨z,hz,hroot⟩:=hs
    obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hz
    obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hm
    have hi':i < (P ++ T).length:=by rw [List.length_append]; omega
    have hj':P.length+j < (P ++ T).length:=by rw [List.length_append]; omega
    have hq:=projected_root_before h hi' hj' (by rw [List.getElem_append_right (by omega)]; simpa using hr)
      (by rw [List.getElem_append_left hi,List.getElem_append_right (by omega)]
          simpa using hroot)
    omega
theorem hit_mono {P:Log} {l:Loc} (h:hit l P) (T:Log):hit l (P ++ T):=by
  induction T using List.reverseRec with
  | nil => simpa using h
  | append_singleton L e ih =>
    obtain ⟨q,d⟩:=e
    rw [← List.append_assoc,hit_append]
    exact .inl ih
theorem branch_step {P T:Log} {a:Stage} {root:Digest}
    (hw : ¬Wide (P ++ T)) {l:Loc} (hv:l.valid)
    (ha:l.stage=a) (hd:0 < l.depth) (u:Site a) (hu:u∈leaves a l)
    {e p:Entry} (he:e∈P ++ T) (hp:named P a root (l.depth-1) (l.idx/2) p)
    (pe:parse e.1=some l) (pp:parse p.1=some l.parent)
    (ht:trim l.b e.2=child l.idx p) :
    first P l p e∨changed P T a root u:=by
  have hep:=named_mem hp
  have hb:=width_ok hv hd
  have small:hit l (P ++ T)→l.small:=by
    intro hh
    exact ⟨hv,hb.lt_of_ne (fun heq => hw ⟨l,hv,heq,hh⟩)⟩
  rcases List.mem_append.mp he with he'|he'
  · by_cases ht':hit l P
    · exact .inr (.inl (mem_biUnion.mpr ⟨l,mem_filter.mpr
        ⟨mem_locations.mpr (small (hit_mono ht' T)),ha,ht'⟩,hu⟩))
    · exact .inl (first_of_clean hv hd he' hep pe pp ht ht')
  · have hh:hit l (P ++ T):=by
      obtain ⟨X,Y,hxy⟩:=List.mem_iff_append.mp he'
      rw [hxy,← List.append_assoc]
      exact hit_earlier Y pe (List.mem_append.mpr (.inl hep)) (at_parent hv hd pp ht)
    refine .inr (.inr ⟨l,ha,small hh,hu,e,he',pe,p,by rw [ha]; exact hp,?_⟩)
    rw [← ht,trim_retain (hb.trans (by decide))]
theorem path_index {a:Stage} {d j:ℕ} (hd:d≤height a) (u:Site a)
    (hj:u.val / 2^(height a-d)=j):j < 2^d:=by
  rw [← hj,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le hd]
  rw [← (tree_spec a).2.1,n_eq]
  exact u.isLt
theorem upward {a:Stage} {d j:ℕ} (hd:d+1≤height a) (u:Site a)
    (hj:u.val / 2^(height a-(d+1))=j) :
    u.val / 2^(height a-d)=j/2:=by
  rw [← hj,Nat.div_div_eq_div_mul,← pow_succ,show height a - (d+1)+1=height a-d by omega]
theorem discrepancy {P T:Log} (h : ¬Bad (P ++ T)) (hw : ¬Wide (P ++ T))
    {a:Stage} {root:Digest} (hr:BoundRoot P root)
    (u:Site a) {d j:ℕ} (hd:d≤height a)
    (hj:u.val / 2^(height a-d)=j) {e:Entry}
    (he:e∈P ++ T) (pe:parse e.1=some ⟨a,d,j⟩)
    (h0:d=0→projRoot e.1)
    (hp:AuthPath (P ++ T) a root d j (trim (widthAt a d) e.2)) :
    named P a root d j e∨changed P T a root u:=by
  induction d generalizing j e with
  | zero =>
    rw [AuthPath,show widthAt a 0=256 by rfl,trim_root] at hp
    refine .inl ⟨hp.1,root_before h ?_ (h0 rfl) he,hp.2⟩
    rwa [hp.2]
  | succ d ih =>
    obtain ⟨v,w,z,hv,hm,hh⟩:=hp
    have hu:=upward hd u hj
    have hlow:d < height a:=hd
    have hi:=path_index hlow.le u hu
    have he':=parse_parent a hlow hi v w
    have h0':d=0→projRoot (parentKey a d (j/2) v w):=by
      intro heq
      subst d
      rw [show j/2=0 by omega]
      exact parent_root ..
    rcases ih hlow.le hu hm he' h0' hh with hn | hc
    · let l:=Loc.mk a (d+1) j
      have hl:l.valid:=⟨hd,path_index hd u hj⟩
      have hle:u∈leaves a l:=mem_filter.mpr ⟨mem_univ _,hj⟩
      have ht:trim l.b e.2=child j (parentKey a d (j/2) v w,z):=by
        rw [child]
        obtain ⟨h8,h40⟩:=children a d (j/2) v w
        change trim (widthAt a (d+1)) e.2=win _ _
        rw [← hv]
        split
        · exact h8.symm
        · exact h40.symm
      rcases branch_step hw hl rfl (by simp [l]) u hle he hn pe he' ht with hf|hc
      · exact .inl ⟨_,hn,hf⟩
      · exact .inr hc
    · exact .inr hc
theorem leaf_discrepancy {P T:Log} (h : ¬Bad (P ++ T)) (hw : ¬Wide (P ++ T))
    {a:Stage} {root:Digest} (hr:BoundRoot P root)
    (u:Site a) {row:OpenRow} (hj:u.val=row.index)
    (hl:LeafLog (P ++ T) a row)
    (hp:AuthPath (P ++ T) a root (height a) row.index row.digest) :
    (∃ d,named P a root (height a) row.index
      (leafKey a row.index row.setup row.body,d))∨changed P T a root u:=by
  obtain ⟨p,hp'⟩:=hl.body
  obtain ⟨z,hz,ht⟩:=hl.hashed
  have hidx:row.index < a.n:=by rw [← hj,n_eq]; exact u.isLt
  have hv:u.val / 2^(height a - height a)=row.index:=by simpa using hj
  rcases discrepancy h hw hr u le_rfl hv hz (parse_leaf hp' hidx _)
    (by cases a <;> simp [height]) (by rw [ht]; exact hp) with he|he
  · exact .inl ⟨_,he⟩
  · exact .inr he
end
end Lvm6.ProjectedShort
end

-- ProjectedQueryLate.lean
section
/- A suffix can be chosen adaptively after seeing the sampled positions.
   At each step, its oracle address determines at most one child target.
   This remains true on branches that contain no successful opening. -/
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def wanted (P:Log) (root:Digest) (l:Loc):Finset (Fin (2^l.b)) :=
  univ.filter (target P root l)
theorem wanted_le {P:Log} (hp : ¬Bad P) (root:Digest) (l:Loc) :
    (wanted P root l).card≤1 :=
  card_le_one.mpr (fun _ hu _ hv =>
    target_unique hp (mem_filter.mp hu).2 (mem_filter.mp hv).2)
def idle (a:Stage):Aim a :=
  ⟨bits a,le_rfl,by cases a <;> decide,∅,by simp⟩
theorem short_spec {l:Loc} (hs:l.small) :
    l.g≤span l.stage∧bits l.stage≤l.b∧l.b≤256:=by
  have he:=of_decide_eq_true (List.all_eq_true.mp (widths_checked l.stage) _
    (profile hs).2)
  exact ⟨he.1,he.2.1,he.2.2.1.le.trans (by decide)⟩
def aim {P:Log} (hp : ¬ Bad P) (a:Stage) (root:Digest) (q:ByteArray):Aim a :=
  match parse q with
  | none => idle a
  | some l =>
    if h:l.stage=a∧l.small then
      ⟨l.b,by rw [← h.1]; exact (short_spec h.2).2.1,
        (short_spec h.2).2.2,wanted P root l,wanted_le hp root l⟩
    else idle a
theorem aim_hit {P:Log} (hp : ¬Bad P) (a:Stage) (root:Digest)
    (q:ByteArray) (d:Digest) {l:Loc} (he:parse q=some l)
    (ha:l.stage=a) (hs:l.small) (ht:target P root l (retain l.b d)) :
    d∈hits (aim hp a root q).b (aim hp a root q).F:=by
  have hh:l.stage=a∧l.small:=⟨ha,hs⟩
  have heq:aim hp a root q=⟨l.b,by rw [←ha]; exact (short_spec hs).2.1,
      (short_spec hs).2.2,wanted P root l,wanted_le hp root l⟩:=by
    unfold aim
    rw [he]
    simp only [dite_eq_left hh]
  rw [heq]
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
inductive Plan:ℕ→Type
  | done:Plan 0
  | ask {n:ℕ} (q:ByteArray) (rest:Digest→Plan n):Plan (n+1)
def answer:{n:ℕ}→Plan n→(Fin n→Digest)→Log
  | _,.done,_ => []
  | _,.ask q rest,v => (q,v 0) :: answer (rest (v 0)) (Fin.tail v)
def liftFuture {P:Log} (hp : ¬Bad P) (a:Stage) (root:Digest) :
    {n:ℕ}→Plan n→Future a n
  | _,.done => .done
  | _,.ask q rest => .next (aim hp a root q) (fun d => liftFuture hp a root (rest d))
def occurred (P T:Log) (a:Stage) (root:Digest) :=
  locations.filter fun l => l.stage=a∧later P T root l
theorem occurred_iff {P T:Log} {a:Stage} {root:Digest} {l:Loc} :
    l∈occurred P T a root↔l.small∧l.stage=a∧later P T root l:=by
  simp only [occurred,mem_filter,mem_locations]
theorem occurred_bound {P:Log} (hp : ¬Bad P) (a:Stage) (root:Digest)
    {n:ℕ} (z:Plan n) (v:Fin n→Digest) :
    (occurred P (answer z v) a root).card≤times (liftFuture hp a root z) v:=by
  induction z with
  | done =>
    have he:occurred P [] a root = ∅ := by
      ext l
      simp [occurred_iff,later]
    rw [answer,he,card_empty]
    exact Nat.zero_le _
  | @ask n q rest ih =>
    let T:=answer (rest (v 0)) (Fin.tail v)
    let F:=occurred P T a root
    let A:=aim hp a root q
    have hu:F.card≤times (liftFuture hp a root (rest (v 0))) (Fin.tail v) :=
      ih (v 0) (Fin.tail v)
    have extra : ∀ l∈occurred P ((q,v 0)::T) a root,l∉F →
        parse q=some l∧v 0∈hits A.b A.F:=by
      intro l hl hn
      obtain ⟨hs,ha,e,he,heq,ht⟩:=occurred_iff.mp hl
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨heq,aim_hit hp a root q (v 0) heq ha hs ht⟩
      · exact False.elim (hn (occurred_iff.mpr ⟨hs,ha,e,he,heq,ht⟩))
    rw [answer,liftFuture,times]
    apply le_trans _ (Nat.add_le_add_left hu _)
    change (occurred P ((q,v 0)::T) a root).card ≤
      (if v 0∈hits A.b A.F then 1 else 0) + F.card
    by_cases h:occurred P ((q,v 0)::T) a root ⊆ F
    · exact (card_le_card h).trans (Nat.le_add_left _ _)
    obtain ⟨l,hl,hn⟩:=not_subset.mp h
    obtain ⟨he,hh⟩:=extra l hl hn
    rw [ite_eq_left hh,add_comm 1 F.card]
    refine (card_le_card ?_).trans (card_insert_le l F)
    intro k hk
    by_cases hm:k∈F
    · exact mem_insert_of_mem hm
    · have he':=(extra k hk hm).1
      exact mem_insert.mpr (.inl (Option.some.inj (he'.symm.trans he)))
def block (a:Stage) (j:Site a):Finset (Site a) :=
  univ.filter fun u => j.val≤u.val∧u.val < j.val + span a
theorem block_bound (a:Stage) (j:Site a):(block a j).card≤span a:=by
  refine le_trans ?_ (card_range (span a)).le
  refine card_le_card_of_injOn (fun u:Site a => u.val-j.val) ?_ ?_
  · intro u hu
    have h:=(mem_filter.mp hu).2
    exact mem_range.mpr (by dsimp only; omega)
  · intro u hu v hv he
    have h:=(mem_filter.mp hu).2
    have h':=(mem_filter.mp hv).2
    dsimp only at he
    exact Fin.ext (by omega)
theorem block_cover (a:Stage) {l:Loc} (hs:l.small) (ha:l.stage=a)
    (u:Site a) (hu:u∈leaves a l) : ∃ j,leaves a l ⊆ block a j:=by
  have hp:0 < l.g:=by unfold Loc.g; positivity
  have hg:=(short_spec hs).1
  rw [ha] at hg
  have hi:l.idx*l.g≤u.val :=
    (Nat.le_div_iff_mul_le hp).mp (mem_filter.mp hu).2.ge
  refine ⟨⟨l.idx*l.g,hi.trans_lt u.isLt⟩,?_⟩
  intro v hv
  have he:v.val/l.g=l.idx:=(mem_filter.mp hv).2
  have ht:=(Nat.div_lt_iff_lt_mul hp).mp (he.trans_lt (Nat.lt_succ_self _))
  rw [Nat.succ_mul] at ht
  exact mem_filter.mpr ⟨mem_univ _,(Nat.le_div_iff_mul_le hp).mp he.ge,
    ht.trans_le (Nat.add_le_add_left hg _)⟩
theorem escape {P:Log} (hp : ¬Bad P) {a:Stage} {root:Digest}
    {n:ℕ} (z:Stream a→Plan n) (S:Finset (Site a))
    (v:Stream a) (t:Fin n→Digest)
    (hm : ∀ i,pos a v i∈S∨changed P (answer (z v) t) a root (pos a v i))
    (hn:v∉confined a (S∪prior a P)) :
    (v,t)∈futureBad (S∪prior a P) (block a) (fun w => liftFuture hp a root (z w)):=by
  let J:=occurred P (answer (z v) t) a root
  let count:=times (liftFuture hp a root (z v)) t
  have hx:J.card≤count:=occurred_bound hp a root _ _
  have h : ∀ i,pos a v i∉S∪prior a P → ∃ l∈J,pos a v i∈leaves a l:=by
    intro i hi
    rcases hm i with hi'|hi'|⟨l,ha,hs,hu,hf⟩
    · exact False.elim (hi (mem_union_left _ hi'))
    · exact False.elim (hi (mem_union_right _ hi'))
    · exact ⟨l,occurred_iff.mpr ⟨hs,ha,hf⟩,hu⟩
  have hm' : ∃ i,pos a v i∉S∪prior a P:=by
    by_contra! he
    exact hn (mem_filter.mpr ⟨mem_univ _,he⟩)
  apply future_mem
  by_cases hc:2≤count
  · exact .inl hc
  obtain ⟨i,hi⟩:=hm'
  obtain ⟨l,hl,hu⟩:=h i hi
  obtain ⟨hs,ha,_⟩:=occurred_iff.mp hl
  obtain ⟨j,hj⟩:=block_cover a hs ha _ hu
  refine .inr ⟨j,(card_pos.mpr ⟨_,hl⟩).trans_le hx,?_⟩
  intro i' hi'
  obtain ⟨l',hl',hu'⟩:=h i' hi'
  have he:=card_le_one.mp (show J.card≤1 by omega) l hl l' hl'
  exact hj (he.symm ▸ hu')
theorem expansion_selected (a:Stage) (v:Stream a) (i:Fin a.draws) :
    (pos a v i).val∈positions a (List.ofFn v):=by
  have hi:=(Nat.div_lt_iff_lt_mul (by decide:0 < 5)).mpr (i.isLt.trans_le (fit a).1.le)
  simp only [positions,List.mem_flatMap,List.mem_ofFn,List.mem_map,List.mem_range]
  refine ⟨_,⟨⟨i.val/5,hi⟩,rfl⟩,i.val%5,Nat.mod_lt _ (by decide),?_⟩
  rw [index_eq]
  rfl
theorem sampled_support {P T:Log} {a:Stage} {root:Digest} {v:Stream a}
    {rs:List OpenRow} (hc : ¬Bad (P ++ T)) (hw : ¬Wide (P ++ T))
    (hr:BoundRoot P root) (h:Authenticated (P ++ T) a root (List.ofFn v) rs)
    (S:Finset (Site a)) (satisfies:OpenRow→Prop) (hm : ∀ row∈rs,satisfies row)
    (hs : ∀ u:Site a,∀ row:OpenRow,u.val=row.index→satisfies row →
      ∀ d,named P a root (height a) row.index
        (leafKey a row.index row.setup row.body,d)→u∈S) :
    ∀ i,pos a v i∈S∨changed P T a root (pos a v i):=by
  intro i
  obtain ⟨row,hrow,hi,hl,hp⟩:=h.cover (expansion_selected a v i)
  rw [← hi] at hp
  rcases leaf_discrepancy hc hw hr _ hi.symm hl hp with ⟨d,hd⟩|he
  · exact .inl (hs _ _ hi.symm (hm _ hrow) d hd)
  · exact .inr he
/-- An adaptive suffix may use the nonce digest as well as the entire
    expansion tuple before choosing the first authentication key. -/
def forged {P:Log} {a:Stage} {n:ℕ} (root:Digest)
    (z:Digest→Stream a→Plan n) (S:Finset (Site a)) :
    Finset ((Digest × Stream a) × (Fin n→Digest)) :=
  univ.filter fun p =>
    p.1.1∈accepted a ∧ ∀ i,pos a p.1.2 i∈S ∨
      changed P (answer (z p.1.1 p.1.2) p.2) a root (pos a p.1.2 i)
set_option linter.constructorNameAsVariable false in
theorem forged_bound {a:Stage} {n:ℕ} {P:Log} {d:Digest} {ctr:ℕ}
    (hp : ¬Bad P) (hq:coinKey d ctr∉P.map Prod.fst) (hl:P.length < logCap)
    (hn:n≤logCap) (root:Digest) (S:Finset (Site a))
    (z:Digest→Stream a→Plan n) (hs:S.card < a.threshold)
    (hc:potential P < 1) :
    mass ((badAnswers P (coinKey d ctr) ×ˢ (univ:Finset (Stream a))) ×ˢ
      (univ:Finset (Fin n→Digest))∪forged (P:=P) root z S) ≤
        nn (charge (.projected (ticket a))) + 1/2^153:=by
  refine le_trans (mass_mono ?_)
    (late_budget hp hq hl hn S (prior a P) (block a)
      (fun r v => liftFuture hp a root (z r v)) (block_bound a) hs _ hc (coverage a P))
  rintro ⟨⟨r,v⟩,t⟩ he
  simp only [lateBad,ticketBad,forged,mem_product,mem_union,mem_filter,mem_univ,
    true_and,and_true] at he ⊢
  rcases he with he|⟨hr,hm⟩
  · exact .inl (.inl he)
  by_cases hv:v∈confined a (S∪prior a P)
  · exact .inl (.inr ⟨hr,hv⟩)
  · exact .inr (escape hp (z r) S v t hm hv)
end
end Lvm6.ProjectedShort
end
