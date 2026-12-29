import QuadTaskLocationScalar
section SourceQuadTaskLocationHit
namespace Quad.Tasks.Pay.ShortProduct
open RecursionFast Pending Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
@[irreducible]
def locations:Finset Location :=
  ((range 3 ×ˢ range 22 ×ˢ range (2^21)).image
    (fun t => Location.mk t.1 t.2.1 t.2.2)).filter fun l => l.Valid∧l.wideDepth < l.depth
theorem mem_locations {l:Location} :
    l∈locations↔l.Valid∧l.wideDepth < l.depth:=by
  rw [locations,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  have hd:l.depth≤21:=h.1.2.1.trans (by unfold Location.height; split <;> decide)
  have hp:=h.1.2.2.trans_le (Nat.pow_le_pow_right (by decide:0 < 2) hd)
  refine mem_image.mpr ⟨(l.level,l.depth,l.pos),?_,rfl⟩
  simp only [mem_product,mem_range]
  exact ⟨h.1.1,by omega,hp⟩
def count (l:Location) (L:Log):=(L.filterMap (blocked l)).length
theorem count_le (l:Location) (L:Log):count l L≤L.length :=
  List.length_filterMap_le _ _
def retained (b:Nat) (y:Label):Fin (2^b) :=
  ⟨y.val % 2^b,Nat.mod_lt _ (by positivity)⟩
def candidates (b:Nat) (l:Location) (L:Log):Finset Digest :=
  univ.filter fun d => retained b (label d)∈(forbidden l L).image (retained b)
theorem candidate_of_mem {b:Nat} {l:Location} {L:Log} {d:Digest} {y:Label}
    (hy:y∈forbidden l L) (he:retained b y=retained b (label d)) :
    d∈candidates b l L:=mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,hy,he⟩⟩
private def partsB (b:Nat) (hb:b≤252):Digest ≃ Fin (2^(256-b)) × Fin (2^b) :=
  word.trans ((finCongr (by rw [← pow_add,Nat.sub_add_cancel (by omega:b≤256)])).trans
    finProdFinEquiv.symm)
theorem candidates_card {b:Nat} (hb:b≤252) (l:Location) (L:Log) :
    (candidates b l L).card≤2^(256-b) * count l L:=by
  let S:=(forbidden l L).image (retained b)
  let A:=(univ:Finset (Fin (2^(256-b)))) ×ˢ S
  have ht (d:Digest):retained b (label d)=(partsB b hb d).2:=by
    apply Fin.ext
    change (label d).val % 2^b=(word d).val % 2^b
    rw [low,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb)]
  have h:candidates b l L=A.map (partsB b hb).symm.toEmbedding:=by
    ext d
    rw [candidates,mem_filter,ht]
    simp [A,S]
  rw [h,card_map,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_image_le.trans (List.toFinset_card_le _))
private def scan (b:Nat) (l:Location):Log→Prop
  | [] => False
  | (q,d) :: L => (parse q=some l∧d∈candidates b l L.reverse)∨scan b l L
def hit (b:Nat) (l:Location) (L:Log):=scan b l L.reverse
theorem hit_append (b:Nat) (l:Location) (L:Log) (q:ByteArray) (d:Digest) :
    hit b l (L ++ [(q,d)])↔(parse q=some l∧d∈candidates b l L)∨hit b l L:=by
  simp [hit,scan]
theorem hit_nil (b:Nat) (l:Location) : ¬ hit b l []:=by simp [hit,scan]
theorem hit_of_match {b:Nat} {l:Location} {P:Log} {q:ByteArray} {d:Digest}
    (S:Log) (hp:parse q=some l) (hd:d∈candidates b l P) :
    hit b l (P ++ (q,d) :: S):=by
  induction S using List.reverseRec with
  | nil => exact (hit_append _ _ _ _ _).mpr (.inl ⟨hp,hd⟩)
  | append_singleton T e ih =>
    obtain ⟨k,a⟩:=e
    rw [← List.cons_append,← List.append_assoc,hit_append]
    exact .inr ih
private def next (l:Location) (r:Nat):Location:=⟨l.level,l.depth+1,2*l.pos+r⟩
def updates (q:ByteArray):Finset Location :=
  match parse q with
  | none => ∅
  | some l => {l,next l 0,next l 1}
theorem updates_card (q:ByteArray):(updates q).card≤3:=by
  unfold updates
  split
  · simp
  · apply (card_insert_le _ _).trans
    exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
theorem mem_updates {l:Location} {q:ByteArray} (hd:l.wideDepth < l.depth)
    (h:parse q=some l∨parse q=some l.parent):l∈updates q:=by
  rcases h with he | he
  · simp [updates,he]
  · unfold updates
    rw [he]
    apply mem_insert_of_mem
    cases l
    simp only [mem_insert,mem_singleton,next,Location.parent,Location.mk.injEq,true_and] at *
    omega
theorem count_step (l:Location) (hd:l.wideDepth < l.depth)
    (L:Log) (q:ByteArray) (d:Digest) :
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
end
end Quad.Tasks.Pay.ShortProduct
end SourceQuadTaskLocationHit
section SourceQuadTaskLocationFactor
namespace Quad.Tasks.Pay.ShortProduct
open RecursionFast Pending Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
def baseline (n:Nat):ℝ≥0:=1 + 5/2*((n:ℝ≥0)/2^120)
def factor (p:Profile) (L:Log) (l:Location):ℝ≥0 :=
  if hit (p.width l) l L then p.value l else min (p.value l) (baseline (count l L))
def multiplier (p:Profile) (L:Log) (l:Location) (d:Digest):ℝ≥0 :=
  1 + if d∈candidates (p.width l) l L then p.value l / baseline (count l L) - 1 else 0
def ramp:ℝ≥0:=1 + 5/2/2^120
theorem baseline_mono:Monotone baseline:=by
  intro m n h
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le) zero_le) _
theorem baseline_one (n:Nat):1≤baseline n:=le_self_add
theorem ramp_one:1≤ramp:=le_self_add
theorem multiplier_one (p:Profile) (L:Log) (l:Location) (d:Digest) :
    1≤multiplier p L l d:=le_self_add
theorem factor_one {p:Profile} (hp:Valid p) (L:Log) {l:Location}
    (hl:l∈locations):1≤factor p L l:=by
  obtain ⟨hv,hs⟩:=mem_locations.mp hl
  have h:=hp.lower l hv hs
  unfold factor
  split
  · exact h
  · exact le_min h (baseline_one _)
private theorem budget {a:ℝ≥0} {b n:Nat} (hb:b≤252) (hn:n≤logCap)
    (ha:Admissible b a) :
    2^(256-b) * (n:ℝ≥0) * (a / baseline n - 1)≤8/2^120 * Q:=by
  have hx:(n:ℝ≥0)/2^120≤1:=by
    rw [div_le_iff₀ (by positivity),one_mul]
    unfold logCap at hn
    exact_mod_cast hn
  have hh:(2:ℝ≥0)^(256-b) * 2^b=Q:=by
    rw [← pow_add,Nat.sub_add_cancel (by omega:b≤256)]
  calc
    _=(2^(256-b)*2^120) * ((n:ℝ≥0)/2^120 * (a / baseline n - 1)):=by
      rw [← mul_assoc,mul_assoc (2^(256-b)) (2^120),mul_div_cancel₀ _ (by positivity)]
    _≤(2^(256-b)*2^120) * z b:=mul_le_mul_of_nonneg_left (excess hx ha) zero_le
    _=8/2^120 * (2^(256-b)*2^b):=by
      unfold z
      rw [show (240:Nat)=120+120 by decide,pow_add]
      field_simp
    _=_:=by rw [hh]
theorem multiplier_sum {p:Profile} (hp:Valid p) (L:Log) (hL:L.length < logCap)
    {l:Location} (hl:l∈locations) :
    (∑ d:Digest,multiplier p L l d)≤(1+8/2^120) * Q:=by
  obtain ⟨hv,hs⟩:=mem_locations.mp hl
  have hb:=hp.bits l hv hs
  unfold multiplier
  rw [sum_add_distrib,const_sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,add_mul]
  apply add_le_add_right
  have hc:=Nat.cast_le (α:=ℝ≥0) |>.mpr (candidates_card hb l L)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  exact (mul_le_mul_of_nonneg_right hc zero_le).trans
    (budget hb ((count_le _ _).trans hL.le) (hp.upper l hv hs))
theorem factor_mono (p:Profile) (L:Log) (q:ByteArray) (d:Digest)
    {l:Location} (hl:l∈locations):factor p L l≤factor p (L ++ [(q,d)]) l:=by
  unfold factor
  rw [if_congr (hit_append _ _ _ _ _) rfl rfl]
  by_cases h:hit (p.width l) l L
  · simp [h]
  rw [ite_eq_right h]
  split
  · exact min_le_left _ _
  · exact min_le_min_left _ (baseline_mono (count_step l (mem_locations.mp hl).2 L q d).1)
private theorem baseline_step {a:ℝ≥0} (ha:1≤a) {m n:Nat} (h:m≤n+1) :
    min a (baseline m)≤ramp * min a (baseline n):=by
  have hu:min a (baseline m)≤min a (baseline n) + 5/2/2^120:=by
    rw [min_add]
    apply min_le_min le_self_add
    exact (baseline_mono h).trans_eq (by unfold baseline; push_cast; ring)
  apply hu.trans
  rw [ramp,add_mul,one_mul]
  exact add_le_add_right (le_mul_of_one_le_right zero_le (le_min ha (baseline_one n))) _
theorem factor_step {p:Profile} (hp:Valid p) (L:Log) (q:ByteArray) (d:Digest)
    {l:Location} (hl:l∈locations) :
    factor p (L ++ [(q,d)]) l ≤
      (if l∈updates q then ramp else 1) *
        (if parse q=some l then multiplier p L l d else 1) * factor p L l:=by
  obtain ⟨hv,hs⟩:=mem_locations.mp hl
  have hr:1≤(if l∈updates q then ramp else 1):=by split; exacts [ramp_one,le_rfl]
  have hm:1≤(if parse q=some l then multiplier p L l d else 1):=by
    split; exacts [multiplier_one _ _ _ _,le_rfl]
  by_cases h:hit (p.width l) l L
  · have h':=(hit_append (p.width l) l L q d).mpr (.inr h)
    rw [factor,ite_eq_left h',factor,ite_eq_left h]
    exact le_mul_of_one_le_left zero_le (one_le_mul_of_one_le_of_one_le hr hm)
  rw [factor,factor,ite_eq_right h]
  split
  · rename_i hh
    obtain ⟨he,hd⟩:=((hit_append _ _ _ _ _).mp hh).resolve_right h
    rw [ite_eq_left he,mul_assoc]
    apply le_trans _ (le_mul_of_one_le_left zero_le hr)
    rw [mul_min]
    refine le_min (le_mul_of_one_le_left zero_le (multiplier_one _ _ _ _)) ?_
    have hb:0 < baseline (count l L):=lt_of_lt_of_le zero_lt_one (baseline_one _)
    rw [multiplier,ite_eq_left hd]
    apply le_trans _ (mul_le_mul_of_nonneg_right le_add_tsub zero_le)
    rw [div_mul_cancel₀ _ hb.ne']
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le hm) zero_le)
    have hc:=(count_step l hs L q d).2
    split
    · rename_i hu
      rw [ite_eq_left hu] at hc
      exact baseline_step (hp.lower l hv hs) hc
    · rename_i hu
      rw [ite_eq_right hu,Nat.add_zero] at hc
      rw [one_mul]
      exact min_le_min_left _ (baseline_mono hc)
end
end Quad.Tasks.Pay.ShortProduct
end SourceQuadTaskLocationFactor
section SourceQuadTaskPayBudget
namespace Quad.Tasks.Pay
open RecursionFast Pending
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
def shortRate:ℝ≥0:=(7/8)*errorCap
def extraRate:ℝ≥0:=1 / 2^142
def unit:ℝ≥0:=0
def holding (i:Nat):ℝ≥0:=0
def primary (i:Nat):=max allowance (authRate i)
theorem short_le:shortRate≤allowance:=by
  unfold shortRate allowance errorCap
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num
theorem budget (i:Nat) (hl:i < logCap) :
    primary i + (fullRate + extraRate + Marks.fee + 3*charge) + holding (i+1) ≤
      holding i + errorCap:=by
  have h:authRate i≤allowance:=by
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl.le) zero_le).trans ?_
    unfold logCap allowance
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  rw [primary,max_eq_left h]
  unfold allowance fullRate projectedFullRate ordinaryFullRate Q extraRate Marks.fee
    Marks.rate logCap charge holding errorCap
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num
def AtNonce (s:Select):Prop :=
  ∀ L q,s L q ≠ .skip → ∃ seed v,v < 2^32∧q=Nonce.requestKey seed v
def nonceRows (s:Select):Select:=fun L q =>
  if ∃ seed v,v < 2^32∧q=Nonce.requestKey seed v then s L q else .skip
theorem at_nonce (s:Select):AtNonce (nonceRows s):=by
  intro L q h
  by_contra hn
  exact h (ite_eq_right hn)
theorem nonce_rows (s:Select) (P:Log) (seed:Digest) (v:Nat) (hv:v < 2^32) :
    nonceRows s P (Nonce.requestKey seed v)=s P (Nonce.requestKey seed v) :=
  ite_eq_left ⟨seed,v,hv,rfl⟩
theorem no_overlap {s:Select} (h:AtNonce s) {L:Log} {q:ByteArray}
    (hp : ∃ z,parse q=some z):reserve Query.addresses s L q=0:=by
  have hs:s L q = .skip:=by
    by_contra hn
    obtain ⟨seed,v,_,rfl⟩:=h L q hn
    simp [parse_nonce] at hp
  simp [reserve,hs]
theorem reserve_le (s:Select) (L:Log) (q:ByteArray) :
    reserve Query.addresses s L q≤allowance:=by
  unfold reserve
  split
  · cases s L q <;> simp
  · exact zero_le
def challengeRate (s:Select) (L:Log) (q:ByteArray) :=
  if Wide q∨Short q∨reserve Query.addresses s L q≠0 then 0 else allowance
theorem exclusive {s:Select} (h:AtNonce s) (L:Log) (q:ByteArray) :
    (if Wide q then authRate L.length else 0) + (if Short q then shortRate else 0) +
      challengeRate s L q + reserve Query.addresses s L q≤primary L.length:=by
  by_cases hw:Wide q
  · have ⟨z,hz,_⟩:=hw
    have hr:reserve Query.addresses s L q=0:=no_overlap h ⟨z,hz⟩
    simp [challengeRate,hw,disjoint hw,hr,primary]
  apply le_trans _ (le_max_left allowance (authRate L.length))
  by_cases hs:Short q
  · have ⟨z,hz,_⟩:=hs
    have hr:reserve Query.addresses s L q=0:=no_overlap h ⟨z,hz⟩
    simpa [challengeRate,hw,hs,hr] using short_le
  by_cases hr:reserve Query.addresses s L q=0
  · simp [challengeRate,hw,hs,hr]
  · simpa [challengeRate,hw,hs,hr] using reserve_le s L q
end
end Quad.Tasks.Pay
end SourceQuadTaskPayBudget
section SourceQuadTaskPay
namespace Quad.Tasks.Pay
open RecursionFast Pending
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
abbrev Cost:=Digest→Log→ℝ≥0
structure Book where
  short:Cost
  challenge:Cost
  extra:Cost
def Book.base (b:Book) (vk:Digest) (L:Log):ℝ≥0 :=
  tally auth L + b.short vk L + b.challenge vk L + tally full L + b.extra vk L
def Book.total (b:Book) (vk:Digest) (L:Log):=b.base vk L + holding L.length
theorem Book.split {b:Book} {vk:Digest} {L:Log} (h:b.total vk L < 1) :
    tally auth L < 1∧b.short vk L < 1∧b.challenge vk L < 1 ∧
      tally full L < 1∧b.extra vk L < 1:=by
  unfold Book.total Book.base at h
  have h₁:=lt_of_le_of_lt le_self_add h
  have h₂:=lt_of_le_of_lt le_self_add h₁
  have h₃:=lt_of_le_of_lt le_self_add h₂
  have h₄:=lt_of_le_of_lt le_self_add h₃
  exact ⟨lt_of_le_of_lt le_self_add h₄,lt_of_le_of_lt le_add_self h₄,
    lt_of_le_of_lt le_add_self h₃,lt_of_le_of_lt le_add_self h₂,
    lt_of_le_of_lt le_add_self h₁⟩
def StepBound (a:Analysis) (f:Cost) (rate:Digest→Log→ByteArray→ℝ≥0):Prop :=
  (∀ vk,f vk []=0) ∧
  ∀ vk L q,L.length < logCap→a.other vk L < 1→ValidSetup a L →
    q∉L.map Prod.fst→Drift (f vk) L q (rate vk L q)
def ShortBound (a:Analysis) (f:Cost) :=
  StepBound a f (fun _ _ q => if Short q then shortRate else 0)
def ChallengeBound (a:Analysis) (f:Cost) :=
  StepBound a f (fun vk => challengeRate (a.rows vk))
def ExtraBound (a:Analysis) (f:Cost):=StepBound a f (fun _ _ _ => extraRate)
theorem settle {f:Log→ℝ≥0} {L:Log} {q:ByteArray} {rate R:ℝ≥0}
    (h:Drift f L q (rate + fullRate + extraRate))
    (hR:rate + R≤primary L.length) (hl:L.length < logCap) :
    (∑ d:Digest,(f (L ++ [(q,d)]) + holding (L.length+1))) +
      (R + Marks.fee + 3*charge)*Q ≤
      (f L + holding L.length + errorCap)*Q:=by
  rw [Finset.sum_add_distrib,const_sum]
  apply (add_le_add_left (add_le_add_left h _) _).trans
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  calc
    _=f L + ((rate + R) + (fullRate + extraRate + Marks.fee + 3*charge)
        + holding (L.length+1)):=by ac_rfl
    _≤f L + (holding L.length + errorCap) :=
      add_le_add_right ((add_le_add_left (add_le_add_left hR _) _).trans
        (budget L.length hl)) _
    _=_:=(add_assoc _ _ _).symm
theorem payments {a:Analysis} (b:Book)
    (total:a.other=b.total) (rows : ∀ vk,AtNonce (a.rows vk))
    (short:ShortBound a b.short) (challenge:ChallengeBound a b.challenge)
    (extra:ExtraBound a b.extra):Payments a:=by
  constructor
  · intro vk
    simp [total,Book.total,Book.base,tally_empty,short.1 vk,challenge.1 vk,
      extra.1 vk,holding]
  intro vk L q hl ho hs hq
  have hu:=short.2 vk L q hl ho hs hq
  have hv:=challenge.2 vk L q hl ho hs hq
  have hw:=extra.2 vk L q hl ho hs hq
  have h:=((((auth_step L q).add hu).add hv).add (full_step L q hl)).add hw
  simp only [total,Book.total,List.length_append,List.length_singleton]
  exact settle (f:=b.base vk) h (exclusive (rows vk) L q) hl
end
end Quad.Tasks.Pay
end SourceQuadTaskPay
section SourceQuadTaskDrift
namespace Quad.Tasks.Drift
open RecursionFast Pending
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
def rho:ℝ≥0:=125 / 2^123
def growth:ℝ≥0:=1 + rho
def scale:ℝ≥0:=2^13
def norm (i:Nat):=growth^i
def cost (V:Log→ℝ≥0) (L:Log) :=
  (V L - norm L.length) / (scale * norm L.length)
theorem pos:0 < growth:=by unfold growth; positivity
theorem charge_unit:rho / scale≤7/8 * errorCap:=by
  unfold rho scale errorCap
  rw [inv_pow,← one_div]
  norm_num
  exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by norm_num)
theorem bound_growth :
    (1+8/2^120:ℝ≥0)*(1+(5/2)/2^120)^3≤growth:=by
  unfold growth rho
  norm_num
  exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem geom (x:ℝ≥0) (n:Nat) :
    (1+x)^n≤1 + (n:ℝ≥0)*x*(1+x)^n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm:(1+x)^n≤(1+x)^(n+1):=by
      rw [pow_succ,mul_add,mul_one]
      exact le_self_add
    rw [pow_succ,mul_add,mul_one]
    calc
      _≤(1 + (n:ℝ≥0)*x*(1+x)^n) + (1+x)^n*x:=add_le_add_left ih _
      _=1 + ((n+1:Nat):ℝ≥0)*x*(1+x)^n:=by push_cast; ring
      _≤_:=by exact add_le_add_right (mul_le_mul_of_nonneg_left le_self_add zero_le) _
private theorem chunk:growth^(2^111)≤4096/3971:=by
  have h:=geom rho (2^111)
  change growth^(2^111)≤1 + ((2^111:Nat):ℝ≥0)*rho*growth^(2^111) at h
  have h₁:((2^111:Nat):ℝ≥0)*rho=125/4096:=by
    unfold rho
    push_cast
    norm_num
  rw [h₁] at h
  rw [le_div_iff₀ (by norm_num:(0:ℝ≥0) < 3971)]
  have h':=mul_le_mul_of_nonneg_right h (by norm_num:(0:ℝ≥0)≤4096)
  have hr:(1 + 125/4096*growth^(2^111))*4096=4096 + 125*growth^(2^111):=by
    rw [add_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ (by norm_num)]
  rw [hr] at h'
  have hc : ∀ z:ℝ≥0,z*3971 + 125*z=z*4096:=by intro z; ring
  apply le_of_add_le_add_right (a:=125*growth^(2^111))
  rw [hc]
  exact h'
theorem norm_bound (i:Nat) (hi:i≤logCap):(scale + 1)*norm i≤2^59:=by
  have h:norm i≤(4096/3971)^512:=by
    calc
      _≤growth^logCap:=pow_le_pow_right₀ (le_self_add:(1:ℝ≥0)≤1+rho) hi
      _=(growth^(2^111))^512:=by rw [← pow_mul]; congr 1
      _≤_:=pow_le_pow_left₀ zero_le chunk _
  apply (mul_le_mul_of_nonneg_left h zero_le).trans
  unfold scale
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast (show (2^13+1:Nat)*4096^512≤2^59*3971^512 by decide +kernel)
theorem detects {V:Log→ℝ≥0} {L:Log} (hL:L.length≤logCap)
    (h:cost V L < 1):V L < 2^59:=by
  have hp:0 < scale * norm L.length:=by
    unfold scale norm
    exact mul_pos (by norm_num) (pow_pos pos _)
  rw [cost,div_lt_iff₀ hp,one_mul] at h
  apply lt_of_lt_of_le _ (norm_bound _ hL)
  rw [add_mul,one_mul]
  exact lt_of_le_of_lt le_tsub_add (add_lt_add_left h _)
private theorem clip (x y p:ℝ≥0) (h:x≤y) :
    y - p + x≤y + (x - p):=by
  obtain ⟨d,rfl⟩:=exists_add_of_le h
  have ht:x + d - p≤(x-p) + d:=by
    rw [tsub_le_iff_right,add_right_comm (x-p)]
    exact add_le_add_left le_tsub_add d
  exact (add_le_add_left ht x).trans_eq (by ac_rfl)
theorem short_step (x p:ℝ≥0) (y:Digest→ℝ≥0)
    (hm : ∀ d,x≤y d) (h : ∑ d:Digest,y d≤growth * x * Q) :
    (∑ d:Digest,(y d - growth * p))≤(growth * (x-p) + rho*p)*Q:=by
  have h₀:p≤growth*p:=by
    rw [growth,add_mul,one_mul]
    exact le_self_add
  have hc : ∑ d:Digest,(y d - growth*p + x) ≤ ∑ d:Digest,(y d + (x-p)) :=
    Finset.sum_le_sum fun d _ => (clip _ _ _ (hm d)).trans
      (add_le_add_right (tsub_le_tsub_left h₀ x) _)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,const_sum,const_sum] at hc
  apply le_of_add_le_add_right (a:=x*Q)
  apply hc.trans
  apply (add_le_add_left h _).trans
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  calc
    _=x + rho*x + (x-p):=by rw [growth,add_mul,one_mul]
    _≤x + rho*((x-p)+p) + (x-p) :=
      add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left le_tsub_add zero_le) _) _
    _=_:=by unfold growth; ring
theorem quiet_step (x p:ℝ≥0) (y:Digest→ℝ≥0)
    (h : ∀ d,y d≤growth * x) :
    (∑ d:Digest,(y d - growth * p))≤growth * (x-p) * Q:=by
  rw [← const_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [tsub_le_iff_right,← mul_add]
  exact (h d).trans (mul_le_mul_of_nonneg_left le_tsub_add zero_le)
theorem normalize {x p b:ℝ≥0} (hp:0 < p) (y:Digest→ℝ≥0)
    (h:(∑ d:Digest,(y d - growth*p))≤(growth * (x-p) + b*p)*Q) :
    (∑ d:Digest,(y d - growth*p)/(scale*(growth*p))) ≤
      ((x-p)/(scale*p) + b/scale)*Q:=by
  have ht:0 < scale:=by unfold scale; positivity
  rw [← Finset.sum_div,div_le_iff₀ (mul_pos ht (mul_pos pos hp))]
  apply h.trans
  rw [mul_right_comm _ Q]
  apply mul_le_mul_of_nonneg_right _ zero_le
  rw [add_mul]
  have h₁:(x-p)/(scale*p)*(scale*(growth*p))=growth*(x-p):=by
    rw [mul_left_comm scale,mul_left_comm,div_mul_cancel₀ _ (mul_pos ht hp).ne']
  have h₂:b/scale * (scale*(growth*p))=b*(growth*p):=by
    rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']
  rw [h₁,h₂]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le) _
  rw [growth,add_mul,one_mul]
  exact le_self_add
theorem step (short:ByteArray→Prop) [DecidablePred short]
    (V:Log→ℝ≥0) (L:Log) (q:ByteArray)
    (active:short q→(∀ d,V L≤V (L ++ [(q,d)])) ∧
      (∑ d:Digest,V (L ++ [(q,d)]))≤growth * V L * Q)
    (quiet : ¬ short q → ∀ d,V (L ++ [(q,d)])≤growth * V L) :
    (∑ d:Digest,cost V (L ++ [(q,d)])) ≤
      (cost V L + if short q then 7/8 * errorCap else 0)*Q:=by
  have hp:0 < norm L.length:=pow_pos pos _
  have hn:norm (L.length+1)=growth*norm L.length:=pow_succ' _ _
  simp only [cost,List.length_append,List.length_cons,List.length_nil,zero_add,hn]
  by_cases hs:short q
  · simp only [hs,ite_true]
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_right charge_unit _) zero_le)
    exact normalize hp _ (short_step _ _ _ (active hs).1 (active hs).2)
  · simp only [hs,ite_false]
    rw [← zero_div (a:=scale)]
    apply normalize hp
    rw [zero_mul,add_zero]
    exact quiet_step _ _ _ (quiet hs)
theorem empty (V:Log→ℝ≥0) (h:V []=1):cost V []=0:=by
  simp [cost,norm,h]
end
end Quad.Tasks.Drift
end SourceQuadTaskDrift
section SourceQuadTaskPayDrift
namespace Quad.Tasks.Pay
open RecursionFast Pending
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
def withProduct (V challenge extra:Cost):Book where
  short vk:=Tasks.Drift.cost (V vk)
  challenge:=challenge
  extra:=extra
structure ProductBound (a:Analysis) (V:Cost):Prop where
  empty : ∀ vk,V vk []=1
  active : ∀ vk L q,L.length < logCap→a.other vk L < 1→ValidSetup a L →
    q∉L.map Prod.fst→Short q →
    (∀ d,V vk L≤V vk (L ++ [(q,d)])) ∧
      (∑ d:Digest,V vk (L ++ [(q,d)]))≤Tasks.Drift.growth * V vk L * Q
  quiet : ∀ vk L q,L.length < logCap→a.other vk L < 1→ValidSetup a L →
    q∉L.map Prod.fst → ¬ Short q →
    ∀ d,V vk (L ++ [(q,d)])≤Tasks.Drift.growth * V vk L
theorem short_bound {a:Analysis} {V:Cost} (h:ProductBound a V) :
    ShortBound a (fun vk => Tasks.Drift.cost (V vk)):=by
  refine ⟨fun vk => Tasks.Drift.empty _ (h.empty vk),?_⟩
  intro vk L q hl ho hs hq
  exact Tasks.Drift.step Short (V vk) L q (h.active vk L q hl ho hs hq)
    (h.quiet vk L q hl ho hs hq)
theorem product_payments {a:Analysis} (V challenge extra:Cost)
    (total:a.other=(withProduct V challenge extra).total)
    (rows : ∀ vk,AtNonce (a.rows vk)) (h:ProductBound a V)
    (hc:ChallengeBound a challenge) (he:ExtraBound a extra) :
    Payments a :=
  payments _ total rows (short_bound h) hc he
theorem detects {a:Analysis} {V challenge extra:Cost}
    (total:a.other=(withProduct V challenge extra).total)
    {vk:Digest} {L:Log} (h:GoodLog a vk L) :
    tally auth L < 1∧V vk L < 2^59∧challenge vk L < 1 ∧
      tally full L < 1∧extra vk L < 1:=by
  have ho:=h.2.1
  rw [total] at ho
  obtain ⟨ha,hs,hc,hf,he⟩:=Book.split ho
  exact ⟨ha,Tasks.Drift.detects h.1 hs,hc,hf,he⟩
end
end Quad.Tasks.Pay
end SourceQuadTaskPayDrift
section SourceQuadTaskDepth
namespace Quad.Tasks.Pay.ShortProduct
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
def subtree (l:Location):Nat:=2^(l.height - l.depth)
def delta (l:Location):Nat :=
  if l.level=0 then 3953 else if l.level=1 then 1412 else 106
def labelWidth (l:Location):Nat :=
  let widths :=
    if l.level=0 then [243,239,236,233,231,229,227,225,223,221]
    else if l.level=1 then [241,238,235,233,230,228,226,224]
    else [240,237,234,232]
  if l.depth≤l.wideDepth then 252 else widths.getD (l.depth - l.wideDepth - 1) 252
private def denom (l:Location):Nat :=
  if l.level=0 then 96 else if l.level=1 then 34 else 2
def base (l:Location):ℝ≥0:=((denom l + 1:Nat):ℝ≥0) / denom l
def schedule:Profile where
  width:=labelWidth
  value l:=base l ^ subtree l
private theorem denom_pos (l:Location):0 < (denom l:ℝ≥0):=by
  apply Nat.cast_pos.mpr
  unfold denom
  split_ifs <;> decide
theorem base_one (l:Location):1≤base l:=by
  rw [base,one_le_div (denom_pos l)]
  exact Nat.cast_le.mpr (Nat.le_succ _)
set_option exponentiation.threshold 4000 in
theorem base_power (l:Location):(2:ℝ≥0)^59≤base l ^ delta l:=by
  have h:(2:Nat)^59 * denom l ^ delta l≤(denom l + 1) ^ delta l:=by
    unfold denom delta
    split_ifs <;> decide +kernel
  rw [base,div_pow,le_div_iff₀ (pow_pos (denom_pos l) _)]
  exact_mod_cast h
theorem schedule_power (l:Location) (_h:l.Valid) (_hs:l.wideDepth < l.depth) :
    (2:ℝ≥0)^(59 * subtree l)≤schedule.value l ^ delta l:=by
  simpa only [schedule,← pow_mul,Nat.mul_comm (delta l)] using
    pow_le_pow_left₀ zero_le (base_power l) (subtree l)
def leastWidth (l:Location):Nat :=
  if l.level=0 then 221 else if l.level=1 then 224 else 232
private def root (b:Nat):=Nat.sqrt (20*2^b / 2^222)
private abbrev fits (b n d:Nat):Prop :=
  (5*2^240≤8*2^b*2∧n*(2*2^240)≤(2+5)*(2^240 + 8*2^b)*d) ∨
  (root b ^ 2 * (2*2^240)≤5*(8*2^b)*512^2∧n*512^2≤(512 + root b)^2*d)
private abbrev entry (l:Location):Prop :=
  leastWidth l≤labelWidth l∧labelWidth l < 252 ∧
    fits (labelWidth l) ((denom l + 1)^subtree l) (denom l ^ subtree l)
set_option exponentiation.threshold 2048 in
private theorem checked : ∀ i:Fin 3,∀ j:Fin 22,
    let l:Location:=⟨i,j,0⟩
    l.depth≤l.height→l.wideDepth < l.depth→entry l:=by
  decide +kernel
private theorem row (l:Location) (h:l.Valid) (hs:l.wideDepth < l.depth) :
    entry l:=by
  have hj:l.depth < 22:=h.2.1.trans_lt (by unfold Location.height; split <;> decide)
  exact checked ⟨l.level,h.1⟩ ⟨l.depth,hj⟩ h.2.1 hs
private theorem admits {b n d:Nat} (hd:0 < (d:ℝ≥0)) (h:fits b n d) :
    Admissible b ((n:ℝ≥0) / d):=by
  rcases h with ⟨hz,ha⟩ | ⟨ht,ha⟩
  · left
    constructor
    · rw [z,div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hz
    · rw [z,one_add_div (by norm_num:(2:ℝ≥0)≠0),
        one_add_div (by positivity:(2:ℝ≥0)^240≠0),← mul_div_mul_comm,
        div_le_div_iff₀ hd (by positivity)]
      exact_mod_cast ha
  · right
    refine ⟨root b / 512,?_,?_⟩
    · rw [z,div_pow,← mul_div_mul_comm,div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast ht
    · rw [one_add_div (by norm_num:(512:ℝ≥0)≠0),div_pow,
        div_le_div_iff₀ hd (by positivity)]
      exact_mod_cast ha
theorem schedule_width (l:Location) (h:l.Valid) (hs:l.wideDepth < l.depth) :
    leastWidth l≤schedule.width l∧schedule.width l < 252 :=
  ⟨(row l h hs).1,(row l h hs).2.1⟩
theorem schedule_valid:Valid schedule where
  bits l h hs:=(schedule_width l h hs).2.le
  lower l _ _:=one_le_pow₀ (base_one l)
  upper l h hs:=by
    change Admissible (labelWidth l) (base l ^ subtree l)
    rw [base,div_pow,← Nat.cast_pow,← Nat.cast_pow]
    apply admits _ (row l h hs).2.2
    rw [Nat.cast_pow]
    exact pow_pos (denom_pos l) _
end
end Quad.Tasks.Pay.ShortProduct
end SourceQuadTaskDepth
