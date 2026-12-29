import QuadTaskDepth
import QuadTaskLocationScalar
section SourceQuadTaskLocation
namespace Quad.Tasks.Pay.ShortProduct
open RecursionFast Pending Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
def product (p:Profile) (L:Log) := ∏ l∈locations,factor p L l
theorem product_empty {p:Profile} (hp:Valid p):product p []=1:=by
  apply prod_eq_one
  intro l hl
  obtain ⟨hv,hs⟩:=mem_locations.mp hl
  simp [factor,hit_nil,baseline,count,min_eq_right (hp.lower l hv hs)]
theorem product_mono (p:Profile) (L:Log) (q:ByteArray) (d:Digest) :
    product p L≤product p (L ++ [(q,d)]) :=
  prod_le_prod fun _ hl => factor_mono p L q d hl
private theorem ramps (q:ByteArray) :
    (∏ l∈locations,if l∈updates q then ramp else 1)≤ramp^3:=by
  rw [← prod_filter,prod_const]
  apply pow_le_pow_right₀ ramp_one
  exact (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (updates_card q)
theorem product_step {p:Profile} (hp:Valid p) (L:Log) (q:ByteArray) (d:Digest) :
    product p (L ++ [(q,d)])≤ramp^3 *
      (∏ l∈locations,if parse q=some l then multiplier p L l d else 1) * product p L:=by
  apply (prod_le_prod fun _ hl => factor_step hp L q d hl).trans
  rw [prod_mul_distrib,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ramps q) zero_le) zero_le
private theorem parse_valid {q:ByteArray} {l:Location} (h:parse q=some l):l.Valid:=by
  unfold parse at h
  dsimp only at h
  split at h
  · rename_i hv
    exact Option.some.inj h ▸ hv.1
  · contradiction
theorem active {p:Profile} (hp:Valid p) (L:Log) (hL:L.length < logCap)
    {q:ByteArray} (hq:Short q) :
    (∑ d:Digest,product p (L ++ [(q,d)]))≤Tasks.Drift.growth * product p L * Q:=by
  obtain ⟨l,he,hs⟩:=hq
  have hl:=mem_locations.mpr ⟨parse_valid he,hs⟩
  apply (sum_le_sum fun d _ => product_step hp L q d).trans
  simp only [he,Option.some.injEq,prod_ite_eq,ite_eq_left hl]
  rw [← sum_mul,← mul_sum]
  calc
    _≤ramp^3 * ((1+8/2^120) * Q) * product p L:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (multiplier_sum hp L hL hl) zero_le) zero_le
    _=(1+8/2^120) * ramp^3 * product p L * Q:=by rw [← mul_assoc,mul_comm (ramp^3),mul_right_comm _ Q]
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Tasks.Drift.bound_growth zero_le) zero_le
theorem quiet {p:Profile} (hp:Valid p) (L:Log) {q:ByteArray} (hq : ¬ Short q)
    (d:Digest):product p (L ++ [(q,d)])≤Tasks.Drift.growth * product p L:=by
  apply (product_step hp L q d).trans
  have h:(∏ l∈locations,if parse q=some l then multiplier p L l d else 1)=1:=by
    apply prod_eq_one
    intro l hl
    exact ite_eq_right fun he => hq ⟨l,he,(mem_locations.mp hl).2⟩
  rw [h,mul_one]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact (le_mul_of_one_le_left zero_le le_self_add).trans Tasks.Drift.bound_growth
theorem product_bound {p:Profile} (hp:Valid p) (a:Analysis) :
    ProductBound a (fun _ => product p) where
  empty _:=product_empty hp
  active _ L q hL _ _ _ hq:=⟨product_mono p L q,active hp L hL hq⟩
  quiet _ L _ _ _ _ _ hq:=quiet hp L hq
def cost:Cost:=fun _ => product schedule
theorem cost_bound (a:Analysis):ProductBound a cost:=product_bound schedule_valid a
end
end Quad.Tasks.Pay.ShortProduct
end SourceQuadTaskLocation
section SourceQuadTaskProjected
namespace Quad.Descent
open RecursionFast Draw Pending Tasks Finset
noncomputable section
def rounds:Stage→Nat
  | .first => 5
  | .middle | .last => 4
def loss:Stage→Nat
  | .first => 2
  | .middle => 4
  | .last => 5
def drift:Stage→Nat
  | .first => 3953
  | .middle => 1412
  | .last => 106
def threshold (j:Stage) (i:Nat):=agree j + i * loss j
theorem allowance_rows (j:Stage) :
    threshold j (rounds j) + drift j=j.cap + 1:=by
  cases j <;> decide
variable {j:Stage}
abbrev Rows (j:Stage):=Finset (Fin j.rows)
def flags (A:Rows j) (i:Nat):Bool:=decide (i∈A.image Fin.val)
theorem flag_count (A:Rows j):Sampling.count j.rows (flags A)≤A.card:=by
  unfold Sampling.count
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply le_trans _ (card_image_le (f:=Fin.val) (s:=A))
  apply card_le_card
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
def selectRows (A:Rows j):Choice :=
  if h:Sampling.count j.rows (flags A)≤j.cap then j.choice (flags A) h else .skip
structure Read (j:Stage) where
  start:Nonce.Reader
  stop:Nonce.Reader
  seed:Digest
  indices:List Nat
def Read.ran (r:Read j) (L:Log):Prop :=
  (Nonce.read j r.start r.seed).runLog L=some (some (r.indices,r.stop))
private theorem dedup_length (xs acc:List Nat) :
    (List.eraseDupsBy.loop (· == ·) xs acc).length≤xs.length + acc.length:=by
  induction xs generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact (ih acc).trans (by simp)
    · exact (ih (x::acc)).trans (by simp; omega)
theorem Read.size (r:Read j) (L:Log) (hr:r.ran L) :
    r.indices.length≤j.blocks.sum:=by
  unfold Read.ran Nonce.read at hr
  cases hd:Nonce.decode r.start j.cutoff with
  | none => simp [hd,OProg.runLog] at hr
  | some vt =>
    obtain ⟨v,t⟩:=vt
    simp only [hd,run_bind] at hr
    cases hs:(sample j (Nonce.requestKey r.seed v)).runLog L with
    | none => simp [hs] at hr
    | some result =>
      simp only [hs,Option.bind_some,OProg.runLog,Option.some.injEq] at hr
      cases result with
      | none => simp at hr
      | some rows =>
        obtain ⟨he,_⟩:=Prod.mk.inj (Option.some.inj hr)
        rw [sample] at hs
        obtain ⟨a,_,h⟩:=run_query hs
        split at h
        · rw [run_bind] at h
          cases hy:(draws a j.rows 0 j.blocks).runLog L with
          | none => simp [hy] at h
          | some xs =>
            simp only [hy,Option.bind_some,OProg.runLog,Option.some.injEq] at h
            rw [← he,← h,← (read_draws L a j.rows 0 j.blocks xs hy).1]
            simpa [openingRows,List.eraseDups,List.eraseDupsBy] using
              dedup_length (xs.mergeSort fun u v => u≤v) []
        · simp [OProg.runLog] at h
def Read.selected (r:Read j) (s:Select) (L:Log) (A:Rows j):Prop :=
  ∀ v P a,Nonce.decode r.start j.cutoff=some (v,r.stop) →
    firstAt L P (Nonce.requestKey r.seed v) a →
    s P (Nonce.requestKey r.seed v)=selectRows A
theorem Read.enough {r:Read j} {s:Select} {L:Log} {A D:Rows j}
    (hlog:Bridge.reads s L) (hr:r.ran L) (hd:D.card≤drift j)
    (hp:r.selected s L (A∪D))
    (ha : ∀ i:Fin r.indices.length,r.indices.get i∈(A∪D).image Fin.val) :
    threshold j (rounds j)≤A.card:=by
  by_contra! h
  have hsmall:Sampling.count j.rows (flags (A∪D))≤j.cap:=by
    apply (flag_count _).trans
    apply (card_union_le _ _).trans
    have:=allowance_rows j
    omega
  obtain ⟨v,P,a,hv,_,hf,hesc⟩:=hlog j r.start r.stop r.seed r.indices hr
  obtain ⟨x,hx,hbad⟩:=hesc _ hsmall ((hp v P a hv hf).trans (dite_eq_left hsmall))
  obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hx
  exact Bool.false_ne_true (hbad.symm.trans (decide_eq_true (ha i)))
structure Frame (j:Stage) where
  Msg:Type
  hits:Msg→Rows j
  valid:Msg→Prop
  pinned:Msg→Prop
def Frame.live (f:Frame j) (i:Nat) (m:f.Msg):Prop :=
  threshold j i≤(f.hits m).card∧f.valid m
def Frame.start (f:Frame j) (m:f.Msg):Prop :=
  f.live 0 m∧f.pinned m
variable {k:Stage} {r:Read j} {F V:Type} [Field F] [DecidableEq F]
structure Carry (r:Read j) (F V:Type) where
  sigma:F
  linear:V→F
  observed:Fin r.indices.length→F
  expected:V→Fin r.indices.length→F
namespace Carry
def old (c:Carry r F V) (x:V):=c.sigma=c.linear x
def combined (c:Carry r F V) (beta:F) (x:V) :=
  c.sigma + ∑ i,beta^(i.val+1) * c.observed i =
    c.linear x + ∑ i,beta^(i.val+1) * c.expected x i
def exceptions (c:Carry r F V) (U:Finset V) :=
  U.biUnion fun x => Batch.exceptional (c.sigma - c.linear x)
    (fun i => c.observed i - c.expected x i)
theorem cost (c:Carry r F V) (U:Finset V) (L:Log)
    (hr:r.ran L) (hu:U.card≤limit k) :
    (c.exceptions U).card≤limit k * j.blocks.sum:=by
  exact (card_biUnion_le_card_mul U _ r.indices.length
    (fun x _ => Batch.count _ _)).trans (Nat.mul_le_mul hu (r.size L hr))
theorem reverse {c:Carry r F V} {U:Finset V} {beta:F} {x:V}
    (hb:beta∉c.exceptions U) (hx:x∈U) (he:c.combined beta x) :
    c.old x ∧ ∀ i,c.observed i=c.expected x i:=by
  have hn:beta∉Batch.exceptional (c.sigma - c.linear x)
      (fun i => c.observed i - c.expected x i) :=
    fun h => hb (mem_biUnion.mpr ⟨x,hx,h⟩)
  have hh:Batch.total (c.sigma - c.linear x)
      (fun i => c.observed i - c.expected x i) beta=0:=by
    simp only [Batch.total,sub_mul,sum_sub_distrib]
    simp_rw [mul_comm _ (beta ^ _)]
    rw [sub_add_sub_comm]
    exact sub_eq_zero.mpr he
  obtain ⟨h₀,h₁⟩:=Batch.sound hn hh
  exact ⟨sub_eq_zero.mp h₀,fun i => sub_eq_zero.mp (h₁ i)⟩
end Carry
structure Switch (F:Type) [Field F] [DecidableEq F] (s:Select) (L:Log)
    (f:Frame j) (g:Frame k) where
  read:Read j
  ran:read.ran L
  damage:Rows j
  few:damage.card≤drift j
  view:g.Msg→f.Msg
  carry:Carry read F g.Msg
  beta:F
  list:Finset g.Msg
  bound:list.card≤limit k
  contains : ∀ m,agree k≤(g.hits m).card→m∈list
  fresh:beta∉carry.exceptions list
  outgoing : ∀ m,g.valid m→carry.combined beta m
  inherited : ∀ m,carry.old m→f.valid (view m)
  selected : ∀ m∈list,g.pinned m→ read.selected s L (f.hits (view m)∪damage)
  opened : ∀ m i,carry.observed i=carry.expected m i →
    read.indices.get i∈(f.hits (view m)∪damage).image Fin.val
theorem Switch.previous {s:Select} {L:Log} {f:Frame j} {g:Frame k}
    (w:Switch F s L f g) (hl:Bridge.reads s L) {m:g.Msg} (hm:g.start m) :
    f.live (rounds j) (w.view m):=by
  have hu:=w.contains m (by simpa [threshold] using hm.1.1)
  obtain ⟨he,hr⟩:=Carry.reverse w.fresh hu (w.outgoing m hm.1.2)
  exact ⟨Read.enough hl w.ran w.few (w.selected m hu hm.2)
    (fun i => w.opened m i (hr i)),w.inherited m he⟩
structure Terminal (F:Type) [Field F] (s:Select) (L:Log) (f:Frame .last) where
  read:Read .last
  ran:read.ran L
  damage:Rows .last
  few:damage.card≤drift .last
  message:f.Msg
  checked:f.valid message
  selected:read.selected s L (f.hits message∪damage)
  expected:Fin read.indices.length→F
  tail:Fin read.indices.length→F
  missing:Fin read.indices.length→F
  restore : ∀ i,missing i=expected i + tail i
  opened : ∀ i,missing i + tail i=expected i →
    read.indices.get i∈(f.hits message∪damage).image Fin.val
omit [DecidableEq F] in
theorem Terminal.previous [CharP F 2] {s:Select} {L:Log} {f:Frame .last}
    (t:Terminal F s L f) (hl:Bridge.reads s L) :
    f.live (rounds .last) t.message:=by
  refine ⟨Read.enough hl t.ran t.few t.selected ?_,t.checked⟩
  intro i
  apply t.opened
  have hz:(1:F) + 1=0:=by
    simpa [one_add_one_eq_two] using (CharP.cast_eq_zero F 2)
  rw [t.restore,add_assoc,← two_mul,← one_add_one_eq_two,hz,zero_mul,add_zero]
end
end Quad.Descent
end SourceQuadTaskProjected
section SourceQuadTaskLocationRows
namespace Quad.Tasks.Pay.ShortProduct
open RecursionFast Draw Descent Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
def tree:Stage→Nat
  | .first => 0
  | .middle => 1
  | .last => 2
def prior (j:Stage) (L:Log) :=
  locations.filter fun l => l.level=tree j∧hit (schedule.width l) l L
def below (j:Stage) (l:Location):Rows j :=
  univ.filter fun i => i.val / subtree l=l.pos
def affected (j:Stage) (L:Log):Rows j:=(prior j L).biUnion (below j)
theorem affected_mem {j:Stage} {l:Location} {i:Fin j.rows} {L:Log}
    (hv:l.Valid) (hd:l.wideDepth < l.depth) (ht:l.level=tree j)
    (hi:i.val / subtree l=l.pos) (hh:hit (schedule.width l) l L) :
    i∈affected j L :=
  mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_locations.mpr ⟨hv,hd⟩,ht,hh⟩,
    mem_filter.mpr ⟨mem_univ _,hi⟩⟩
theorem below_card (j:Stage) (l:Location):(below j l).card≤subtree l:=by
  rw [← card_range (subtree l)]
  apply card_le_card_of_injOn (fun i => i.val % subtree l)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ (by unfold subtree; positivity))
  · intro i hi k hk he
    have hn:=Nat.mod_add_div i.val (subtree l)
    have hm:=Nat.mod_add_div k.val (subtree l)
    change i.val % subtree l=k.val % subtree l at he
    rw [he,(mem_filter.mp hi).2] at hn
    rw [(mem_filter.mp hk).2] at hm
    exact Fin.ext (hn.symm.trans hm)
theorem prior_power (j:Stage) (L:Log) :
    (2:ℝ≥0)^(59 * ∑ l∈prior j L,subtree l)≤product schedule L ^ drift j:=by
  rw [mul_sum,← prod_pow_eq_pow_sum,product,← prod_pow]
  calc
    _ ≤ ∏ l∈prior j L,(factor schedule L l) ^ drift j:=by
      apply prod_le_prod
      intro l hl
      obtain ⟨h,ht,hh⟩:=mem_filter.mp hl
      obtain ⟨hv,hs⟩:=mem_locations.mp h
      have he:delta l=drift j:=by rw [delta,ht]; cases j <;> rfl
      rw [factor,ite_eq_left hh,← he]
      exact schedule_power _ hv hs
    _≤_:=prod_le_prod_of_subset_of_one_le (filter_subset _ _)
      (fun _ hl _ => one_le_pow₀ (factor_one schedule_valid L hl))
theorem prior_count {L:Log} (h:product schedule L < 2^59) (j:Stage) :
    (∑ l∈prior j L,subtree l) < drift j:=by
  have hn:drift j≠0:=by cases j <;> decide
  have hp:=(prior_power j L).trans_lt (pow_lt_pow_left₀ h zero_le hn)
  rw [← pow_mul] at hp
  by_contra! hc
  exact hp.not_ge (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 59 hc))
theorem affected_bound {L:Log} (h:product schedule L < 2^59) (j:Stage) :
    (affected j L).card≤drift j :=
  card_biUnion_le.trans ((sum_le_sum fun l _ => below_card j l).trans (prior_count h j).le)
theorem product_prefix (p:Profile) (P S:Log):product p P≤product p (P ++ S):=by
  induction S using List.reverseRec with
  | nil => simp
  | append_singleton T e ih =>
    obtain ⟨q,d⟩:=e
    rw [← List.append_assoc]
    exact ih.trans (product_mono p _ q d)
theorem affected_good {a:Analysis} {challenge extra:Cost}
    (total:a.other=(withProduct cost challenge extra).total)
    {vk:Digest} {P S:Log} (h:GoodLog a vk (P ++ S)) (j:Stage) :
    (affected j P).card≤drift j :=
  affected_bound ((product_prefix schedule P S).trans_lt (detects total h).2.1) j
end
end Quad.Tasks.Pay.ShortProduct
end SourceQuadTaskLocationRows
section SourceQuadTaskExtraCredit
namespace Quad.Tasks.Pay.Extra
open RecursionFast Draw Pending Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
structure Trial where
  test:Event
  left:Log→ℝ≥0
  decr : ∀ L q d,left (L ++ [(q,d)])≤left L
  spend : ∀ L q,L.length < logCap →
    (∑ d:Digest,(left (L ++ [(q,d)]) + if d∈test L q then 1 else 0))≤left L * Q
namespace Trial
variable (t:Trial) (start need:Nat)
private def scan:Log→Nat
  | [] => 0
  | (q,d) :: L => scan L + if start≤L.length∧d∈t.test L.reverse q then 1 else 0
def hits (L:Log):=scan t start L.reverse
theorem append (L:Log) (q:ByteArray) (d:Digest) :
    hits t start (L ++ [(q,d)]) =
    hits t start L + if start≤L.length∧d∈t.test L q then 1 else 0:=by
  simp [hits,scan]
theorem initial (L:Log) (h:L.length≤start):hits t start L=0:=by
  induction L using List.reverseRec with
  | nil => rfl
  | append_singleton L e ih =>
    obtain ⟨q,d⟩:=e
    simp only [List.length_append,List.length_singleton] at h
    rw [append,ih (by omega),ite_eq_right (fun hh => (by omega : ¬ start≤L.length) hh.1)]
def credit (L:Log):=t.left L ^ (need - hits t start L)
theorem paid (L:Log) (h:need≤hits t start L):credit t start need L=1:=by
  rw [credit,Nat.sub_eq_zero_of_le h,pow_zero]
theorem step (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    (∑ d:Digest,credit t start need (L ++ [(q,d)]))≤credit t start need L * Q:=by
  by_cases h:need≤hits t start L
  · have done' (d:Digest):need≤hits t start (L ++ [(q,d)]):=by rw [append]; omega
    simp only [paid _ _ _ _ h,fun d => paid _ _ _ _ (done' d),const_sum]
    exact le_rfl
  let n:=need - hits t start L - 1
  have hn:need - hits t start L=n + 1:=by unfold n; omega
  have one (d:Digest):credit t start need (L ++ [(q,d)]) ≤
      (t.left L)^n * (t.left (L ++ [(q,d)]) + if d∈t.test L q then 1 else 0):=by
    have hd:=pow_le_pow_left₀ zero_le (t.decr L q d) n
    rw [credit,append]
    split
    · rename_i ht
      rw [ite_eq_left ht.2,show need - (hits t start L + 1)=n by unfold n; omega]
      exact hd.trans (le_mul_of_one_le_right zero_le le_add_self)
    · rw [Nat.add_zero,hn,pow_succ]
      exact mul_le_mul hd le_self_add zero_le zero_le
  apply (sum_le_sum fun d _ => one d).trans
  rw [← mul_sum,credit,hn,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.spend L q hl) zero_le
end Trial
structure Bet where
  value:Log→ℝ≥0
  step : ∀ L q,L.length < logCap →
    (∑ d:Digest,value (L ++ [(q,d)]))≤value L * Q
def Bet.add (f g:Bet):Bet where
  value L:=f.value L + g.value L
  step L q h:=by
    rw [sum_add_distrib,add_mul]
    exact add_le_add (f.step L q h) (g.step L q h)
def Bet.sum (s:Finset Nat) (f:Nat→Bet):Bet where
  value L := ∑ i∈s,(f i).value L
  step L q h:=by
    rw [sum_comm,sum_mul]
    exact sum_le_sum fun i _ => (f i).step L q h
def Bet.none:Bet where
  value _:=0
  step _ _ _:=by simp
def Trial.bet (t:Trial) (start need:Nat):Bet:=⟨t.credit start need,t.step start need⟩
/-- Expansion keys never carry a short label. The two tests therefore
    share no random answer, even with adaptive interleaving. -/
def Trial.both (t:Trial) (start:Nat) (es:List Test)
    (hd:(es.map Test.key).Nodup)
    (hn : ∀ L q,q∈es.map Test.key→t.test L q = ∅):Bet where
  value L:=t.credit start 1 L * joint L es
  step L q hl:=by
    by_cases hq:q∈es.map Test.key
    · have he (d:Digest):t.credit start 1 (L ++ [(q,d)])≤t.credit start 1 L:=by
        simp only [Trial.credit,Trial.append,hn L q hq,notMem_empty,and_false,
          ite_false,Nat.add_zero]
        exact pow_le_pow_left₀ zero_le (t.decr _ _ _) _
      apply (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (he d) zero_le).trans_eq
      rw [← mul_sum,joint_sum _ _ _ hd,mul_assoc]
    · simp only [fun d => unchanged L q d es hq]
      rw [← sum_mul,mul_right_comm _ (joint L es)]
      exact mul_le_mul_of_nonneg_right (t.step start 1 L q hl) zero_le
abbrev Issue:=Log→ByteArray→Digest→Bet
private def history (f:Issue):Log→List Bet
  | [] => []
  | (q,d) :: L => f L.reverse q d :: history f L
def pool (f:Issue) (L:Log):=history f L.reverse
def total (L:Log) (bs:List Bet):=(bs.map fun b => b.value L).sum
def bank (f:Issue) (L:Log):=total L (pool f L)
theorem pool_append (f:Issue) (L:Log) (q:ByteArray) (d:Digest) :
    pool f (L ++ [(q,d)])=f L q d :: pool f L:=by simp [pool,history]
theorem bank_average (f:Issue) (L:Log) (q:ByteArray) (hl:L.length < logCap)
    {rate:ℝ≥0} (h:(∑ d:Digest,(f L q d).value (L ++ [(q,d)]))≤rate * Q) :
    Drift (bank f) L q rate:=by
  have old (bs:List Bet):(∑ d:Digest,total (L ++ [(q,d)]) bs)≤total L bs * Q:=by
    induction bs with
    | nil => simp [total]
    | cons b bs ih =>
      simp only [total,List.map_cons,List.sum_cons,sum_add_distrib,add_mul]
      exact add_le_add (b.step L q hl) ih
  simp only [Drift,bank,pool_append,total,List.map_cons,List.sum_cons,sum_add_distrib]
  rw [add_comm _ rate,add_mul]
  exact add_le_add h (old _)
theorem bank_step (f:Issue) (L:Log) (q:ByteArray) (hl:L.length < logCap)
    (h : ∀ d,(f L q d).value (L ++ [(q,d)])≤extraRate) :
    Drift (bank f) L q extraRate :=
  bank_average f L q hl ((sum_le_sum fun d _ => h d).trans_eq (const_sum _))
theorem protected_bet {f:Issue} {P S:Log} {q:ByteArray} {d:Digest}
    (h:bank f (P ++ (q,d) :: S) < 1):(f P q d).value (P ++ (q,d) :: S) < 1:=by
  have hm:f P q d∈pool f (P ++ (q,d) :: S):=by
    clear h
    induction S using List.reverseRec with
    | nil => simp [pool_append]
    | append_singleton T e ih =>
      obtain ⟨k,a⟩:=e
      rw [← List.cons_append,← List.append_assoc,pool_append]
      exact List.mem_cons_of_mem _ ih
  apply lt_of_le_of_lt _ h
  unfold bank total
  apply List.le_sum_of_mem
  exact List.mem_map.mpr ⟨_,hm,rfl⟩
end
end Quad.Tasks.Pay.Extra
end SourceQuadTaskExtraCredit
section SourceQuadJoint
namespace Quad.Tasks.Pay.Challenge
open RecursionFast Pending Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
abbrev Answers (n:Nat):=Fin n→Digest
structure Group where
  n:Nat
  keys:Digest→(Fin n ↪ ByteArray)
  seeded : ∀ d i,(keys d i).size≤queryCap ∧
    ∃ p s,(keys d i).data.toList=p ++ d.toList ++ s∧p.length∈digestOffsets
  bad:Digest→Finset (Answers n)
  count:(∑ d,(bad d).card) * (2048 * 2^128)≤1856 * 2^256 * Fintype.card (Answers n)
namespace Group
variable (g:Group) (L:Log) (q:ByteArray) (d:Digest)
def mass (d:Digest) (L:Log):ℝ≥0 :=
  (∑ t:Answers g.n,if Joint.fill (g.keys d) L t∈g.bad d then (1:ℝ≥0) else 0) /
    Fintype.card (Answers g.n)
def test (d:Digest):Extra.Bet where
  value:=g.mass d
  step L q _:=by
    unfold mass
    rw [← sum_div,div_mul_eq_mul_div]
    exact le_of_eq (congrArg (fun x:ℝ≥0 => x / Fintype.card (Answers g.n))
      (Joint.draw_sum (g.keys d) L q (fun t => if t∈g.bad d then 1 else 0)))
def issue (L:Log) (q:ByteArray) (d:Digest) :=
  if d∈full L q then Extra.Bet.none else g.test d
theorem fresh (hd:d∉full L q) (i:Fin g.n) :
    lookup (L ++ [(q,d)]) (g.keys d i)=none:=by
  apply List.find?_eq_none.mpr
  intro z hz he
  obtain ⟨hc,p,s,hs,hoff⟩:=g.seeded d i
  have hk:g.keys d i∈insert q (L.map Prod.fst).toFinset:=by
    rw [← of_decide_eq_true he]
    rcases List.mem_append.mp hz with hz|hz
    · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))
    · obtain rfl:=List.mem_singleton.mp hz
      exact mem_insert_self _ _
  exact hd (mem_union_right _ (mem_biUnion.mpr ⟨_,hk,window_mem _ hc hs hoff⟩))
theorem initial :
    (g.issue L q d).value (L ++ [(q,d)]) ≤
      ((g.bad d).card:ℝ≥0) / Fintype.card (Answers g.n):=by
  by_cases hd:d∈full L q
  · simp only [issue,ite_eq_left hd,Extra.Bet.none]
    exact zero_le
  have h (t:Answers g.n):Joint.fill (g.keys d) (L ++ [(q,d)]) t=t:=by
    funext i
    simp [Joint.fill,g.fresh L q d hd]
  simp [issue,hd,test,mass,h]
theorem charge :
    (∑ a:Digest,(g.issue L q a).value (L ++ [(q,a)]))≤allowance * Q:=by
  apply (sum_le_sum fun a _ => g.initial L q a).trans
  have h:(0:ℝ≥0) < Fintype.card (Answers g.n):=by exact_mod_cast Fintype.card_pos
  rw [← sum_div,div_le_iff₀ h,allowance,Q,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact_mod_cast g.count
theorem detected {P S:Log} {q:ByteArray} {d:Digest} {t:Answers g.n}
    (hfull:tally full (P ++ (q,d) :: S) < 1)
    (ht : ∀ i,lookup (P ++ (q,d) :: S) (g.keys d i)=some (g.keys d i,t i))
    (h:(g.issue P q d).value (P ++ (q,d) :: S) < 1):t∉g.bad d:=by
  intro he
  have ha (u:Answers g.n):Joint.fill (g.keys d) (P ++ (q,d) :: S) u=t:=by
    funext i
    simp [Joint.fill,ht]
  simp [issue,excluded full hfull,test,mass,ha,he] at h
end Group
end
end Quad.Tasks.Pay.Challenge
end SourceQuadJoint
section SourceQuadChained
namespace Quad.Tasks.Pay.Challenge
open RecursionFast Pending Draw Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
namespace Chain
def key (a:Digest):ByteArray:=⟨a.toArray⟩
theorem present (a:Digest):a∈windows (key a) :=
  window_mem _ (by simp [key,ByteArray.size]; decide) (p:=[]) (s:=[]) (by simp [key]; rfl) (by decide)
def waitValue (k:ByteArray) (b:Digest→Extra.Bet):Log→ℝ≥0
  | [] => (∑ a,(b a).value []) / Q
  | (q,a)::L => if q=k then (b a).value L else waitValue k b L
def wait (k:ByteArray) (b:Digest→Extra.Bet):Extra.Bet where
  value:=waitValue k b
  step L q hl:=by
    induction L with
    | nil =>
      by_cases hh:q=k
      · simp only [List.nil_append,waitValue,hh,ite_true,div_mul_cancel₀ _ qpos.ne',le_refl]
      · simp only [List.nil_append,waitValue,hh,ite_false,const_sum,le_refl]
    | cons e L ih =>
      obtain ⟨u,a⟩:=e
      simp only [List.length_cons] at hl
      by_cases hu:u=k
      · simp only [List.cons_append,waitValue,hu,ite_true]
        exact (b a).step _ q (by omega)
      · simp only [List.cons_append,waitValue,hu,ite_false]
        exact ih (by omega)
theorem wait_skip (k:ByteArray) (b:Digest→Extra.Bet) (L S:Log)
    (h:k∉L.map Prod.fst) :
    (wait k b).value (L ++ S)=(wait k b).value S:=by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨u,a⟩:=e
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp only [List.cons_append,wait,waitValue,Ne.symm h.1,ite_false]
    exact ih h.2
def bet:(n:Nat)→Digest→(Answers n→ℝ≥0)→Extra.Bet
  | 0,_,f => ⟨fun _ => f default,fun _ _ _ => le_of_eq (const_sum _)⟩
  | n+1,d,f => wait (key d) fun a => bet n a (fun v => f (Fin.cons a v))
theorem start (n:Nat) (a:Digest) (f:Answers n→ℝ≥0) :
    (bet n a f).value []=(∑ t,f t) / Q^n:=by
  induction n generalizing a with
  | zero =>
    rw [Fintype.sum_unique,pow_zero,div_one]
    rw [bet]; exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [bet]
    change (∑ d:Digest,(bet n d (fun v => f (Fin.cons d v))).value []) / Q=_
    simp_rw [ih]
    rw [← sum_div,div_div,pow_succ,← Equiv.sum_comp (Fin.consEquiv (fun _ => Digest)) f,
      Fintype.sum_prod_type]
    rfl
variable {L P S:Log} {q:ByteArray} {d:Digest}
theorem fresh (hf:tally full (P ++ (q,d)::S) < 1) :
    key d∉(P ++ [(q,d)]).map Prod.fst:=by
  intro h
  apply excluded full hf
  refine mem_union_right _ (mem_biUnion.mpr ⟨key d,?_,present d⟩)
  simpa [or_comm] using h
def follow (L:Log):(n:Nat)→Digest→Answers n→Prop
  | 0,_,_ => True
  | n+1,d,t => lookup L (key d)=some (key d,t 0)∧follow L n (t 0) (Fin.tail t)
theorem run {n:Nat} (hf:tally full (P ++ (q,d)::S) < 1)
    (t:Answers n) (hr:follow (P ++ (q,d)::S) n d t) (f:Answers n→ℝ≥0) :
    (bet n d f).value S=f t:=by
  induction n generalizing P S d q with
  | zero =>
    change f default=f t
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    have h:=fresh hf
    rw [follow] at hr
    obtain ⟨h₀,h₁⟩:=hr
    have hn:lookup (P ++ [(q,d)]) (key d)=none:=by
      apply List.find?_eq_none.mpr
      intro z hz he
      exact h (List.mem_map.mpr ⟨z,hz,of_decide_eq_true he⟩)
    rw [← List.singleton_append,← List.append_assoc,lookup,List.find?_append,
      show (P ++ [(q,d)]).find? _=none from hn] at h₀
    change lookup S (key d)=some (key d,t 0) at h₀
    obtain ⟨_,A,B,rfl,ha⟩:=List.find?_eq_some_iff_append.mp h₀
    have ham:key d∉A.map Prod.fst:=by
      intro hx
      obtain ⟨v,hv,hvk⟩:=List.mem_map.mp hx
      simpa [hvk] using ha v hv
    rw [bet,wait_skip _ _ A _ ham]
    simp only [wait,waitValue,ite_true]
    have he:P ++ (q,d)::(A ++ (key d,t 0)::B) =
        (P ++ (q,d)::A) ++ (key d,t 0)::B:=by simp
    rw [he] at hf h₁
    rw [ih hf _ h₁,Fin.cons_self_tail]
end Chain
structure Chain where
  n:Nat
  bad:Finset (Answers (n+1))
  small:bad.card * (2048 * 2^128)≤1856 * (2^256)^(n+1)
namespace Chain
variable (c:Chain)
def flag (t:Answers (c.n+1)):ℝ≥0:=if t∈c.bad then 1 else 0
def issue (P:Log) (q:ByteArray) (d:Digest):Extra.Bet :=
  if d∈full P q then Extra.Bet.none
  else bet c.n d fun t => c.flag (Fin.cons d t)
theorem init_le (P:Log) (q:ByteArray) (d:Digest) :
    (c.issue P q d).value (P ++ [(q,d)]) ≤
      (∑ v,c.flag (Fin.cons d v)) / Q^c.n:=by
  by_cases hd:d∈full P q
  · simp only [issue,ite_eq_left hd,Extra.Bet.none]
    exact zero_le
  have hu:key d∉(P ++ [(q,d)]).map Prod.fst:=by
    intro h
    apply hd
    refine mem_union_right _ (mem_biUnion.mpr ⟨key d,?_,present d⟩)
    simpa [or_comm] using h
  have he (n:Nat) (f:Answers n→ℝ≥0) :
      (bet n d f).value (P ++ [(q,d)])=(bet n d f).value []:=by
    cases n with
    | zero => rfl
    | succ n =>
      rw [bet]
      simpa only [List.append_nil] using wait_skip (key d)
        (fun a => bet n a (fun v => f (Fin.cons a v))) _ [] hu
  rw [issue,ite_eq_right hd,he,start]
theorem charge (P:Log) (q:ByteArray) :
    (∑ d,(c.issue P q d).value (P ++ [(q,d)]))≤allowance * Q:=by
  apply (sum_le_sum fun d _ => c.init_le P q d).trans
  have hh:(∑ d:Digest,∑ v,c.flag (Fin.cons d v))=(c.bad.card:ℝ≥0):=by
    have he:=Equiv.sum_comp (Fin.consEquiv (fun _ => Digest)) c.flag
    rw [Fintype.sum_prod_type] at he
    exact he.trans (by simp [flag])
  rw [← sum_div,hh,div_le_iff₀ (pow_pos qpos _),allowance,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_succ']
  unfold Q
  exact_mod_cast c.small
theorem detected {P S:Log} {q:ByteArray} {t:Answers (c.n+1)}
    (hf:tally full (P ++ (q,t 0)::S) < 1)
    (hr:follow (P ++ (q,t 0)::S) c.n (t 0) (Fin.tail t))
    (hb:(c.issue P q (t 0)).value (P ++ (q,t 0)::S) < 1):t∉c.bad:=by
  have hu:=fresh hf
  have he (n:Nat) (f:Answers n→ℝ≥0) :
      (bet n (t 0) f).value (P ++ (q,t 0)::S)=(bet n (t 0) f).value S:=by
    cases n with
    | zero => rfl
    | succ n =>
      rw [bet,← List.singleton_append,← List.append_assoc]
      exact wait_skip _ _ _ _ hu
  rw [issue,ite_eq_right (excluded full hf),he,run hf _ hr,Fin.cons_self_tail] at hb
  intro hm
  simp [flag,hm] at hb
end Chain
end
end Quad.Tasks.Pay.Challenge
end SourceQuadChained
section SourceQuadTaskProjectedFold
namespace Quad.Descent
open RecursionFast Draw Tasks Finset Probe Gain Claim Fold
noncomputable section
set_option maxHeartbeats 500000
def dimension:Stage→Nat
  | .first => 20
  | .middle => 15
  | .last => 11
def arity (i:Nat):=4 + i % 2
def cut (j:Stage) (i:Nat):=Gain.limit j.rows (threshold j i) (loss j)
theorem cut_ge {j:Stage} {i:Nat} (hi:i < rounds j):2≤cut j i:=by
  cases j <;> simp only [rounds,cut,Gain.limit,Stage.rows,threshold,agree,loss] at * <;> omega
theorem next_cut (j:Stage) (i:Nat) :
    threshold j (i+1)=threshold j i + loss j:=by
  simp [threshold,add_mul,add_assoc]
abbrev Half (F:Type) (j:Stage) (i:Nat):=Table F (dimension j - i)
abbrev Column (F:Type) (j:Stage) (i:Nat):=Fin (2^(rounds j - (i+1)))→F
abbrev Packet (F:Type) (j:Stage) (i:Nat) :=
  SoundFold.Draws F (dimension j - i) (arity i)
abbrev Form (F:Type) [Field F] (j:Stage) (i:Nat) :=
  Round F (Half F j i) (arity i)
variable {j:Stage} {i:Nat} {F:Type} [Field F] [DecidableEq F] [Fintype F]
structure Geometry (F:Type) [Field F] [DecidableEq F] (j:Stage) (i:Nat) where
  index:i < rounds j
  word:Word F (Half F j i) (Column F j i) (Fin j.rows)
  list:F→Finset (Half F j i)
  bound : ∀ z,(list z).card≤Tasks.limit j
  contains : ∀ z u,threshold j (i+1)≤(child word z u).card→u∈list z
namespace Geometry
def realizes (p:Form F j i) (r:Packet F j i):Prop :=
  ∀ v a,p.probe a v=MvPolynomial.eval (r a) (poly v)
def estimate (j:Stage) (i:Nat) (E:Finset (Packet F j i)) :=
  E.card * (cut j i).choose 2 * Fintype.card F ^ arity i ≤
    (Fintype.card F).choose 3 * (Tasks.limit j ^ 3 *
      ((dimension j - i)^arity i * Fintype.card (Packet F j i)))
theorem draws (g:Geometry F j i) :
    ∃ E:Finset (Packet F j i),estimate j i E ∧
      ∀ r∉E,∀ p:Form F j i,realizes p r →
        ∃ S:Finset F,S.card≤cut j i + 2 ∧ ∀ z∉S,
          ∃ B:Finset F,B.card≤Tasks.limit j * arity i ∧ ∀ beta∉B,
            ∀ u,threshold j (i+1)≤(child g.word z u).card→ outgoing p z beta u →
              predecessor g.word p (threshold j i) (loss j) z u:=by
  rw [next_cut]
  refine SoundFold.recover g.word (threshold j i) (loss j) (cut j i) (Tasks.limit j)
    (arity i) (cut_ge g.index) ?_ g.list g.bound ?_
  · have h:g.word.sites.card≤j.rows:=by
      simpa only [Fintype.card_fin] using card_le_univ g.word.sites
    unfold cut Gain.limit
    exact Nat.div_le_div_right (by omega)
  · rw [← next_cut]
    exact g.contains
def probes (g:Geometry F j i):=(draws g).choose
def scalars (g:Geometry F j i) (r:Packet F j i) (hr:r∉g.probes)
    (p:Form F j i) (hp:realizes p r) :=
  ((draws g).choose_spec.2 r hr p hp).choose
def batches (g:Geometry F j i) (r:Packet F j i) (hr:r∉g.probes)
    (p:Form F j i) (hp:realizes p r)
    (z:F) (hz:z∉g.scalars r hr p hp) :=
  (((draws g).choose_spec.2 r hr p hp).choose_spec.2 z hz).choose
theorem costs (g:Geometry F j i) (r:Packet F j i) (hr:r∉g.probes)
    (p:Form F j i) (hp:realizes p r) (z:F) (hz:z∉g.scalars r hr p hp) :
    estimate j i g.probes ∧
    (g.scalars r hr p hp).card≤cut j i + 2 ∧
    (g.batches r hr p hp z hz).card≤Tasks.limit j * arity i :=
  ⟨(draws g).choose_spec.1,((draws g).choose_spec.2 r hr p hp).choose_spec.1,
    (((draws g).choose_spec.2 r hr p hp).choose_spec.2 z hz).choose_spec.1⟩
end Geometry
structure Wire (F:Type) [Field F] [DecidableEq F] [Fintype F] (i:Nat)
    (f g:Frame j) where
  geometry:Geometry F j i
  points:Packet F j i
  probes:points∉geometry.probes
  form:Form F j i
  evaluations:Geometry.realizes form points
  z:F
  scalar:z∉geometry.scalars points probes form evaluations
  beta:F
  batch:beta∉geometry.batches points probes form evaluations z scalar
  join:Half F j i→Half F j i→f.Msg
  split:g.Msg→Half F j i
  before : ∀ x y,f.hits (join x y)=parent geometry.word x y
  after : ∀ u,g.hits u=child geometry.word z (split u)
  replies : ∀ x y,matchesParent form x y→f.pinned (join x y)
  incoming : ∀ x y,form.L x + form.R y=form.sigma→f.valid (join x y)
  outgoing : ∀ u,g.valid u→Claim.outgoing form z beta (split u)
variable {f g:Frame j}
def Wire.folds (w:Wire F i f g) (v:f.Msg) (u:g.Msg):Prop :=
  ∃ x y,v=w.join x y∧w.split u=x + w.z • y∧matchesParent w.form x y
theorem Wire.previous (w:Wire F i f g) {u:g.Msg} (hu:g.live (i+1) u) :
    ∃ v,f.live i v∧f.pinned v∧w.folds v u∧f.hits v ⊆ g.hits u ∧
      (g.hits u \ f.hits v).card≤loss j:=by
  have ht:=hu.1
  rw [w.after] at ht
  have h:=(((w.geometry.draws.choose_spec.2 w.points w.probes w.form w.evaluations
    ).choose_spec.2 w.z w.scalar).choose_spec.2 w.beta w.batch (w.split u) ht
      (w.outgoing u hu.2))
  obtain ⟨x,y,he,ha,hp,hv,hd⟩:=h
  refine ⟨w.join x y,⟨?_,w.incoming _ _ hv⟩,w.replies _ _ hp,⟨x,y,rfl,he,hp⟩,?_,?_⟩
  · rw [w.before]
    exact ha
  · rw [w.before,w.after,he]
    exact keep w.geometry.word x y w.z
  · rw [w.after,w.before]
    exact hd
structure Tower (F:Type) [Field F] [DecidableEq F] [Fintype F] (j:Stage) where
  frame:Nat→Frame j
  step : ∀ i,i < rounds j→Wire F i (frame i) (frame (i+1))
abbrev Tower.base (c:Tower F j):=c.frame 0
abbrev Tower.top (c:Tower F j):=c.frame (rounds j)
structure Route (c:Tower F j) (n:Nat) where
  msg : ∀ i,i≤n→(c.frame i).Msg
  live : ∀ i hi,(c.frame i).live i (msg i hi)
  pin : ∀ i hi,i < n→(c.frame i).pinned (msg i hi)
  folds : ∀ i (hi:i < n) (h:i < rounds j),
    (c.step i h).folds (msg i (Nat.le_of_lt hi)) (msg (i+1) hi)
  keep : ∀ i (hi:i < n),(c.frame i).hits (msg i (Nat.le_of_lt hi)) ⊆
    (c.frame (i+1)).hits (msg (i+1) hi)
  small : ∀ i (hi:i < n),((c.frame (i+1)).hits (msg (i+1) hi) \
    (c.frame i).hits (msg i (Nat.le_of_lt hi))).card≤loss j
structure Marking (c:Tower F .first) (scan:List ByteArray)
    (P:c.base.Msg→Prop) where
  key:Nat→ByteArray
  different:Set.InjOn key ↑(Finset.range (rounds .first))
  marked : ∀ p:Route c (rounds .first),P (p.msg 0 (by decide)) →
    ∀ i (hi:i < rounds .first),((c.frame (i+1)).hits (p.msg (i+1) hi) \
      (c.frame i).hits (p.msg i (Nat.le_of_lt hi))).Nonempty→key i∈scan
end
end Quad.Descent
end SourceQuadTaskProjectedFold
