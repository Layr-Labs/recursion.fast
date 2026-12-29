import QuadTaskProjectedFold
import ProjectedSchedule
import QuadClaim
import QuadTaskLocationScalar
section SourceQuadTaskMarkScalar
namespace Quad.Tasks.Mark
open RecursionFast Finset Pending Draw Descent
open scoped NNReal Classical
noncomputable section
abbrev Limb:=Fin (2^64)
abbrev Bits:=Fin (2^128)
variable {F:Type}
def parts (e:Bits ≃ F):Digest ≃ (Limb × F) × Limb :=
  let lower:=Pending.word.trans ((finCongr
    (by decide:2^256=(2^64 * 2^128) * 2^64)).trans finProdFinEquiv.symm)
  let rest:=finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl Limb) e)
  lower.trans (Equiv.prodCongr rest (Equiv.refl Limb))
def scalar (e:Bits ≃ F) (d:Digest):=(parts e d).1.2
theorem low_word (e:Bits ≃ F) (d:Digest) :
    (parts e d).2.val=(word d).val % 2^64:=rfl
theorem scalar_bits (e:Bits ≃ F) (d:Digest) :
    (e.symm (scalar e d)).val=((word d).val / 2^64) % 2^128:=by
  change (e.symm (e _)).val=_
  rw [Equiv.symm_apply_apply]
  rfl
theorem scalar_limbs (e:Bits ≃ F) (d:Digest) :
    (e.symm (scalar e d)).val=((word d).val / 2^64) % 2^64 +
      2^64 * (((word d).val / 2^128) % 2^64):=by
  rw [scalar_bits]
  omega
variable [DecidableEq F] [Fintype F]
def ticket (e:Bits ≃ F) (C:Nat) (S:Finset F) (d:Digest) :=
  decide ((word d).val % 2^64 < C∧scalar e d∈S)
theorem ticket_mass (e:Bits ≃ F) (C:Nat) (hC:C < 2^64) (S:Finset F) :
    (∑ d:Digest,bit (ticket e C S d)) =
      ((2^64 * S.card * C:Nat):ℝ≥0):=by
  let bound:Limb:=⟨C,hC⟩
  let A:=((univ:Finset Limb) ×ˢ S) ×ˢ Iio bound
  have h : ∀ d,bit (ticket e C S d) =
      if parts e d∈A then (1:ℝ≥0) else 0:=by
    intro d
    have ht:(parts e d).2 < bound↔(word d).val % 2^64 < C:=Iff.rfl
    simp only [A,mem_product,mem_univ,true_and,mem_Iio,ht,ticket,scalar,
      bit,decide_eq_true_eq,and_comm]
  simp_rw [h]
  rw [Equiv.sum_comp (parts e) (fun r => if r∈A then (1:ℝ≥0) else 0),
    sum_boole,filter_mem_eq_inter,univ_inter]
  simp only [A,card_product,card_univ,Limb,Fintype.card_fin,Fin.card_Iio]
  rfl
def cutoff (i:Fin 5) :=
  ProjectedRS.simple (ProjectedRS.foldCap (2^21) 133971 2 i.val + 2) * 1840 / 2046
theorem schedule:(fun i:Fin 5 => cutoff i) =
    ![25326020679715,25326020679715,25326059381143,25326098082689,25326098082689]:=by
  funext i
  fin_cases i <;> decide +kernel
theorem budgets (i:Fin 5) :
    cutoff i < 2^64 ∧
    (Stage.first.rows - threshold .first i.val) * cutoff i≤3 * 2^64:=by
  fin_cases i <;> decide +kernel
variable [Field F]
abbrev OuterWord (F:Type) [Field F] (i:Nat) :=
  Gain.Word F (Half F .first i) (Column F .first i) (Fin Stage.first.rows)
variable {i:Fin 5}
def gains (w:OuterWord F i.val) (x y:Half F .first i.val) :=
  univ.filter fun z:F => (Gain.gain w x y z).Nonempty
theorem gain_count (w:OuterWord F i.val) (x y:Half F .first i.val)
    (hp:threshold .first i.val≤(Gain.parent w x y).card) :
    (gains w x y).card≤Stage.first.rows - threshold .first i.val:=by
  have h:=Gain.total w x y (gains w x y) 1
    (fun z hz => one_le_card.mpr (mem_filter.mp hz).2)
  have hc:w.sites.card≤Stage.first.rows:=(card_le_univ _).trans_eq (Fintype.card_fin _)
  omega
theorem gain_mass (e:Bits ≃ F) (w:OuterWord F i.val) (x y:Half F .first i.val)
    (hp:threshold .first i.val≤(Gain.parent w x y).card) :
    (∑ d:Digest,bit (ticket e (cutoff i) (gains w x y) d))≤Marks.rate * Q:=by
  obtain ⟨hC,hb⟩:=budgets i
  rw [ticket_mass e _ hC,mul_assoc]
  have h:=Nat.mul_le_mul_left (2^64) ((Nat.mul_le_mul_right (cutoff i)
    (gain_count w x y hp)).trans hb)
  refine (Nat.cast_le.mpr h).trans ?_
  unfold Marks.rate Q
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  norm_num
end
end Quad.Tasks.Mark
end SourceQuadTaskMarkScalar
section SourceQuadTaskProjectedRoute
namespace Quad.Descent
open Draw Tasks Finset RecursionFast
noncomputable section
set_option maxHeartbeats 500000
variable {j:Stage} {F:Type} [Field F] [DecidableEq F] [Fintype F]
  {c:Tower F j} {n:Nat}
theorem Tower.route (t:Tower F j) (n:Nat) (hn:n≤rounds j)
    (u:(t.frame n).Msg) (hu:(t.frame n).live n u) :
    ∃ p:Route t n,p.msg n le_rfl=u:=by
  induction n with
  | zero =>
    let m : ∀ i,i≤0→(t.frame i).Msg:=by
      intro i hi
      obtain rfl:=Nat.eq_zero_of_le_zero hi
      exact u
    refine ⟨⟨m,?_,?_,?_,?_,?_⟩,rfl⟩
    · intro i hi
      obtain rfl:=Nat.eq_zero_of_le_zero hi
      exact hu
    all_goals intros; omega
  | succ n ih =>
    obtain ⟨v,hv,hp,hf,hk,hs⟩:=(t.step n hn).previous hu
    obtain ⟨p,he⟩:=ih (by omega) v hv
    let m : ∀ i,i≤n+1→(t.frame i).Msg:=fun i hi =>
      if h:i≤n then p.msg i h else by
        obtain rfl:i=n+1:=by omega
        exact u
    have old (i:Nat) (hi:i≤n):m i (by omega)=p.msg i hi :=
      dite_eq_left hi
    have last:m (n+1) le_rfl=u:=by simp [m]
    have prev:m n (by omega)=v:=(old _ le_rfl).trans he
    refine ⟨⟨m,?_,?_,?_,?_,?_⟩,last⟩
    · intro i hi
      by_cases h:i=n+1
      · subst i
        rw [last]
        exact hu
      rw [old i (by omega)]
      exact p.live i _
    · intro i hi hi'
      by_cases h:i=n
      · subst i
        rw [prev]
        exact hp
      rw [old i (by omega)]
      exact p.pin i _ (by omega)
    · intro i hi h
      by_cases heq:i=n
      · subst i
        rw [last,prev]
        exact hf
      erw [old i (by omega),old (i+1) (by omega)]
      exact p.folds i (by omega) h
    · intro i hi
      by_cases h:i=n
      · subst i
        rw [last,prev]
        exact hk
      erw [old i (by omega),old (i+1) (by omega)]
      exact p.keep i (by omega)
    · intro i hi
      by_cases h:i=n
      · subst i
        rw [last,prev]
        exact hs
      erw [old i (by omega),old (i+1) (by omega)]
      exact p.small i (by omega)
abbrev Route.first (p:Route c n):=p.msg 0 (Nat.zero_le _)
abbrev Route.last (p:Route c n):=p.msg n le_rfl
theorem Route.start (p:Route c (rounds j)):c.base.start p.first :=
  ⟨p.live _ _,p.pin _ _ (by cases j <;> decide)⟩
def Route.gains (p:Route c n) (i:Nat):Rows j :=
  if hi:i < n then
    (c.frame (i+1)).hits (p.msg (i+1) hi) \ (c.frame i).hits (p.msg i (Nat.le_of_lt hi))
  else ∅
theorem Route.subset (p:Route c n) :
    c.base.hits p.first ⊆ (c.frame n).hits p.last:=by
  suffices ∀ i (hi:i≤n),c.base.hits p.first ⊆ (c.frame i).hits (p.msg i hi) from
    this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => Subset.rfl
  | succ i ih => exact fun hi => (ih (by omega)).trans (p.keep i hi)
theorem Route.cover (p:Route c n) :
    (c.frame n).hits p.last \ c.base.hits p.first ⊆ (range n).biUnion p.gains:=by
  intro x hx
  obtain ⟨hm,hn⟩:=mem_sdiff.mp hx
  suffices ∀ i (hi:i≤n),x∈(c.frame i).hits (p.msg i hi) →
      x∈(range n).biUnion p.gains from this n le_rfl hm
  intro i
  induction i with
  | zero => exact fun _ h => False.elim (hn h)
  | succ i ih =>
    intro hi h
    by_cases hx:x∈(c.frame i).hits (p.msg i (by omega))
    · exact ih _ hx
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,by
      rw [Route.gains,dite_eq_left (show i < n from hi)]
      exact mem_sdiff.mpr ⟨h,hx⟩⟩
theorem Marking.few {t:Tower F .first} {scan:List ByteArray}
    {P:t.base.Msg→Prop} (m:Marking t scan P) (h:scan.length≤1)
    (p:Route t (rounds .first)) (hp:P p.first) :
    (t.top.hits p.last \ t.base.hits p.first).card≤2:=by
  have hmark (i:Nat) (hi:i < rounds .first) (hu:(p.gains i).Nonempty) :
      m.key i∈scan.toFinset:=by
    rw [Route.gains,dite_eq_left hi] at hu
    exact List.mem_toFinset.mpr (m.marked p hp i hi hu)
  have hscan:=scan.toFinset_card_le.trans h
  apply (card_le_card p.cover).trans
  by_cases he : ∃ i,i < rounds .first∧(p.gains i).Nonempty
  · obtain ⟨i,hi,hu⟩:=he
    have he:(range (rounds .first)).biUnion p.gains ⊆ p.gains i:=by
      intro x hx
      obtain ⟨k,hk,hx⟩:=mem_biUnion.mp hx
      have heq:=card_le_one.mp hscan _ (hmark k (mem_range.mp hk) ⟨x,hx⟩) _ (hmark i hi hu)
      exact (m.different hk (mem_range.mpr hi) heq) ▸ hx
    apply (card_le_card he).trans
    rw [Route.gains,dite_eq_left hi]
    exact p.small i hi
  · have hem:(range (rounds .first)).biUnion p.gains = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨k,hk,hx⟩:=mem_biUnion.mp hx
      exact he ⟨k,mem_range.mp hk,x,hx⟩
    rw [hem,card_empty]
    exact Nat.zero_le _
structure Opening (F:Type) [Field F] [DecidableEq F] [Fintype F]
    (s:Pending.Select) (L:Log) where
  first:Tower F .first
  middle:Tower F .middle
  last:Tower F .last
  carry₀:Switch F s L first.top middle.base
  carry₁:Switch F s L middle.top last.base
  terminal:Terminal F s L last.top
variable {s:Pending.Select} {L:Log}
structure Path (o:Opening F s L) where
  first:Route o.first (rounds .first)
  middle:Route o.middle (rounds .middle)
  last:Route o.last (rounds .last)
  terminal:last.last=o.terminal.message
  switch₁:middle.last=o.carry₁.view last.first
  switch₀:first.last=o.carry₀.view middle.first
theorem Opening.path [CharP F 2] (o:Opening F s L) (hl:Bridge.reads s L) :
    Nonempty (Path o):=by
  obtain ⟨l,hl'⟩:=o.last.route _ le_rfl _ (o.terminal.previous hl)
  obtain ⟨m,hm⟩:=o.middle.route _ le_rfl _ (o.carry₁.previous hl l.start)
  obtain ⟨f,hf⟩:=o.first.route _ le_rfl _ (o.carry₀.previous hl m.start)
  exact ⟨⟨f,m,l,hl',hm,hf⟩⟩
end
end Quad.Descent
end SourceQuadTaskProjectedRoute
section SourceQuadTaskProjectedPacking
namespace Quad.Descent
open Draw Tasks Finset
noncomputable section
set_option maxHeartbeats 500000
variable {F V:Type} [Field F] {b:Nat}
structure Test (F V:Type) (b:Nat) where
  target:F
  targets:Fin b→F
  value:V→F
  values:V→Fin b→F
namespace Test
def holds (t:Test F V b) (m:V) :=
  t.target=t.value m ∧ ∀ i,t.targets i=t.values m i
def combined (t:Test F V b) (z:F) (m:V) :=
  Batch.total t.target t.targets z=Batch.total (t.value m) (t.values m) z
variable [DecidableEq F]
def exceptions (t:Test F V b) (U:Finset V) :=
  U.biUnion fun m => Batch.exceptional (t.target - t.value m) (fun i => t.targets i - t.values m i)
theorem cost (t:Test F V b) (U:Finset V) :
    (t.exceptions U).card≤U.card * b :=
  card_biUnion_le_card_mul U _ b (fun _ _ => Batch.count _ _)
theorem reverse {t:Test F V b} {U:Finset V} {m:V} {z:F}
    (hz:z∉t.exceptions U) (hm:m∈U) (he:t.combined z m):t.holds m:=by
  have hn:z∉Batch.exceptional (t.target - t.value m) (fun i => t.targets i - t.values m i) :=
    fun h => hz (mem_biUnion.mpr ⟨m,hm,h⟩)
  have h:Batch.total (t.target - t.value m) (fun i => t.targets i - t.values m i) z=0:=by
    simp only [Batch.total,sub_mul,sum_sub_distrib,sub_add_sub_comm]
    exact sub_eq_zero.mpr he
  obtain ⟨h₀,h₁⟩:=Batch.sound hn h
  exact ⟨sub_eq_zero.mp h₀,fun i => sub_eq_zero.mp (h₁ i)⟩
end Test
abbrev Coord:=Fin (2^21)
structure Packing (F V:Type) [Field F] where
  tau:F →+* F
  twice:Function.Involutive tau
  alpha:F
  shift:tau alpha=alpha + 1
  a:V→Coord→F
  b:V→Coord→F
  fixedA : ∀ m i,tau (a m i)=a m i
  fixedB : ∀ m i,tau (b m i)=b m i
  left:Coord→F
  right:Coord→F
namespace Packing
def packed (p:Packing F V) (m:V) (i:Coord):=p.a m i + p.alpha * p.b m i
def v (p:Packing F V) (i:Coord):=p.right i + p.alpha * p.left i
def u (p:Packing F V) (i:Coord):=p.left i + p.v i
def plain (p:Packing F V) (m:V) := ∑ i,(p.a m i * p.left i + p.b m i * p.right i)
def first (p:Packing F V) (m:V) := ∑ i,p.packed m i * p.u i
def second (p:Packing F V) (m:V) := ∑ i,p.packed m i * p.tau (p.v i)
def weighted (p:Packing F V) (eta:F) (m:V) :=
  ∑ i,p.packed m i * (p.u i + eta * p.tau (p.v i))
def pair (p:Packing F V) (sigma y:F):Test F V 1 :=
  ⟨y,fun _ => p.tau (sigma + y),p.first,fun m _ => p.second m⟩
theorem combine (p:Packing F V) (sigma y eta:F) (m:V)
    (he:y + eta * p.tau (sigma + y)=p.weighted eta m) :
    (p.pair sigma y).combined eta m:=by
  have hw:p.weighted eta m=p.first m + eta * p.second m:=by
    unfold weighted first second
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hw] at he
  simpa [Test.combined,pair,Batch.total,mul_comm eta] using he
variable [CharP F 2]
theorem unpack (p:Packing F V) (m:V) :
    p.first m + p.tau (p.second m)=p.plain m:=by
  have hz:(2:F)=0:=by simpa using (CharP.cast_eq_zero F 2)
  unfold first second plain
  rw [map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_mul,p.twice]
  simp only [packed,u,v,map_add,map_mul,p.fixedA,p.fixedB,p.shift]
  calc
    _=p.a m i * p.left i + p.b m i * p.right i +
        2 * ((p.a m i + p.alpha * p.b m i) * (p.right i + p.alpha * p.left i)
          + p.alpha * p.b m i * p.left i):=by ring
    _=_:=by rw [hz,zero_mul,add_zero]
theorem reverse (p:Packing F V) {m:V} {sigma y:F}
    (h:(p.pair sigma y).holds m):sigma=p.plain m:=by
  simp only [Test.holds,pair] at h
  have h₀:y=p.first m:=h.1
  have h₁:p.tau (sigma + y)=p.second m:=h.2 0
  have hz:(2:F)=0:=by simpa using (CharP.cast_eq_zero F 2)
  rw [← p.unpack,← h₀,← h₁,p.twice,add_left_comm,← two_mul,hz,zero_mul,add_zero]
end Packing
variable [DecidableEq F] {f:Frame .first}
structure Prefix (F:Type) [Field F] [DecidableEq F] (f:Frame .first) where
  list:Finset f.Msg
  bound:list.card≤limit .first
  contains : ∀ m,agree .first≤(f.hits m).card→m∈list
  front:Test F f.Msg 5
  lambda:F
  batch:lambda∉front.exceptions list
  sigma:F
  target:sigma=Batch.total front.target front.targets lambda
  packing:Packing F f.Msg
  weights : ∀ m∈list,packing.plain m=Batch.total (front.value m) (front.values m) lambda
  y:F
  eta:F
  pack:eta∉(packing.pair sigma y).exceptions list
  checked : ∀ m,f.valid m→y + eta * packing.tau (sigma + y)=packing.weighted eta m
theorem Prefix.cost (p:Prefix F f) :
    (p.front.exceptions p.list).card≤5 * limit .first ∧
    ((p.packing.pair p.sigma p.y).exceptions p.list).card≤limit .first:=by
  constructor
  · rw [mul_comm]
    exact (Test.cost _ _).trans (Nat.mul_le_mul_right _ p.bound)
  · exact (Test.cost _ _).trans (by simpa using p.bound)
theorem Prefix.reverse [CharP F 2] (p:Prefix F f) {m:f.Msg} (h:f.start m) :
    p.front.holds m:=by
  have hm:=p.contains m (by simpa [threshold] using h.1.1)
  have he:=p.packing.reverse (Test.reverse p.pack hm
    (p.packing.combine _ _ _ _ (p.checked _ h.1.2)))
  exact Test.reverse p.batch hm (p.target.symm.trans (he.trans (p.weights m hm)))
theorem Prefix.tickets (p:Prefix F f) :
    (p.front.exceptions p.list).card * 2926067554506253 * 2048≤1856 * 2^64 ∧
    ((p.packing.pair p.sigma p.y).exceptions p.list).card * 6629298651489369 * 2048 ≤
      1856 * 2^64:=by
  obtain ⟨h₀,h₁⟩:=p.cost
  exact ⟨(Nat.mul_le_mul_right 2048 (Nat.mul_le_mul_right _ h₀)).trans (by decide +kernel),
    (Nat.mul_le_mul_right 2048 (Nat.mul_le_mul_right _ h₁)).trans (by decide +kernel)⟩
end
end Quad.Descent
end SourceQuadTaskProjectedPacking
section SourceQuadTaskOuterMix
namespace Quad.Tasks.Mixing
open Finset
noncomputable section
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] {k n M:Nat}
def mix (x:Fin n→Fin k→H):(Fin n→H) →ₗ[H] (Fin k→H) where
  toFun z := ∑ l,z l • x l
  map_add' z z':=by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' z z':=by simp only [Pi.smul_apply,smul_sum,smul_eq_mul,mul_smul,RingHom.id_apply]
def collisions (x y:Fin n→Fin k→H):=univ.filter fun z => mix x z=mix y z
theorem collision_bound (x y:Fin n→Fin k→H) (hxy:x≠y) :
    (collisions x y).card * Fintype.card H≤Fintype.card (Fin n→H):=by
  obtain ⟨l,hl⟩ : ∃ l,x l≠y l:=by
    by_contra! e
    exact hxy (funext e)
  let w:(Fin n→H):=Pi.single l 1
  have single (m:Fin n→Fin k→H):mix m w=m l:=by
    simp [mix,w,Pi.single_apply,ite_smul]
  let D:=mix x - mix y
  have hn:D w≠0:=by
    rw [show D w=x l - y l by simp only [D,LinearMap.sub_apply,single]]
    exact sub_ne_zero.mpr hl
  have he (z:(Fin n→H)) (hz:z∈collisions x y):D z=0 :=
    sub_eq_zero.mpr (mem_filter.mp hz).2
  let f:=fun z:(Fin n→H) × H => z.1 + z.2 • w
  have hi:Set.InjOn f ↑(collisions x y ×ˢ (univ:Finset H)):=by
    rintro ⟨a,s⟩ ha ⟨b,t⟩ hb h
    change a + s • w=b + t • w at h
    have hh:=congrArg D h
    rw [map_add,map_add,map_smul,map_smul,he a (mem_product.mp ha).1,
      he b (mem_product.mp hb).1] at hh
    have st:s=t:=smul_left_injective H hn (add_left_cancel hh)
    subst t
    exact Prod.ext (add_right_cancel h) rfl
  have hc:=card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hi
  simpa only [card_product,card_univ] using hc
theorem preserve (hM:M * M < Fintype.card H) (f:Fin M→Fin n→Fin k→H) (hf:Function.Injective f) :
    ∃ z:Fin n→H,Function.Injective (fun i => mix (f i) z):=by
  let I:=(univ:Finset (Fin M × Fin M)).filter fun p => p.1≠p.2
  let E:=fun p:Fin M × Fin M => collisions (f p.1) (f p.2)
  have hpair : ∀ p∈I,(E p).card * Fintype.card H≤Fintype.card (Fin n→H):=by
    intro p hp
    have hp':p.1≠p.2:=(mem_filter.mp hp).2
    exact collision_bound _ _ (hf.ne hp')
  have hs:=Setup.sum_bound I E _ _ hpair
  have hi:I.card < Fintype.card H:=by
    apply (card_filter_le _ _).trans_lt
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    exact hM
  have h:(I.biUnion E).card < (univ:Finset (Fin n→H)).card:=by
    rw [card_univ]
    apply Nat.lt_of_mul_lt_mul_right
    apply hs.trans_lt
    rw [mul_comm (Fintype.card (Fin n→H))]
    exact Nat.mul_lt_mul_of_pos_right hi Fintype.card_pos
  obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card h
  refine ⟨z,?_⟩
  intro i j e
  by_contra hij
  exact hz (mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,
    mem_filter.mpr ⟨mem_univ _,e⟩⟩)
end
end Quad.Tasks.Mixing
end SourceQuadTaskOuterMix
section SourceQuadTaskOuter
namespace Quad.Tasks.OuterSetup
open RecursionFast Quad.Window Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
abbrev Row:=Fin 2097152
abbrev Key:=Row × Fin 5
abbrev Raw:=Key→Digest
abbrev Taps (H:Type):=Fin 38→H
abbrev Table (H:Type):=Row→Taps H
abbrev Extras (H:Type):=Row→H × H
def request (k:Key):ByteArray :=
  ⟨[k.2.val.toUInt8,0,0,0,81,82,83,49,
    k.1.val.toUInt8,(k.1.val/256).toUInt8,(k.1.val/65536).toUInt8,0,0,0,0,0,67].toArray⟩
theorem request_injective:Function.Injective request:=by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have e:=List.toArray_inj (congrArg ByteArray.data h)
  simp only [List.cons.injEq,true_and,and_true] at e
  obtain ⟨hb,h₀,h₁,h₂⟩:=e
  have b:u.val % 256=v.val % 256:=congrArg UInt8.toNat hb
  have a₀:i.val % 256=j.val % 256:=congrArg UInt8.toNat h₀
  have a₁:i.val / 256 % 256=j.val / 256 % 256:=congrArg UInt8.toNat h₁
  have a₂:i.val / 65536 % 256=j.val / 65536 % 256:=congrArg UInt8.toNat h₂
  have a₂':i.val / 256 / 256 % 256=j.val / 256 / 256 % 256:=by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    exact a₂
  have ij:i.val=j.val:=by omega
  have uv:u.val=v.val:=by omega
  exact Prod.ext (Fin.ext ij) (Fin.ext uv)
variable {H:Type} [Field H]
def collect (w:Block H):Taps H × H × H :=
  (fun t => weight t w,w 2 0,w 3 0)
theorem collect_injective:Function.Injective (collect (H:=H)):=by
  intro x y h
  have ht : ∀ t,weight t x=weight t y:=congrFun (congrArg Prod.fst h)
  have e₀:x 0 0=y 0 0:=ht 36
  have e₁:x 1 0=y 1 0:=ht 37
  have e₂:x 2 0=y 2 0:=congrArg (fun z => z.2.1) h
  have e₃:x 3 0=y 3 0:=congrArg (fun z => z.2.2) h
  have e₄:x 4 0=y 4 0:=by
    have hh:=ht 0
    simp only [weight,Fin.val_zero,ite_true,Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hh
    change x 0 0 + (x 1 0 + (x 2 0 + (x 3 0 + x 4 0))) =
      y 0 0 + (y 1 0 + (y 2 0 + (y 3 0 + y 4 0))) at hh
    simpa only [e₀,e₁,e₂,e₃,add_right_inj] using hh
  funext u v
  by_cases hv:v.val=0
  · have:v=0:=Fin.ext hv
    subst v
    have hu:u=0∨u=1∨u=2∨u=3∨u=4:=by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  · let t:Fin 38:=⟨7*u.val+v.val,by omega⟩
    have ht₀:t.val≠0:=by dsimp [t]; omega
    have ht₁:t.val < 36:=by dsimp [t]; omega
    have hu':(⟨(t.val-1)/7,by omega⟩:Fin 5)=u :=
      Fin.ext (by dsimp [t]; omega)
    have hv':(⟨(t.val-1)%7+1,by omega⟩:Fin 8)=v :=
      Fin.ext (by dsimp [t]; omega)
    simpa only [weight,ite_eq_right ht₀,dite_eq_left ht₁,hu',hv',limb,LinearMap.coe_mk,
      AddHom.coe_mk] using ht t
variable [Fintype H]
def collectEquiv:Block H ≃ Taps H × H × H :=
  Equiv.ofBijective collect ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨collect_injective,by
      simp only [Block,Taps,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
      rw [← pow_mul,← pow_two,← pow_add]⟩)
def unpack (lift:Fin (2^32) ≃ H):Digest ≃ (Fin 8→H) :=
  Pending.word.trans ((finCongr (by decide:2^256=(2^32)^8)).trans
    (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) lift)))
def blocks (lift:Fin (2^32) ≃ H):Raw ≃ (Row→Block H) :=
  (Equiv.curry Row (Fin 5) Digest).trans
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) (unpack lift)))
def normalize (c:Row→Hˣ):(Row→Block H) ≃ Table H × Extras H :=
  (Equiv.piCongrRight fun j:Row =>
    collectEquiv.trans (Equiv.prodCongr
      (Equiv.piCongrRight fun t:Fin 38 => Units.mulLeft ((c j)⁻¹ * c (nextRow j t)))
      (Equiv.refl (H × H)))).trans
    (Equiv.arrowProdEquivProdArrow Row (fun _ => Taps H) (fun _ => H × H))
def sampler (lift:Fin (2^32) ≃ H) (c:Row→Hˣ):Raw ≃ Table H × Extras H :=
  (blocks lift).trans (normalize c)
theorem sampler_apply (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (r:Raw)
    (j:Row) (t:Fin 38) :
    (sampler lift c r).1 j t =
      ↑((c j)⁻¹ * c (nextRow j t)) * weight t (blocks lift r j):=rfl
theorem sampler_count (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (E:Finset (Table H)) :
    (univ.filter fun r:Raw => (sampler lift c r).1∈E).card =
      E.card * Fintype.card (Extras H):=by
  rw [← card_univ,← card_product]
  exact card_equiv (sampler lift c) (by intro r; simp)
theorem sampler_bound (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (E:Finset (Table H))
    {p:Nat} (h:E.card * p≤Fintype.card (Table H)) :
    (univ.filter fun r:Raw => (sampler lift c r).1∈E).card * p≤Fintype.card Raw:=by
  rw [sampler_count,Fintype.card_congr (sampler lift c),Fintype.card_prod,mul_right_comm]
  exact Nat.mul_le_mul_right _ h
theorem sampler_bound_of (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (E:Finset (Table H))
    {p:Nat} (h:E.card * p≤Fintype.card (Table H))
    (test:Raw→Prop) [DecidablePred test] (ok : ∀ r,(sampler lift c r).1∉E → ¬test r) :
    (univ.filter test).card * p≤Fintype.card Raw:=by
  have hs:univ.filter test ⊆ univ.filter fun r:Raw => (sampler lift c r).1∈E :=
    monotone_filter_right _ (fun r _ hr => Classical.byContradiction fun hn => ok r hn hr)
  exact (Nat.mul_le_mul_right p (card_le_card hs)).trans (sampler_bound lift c E h)
abbrev Scalar (H:Type):=Fin 65536→H
abbrev Lane:=Fin 75
abbrev Stack (H:Type):=Lane→Scalar H
abbrev Column (H:Type):=Lane→H
def row (P:OuterEnd.Domain H) (u:Table H) (j:Row):Scalar H →ₗ[H] H :=
  OuterEnd.entry P j + ∑ t,u j t • OuterEnd.entry P (nextRow j t)
omit [Fintype H] in
theorem row_eq (P:OuterEnd.Domain H) (u:Table H) (j:Row) (m:Scalar H) :
    row P u j m =
    value P m j + ∑ t,u j t * value P m (nextRow j t):=by
  simp only [row,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl
def actual (P:OuterEnd.Domain H) (c:Row→Hˣ) (w:Row→Block H)
    (m:Scalar H) (j:Row):H :=
  ↑(c j) * value P m j +
    ∑ t,weight t (w j) * (↑(c (nextRow j t)) * value P m (nextRow j t))
theorem actual_eq (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (r:Raw)
    (m:Scalar H) (j:Row) :
    actual P c (blocks lift r) m j = ↑(c j) * row P (sampler lift c r).1 j m:=by
  rw [actual,row_eq,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  simp only [sampler_apply,Units.val_mul,← mul_assoc,Units.mul_inv,one_mul]
  ring
def layer (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ):Layer .first where
  Key:=Key
  keys:=inferInstance
  address:=⟨request,request_injective⟩
  Message:=Stack H
  Symbol:=Column H
  enc:=fun r m j l => actual P c (blocks lift r) (m l) j
def normalizedCode (P:OuterEnd.Domain H):Distance.Parent H (Taps H) where
  tap:=value P
  zero:=(Window.code P).zero
  unique:=(Window.code P).unique
  tail:=fun m j => ∑ t,value P m (nextRow j t) •
    (LinearMap.proj t:Taps H →ₗ[H] H)
omit [Fintype H] in
theorem projected_eq (P:OuterEnd.Domain H) (u:Table H) (m:Scalar H) (j:Row) :
    Setup.projected (normalizedCode P) u m j=row P u j m:=by
  rw [row_eq]
  simp only [Setup.projected,normalizedCode,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  exact fun _ _ => mul_comm _ _
variable [DecidableEq H]
def failedDistance (P:OuterEnd.Domain H):=Setup.bad (normalizedCode P) 84122
theorem pair (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (r:Raw)
    (hr:(sampler lift c r).1∉failedDistance P)
    (x y:Stack H) (hxy:x≠y) :
    agreements (layer P lift c) r x ((layer P lift c).enc r y)≤zeroCap .first:=by
  obtain ⟨l,hl⟩ : ∃ l,x l≠y l:=by
    by_contra! e
    exact hxy (funext e)
  have hd:=Setup.distance (normalizedCode P) hr (x l - y l) (sub_ne_zero.mpr hl)
  apply Nat.le_trans _ (Nat.le_of_lt_succ hd)
  apply card_le_card (α:=Row)
  intro j hj
  change Row at j
  have h:actual P c (blocks lift r) (x l) j=actual P c (blocks lift r) (y l) j :=
    congrFun (mem_filter.mp hj).2 l
  rw [actual_eq,actual_eq] at h
  rw [mem_filter,projected_eq,map_sub,sub_eq_zero]
  refine ⟨mem_univ _,?_⟩
  exact mul_left_cancel₀ (c j).ne_zero h
omit [Field H] [DecidableEq H] in
theorem card_field (lift:Fin (2^32) ≃ H):Fintype.card H=2^32 :=
  (Fintype.card_congr lift.symm).trans (Fintype.card_fin _)
theorem pair_bound (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) :
    (univ.filter fun r:Raw => ∃ x y:Stack H,x≠y ∧
      zeroCap .first < agreements (layer P lift c) r x ((layer P lift c).enc r y)).card *
        2^988≤Fintype.card Raw:=by
  refine sampler_bound_of lift c (failedDistance P) (Distance.rare _ (card_field lift)) _ ?_
  intro r hm hr
  exact hr.elim fun x hx => hx.elim fun y hy =>
    Nat.not_lt.mpr (pair P lift c r hm x y hy.1) hy.2
open Mixing
abbrev Label:=Fin (limit .first + 1)
def scalarAgreements (P:OuterEnd.Domain H) (u:Table H) (m:Scalar H) (y:Row→H) :=
  (univ.filter fun j => row P u j m=y j).card
def scalarCenter (c:Row→Hˣ) (y:Row→Column H) (z:Column H) (j:Row) :=
  ↑((c j)⁻¹) * ∑ l,z l * y j l
theorem agreement_le (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ)
    (r:Raw) (m:Stack H) (y:Row→Column H) (z:Column H) :
    agreements (layer P lift c) r m y ≤
      scalarAgreements P (sampler lift c r).1 (mix m z) (scalarCenter c y z):=by
  apply card_le_card (α:=Row)
  intro j hj
  have he : ∀ l,actual P c (blocks lift r) (m l) j=y j l :=
    congrFun (mem_filter.mp hj).2
  rw [mem_filter]
  refine ⟨mem_univ _,?_⟩
  change row P (sampler lift c r).1 j (∑ l,z l • m l)=_
  rw [map_sum,scalarCenter,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul,← he,actual_eq,mul_left_comm (z l),← mul_assoc,Units.inv_mul,one_mul]
def failedList (P:OuterEnd.Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ (y:Row→H) (f:Label→Scalar H),
    Function.Injective f ∧ ∀ i,agree .first≤scalarAgreements P u (f i) y
theorem from_scalar (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ) (r:Raw)
    (hl:(sampler lift c r).1∉failedList P)
    (hd:(sampler lift c r).1∉failedDistance P):good (layer P lift c) r:=by
  refine ⟨?_,pair P lift c r hd⟩
  intro y f hf ha
  change Row→Column H at y
  change Label→Stack H at f
  have hsize:(limit .first + 1) * (limit .first + 1) < Fintype.card H:=by
    rw [card_field lift]
    decide
  obtain ⟨z,hz⟩:=preserve hsize f hf
  apply hl
  rw [failedList,mem_filter_univ]
  refine ⟨scalarCenter c y z,fun i => mix (f i) z,hz,?_⟩
  intro i
  exact (ha i).trans (agreement_le P lift c r (f i) y z)
set_option exponentiation.threshold 1000 in
theorem union_bound {A:Type} [DecidableEq A] (S T:Finset A) {q:Nat}
    (hS:S.card * 2^161≤q) (hT:T.card * 2^988≤q):(S∪T).card * 2^160≤q:=by
  apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
  rw [add_mul]
  have ht:=(Nat.mul_le_mul_left T.card (show 2^161≤2^988 by decide)).trans hT
  rw [show (2:Nat)^161=2*2^160 by decide,mul_left_comm] at hS ht
  have add (a b:Nat) (ha:2*a≤q) (hb:2*b≤q):a + b≤q:=by omega
  exact add _ _ hS ht
theorem bound_transfer {A:Type} [Fintype A] (s:Layer .first) (e:Tape s ≃ A)
    (test:A→Prop) [DecidablePred test]
    (h:(univ.filter test).card * 2^160≤Fintype.card A)
    (ok : ∀ r,¬good s r→test (e r)):Bound s:=by
  unfold Bound
  rw [Fintype.card_congr e]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn e ?_ e.injective.injOn)) h
  intro r hr
  rw [Finset.mem_coe,mem_filter_univ] at hr ⊢
  exact ok r hr
theorem bound_of_scalar (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ)
    (hl:(failedList P).card * 2^161≤Fintype.card (Table H)) :
    Bound (layer P lift c):=by
  have hd:(failedDistance P).card * 2^988≤Fintype.card (Table H) :=
    Distance.rare (normalizedCode P) (card_field lift)
  have hs:=union_bound (failedList P) (failedDistance P) hl hd
  have h : ∀ r:Raw,(sampler lift c r).1∉failedList P∪failedDistance P →
      ¬¬good (layer P lift c) r:=by
    intro r hr bad
    rw [mem_union,not_or] at hr
    exact bad (from_scalar P lift c r hr.1 hr.2)
  have hb:=sampler_bound_of lift c (failedList P∪failedDistance P) hs
    (fun r:Raw => ¬good (layer P lift c) r) h
  exact bound_transfer (layer P lift c) (Equiv.refl Raw)
    (fun r:Raw => ¬good (layer P lift c) r) hb (fun _ hbad => hbad)
end
end Quad.Tasks.OuterSetup
end SourceQuadTaskOuter
section SourceQuadTaskOuterTests
namespace Quad.Tasks.OuterSetup
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H]
def flat (f:Fin 53→Scalar H):Prop :=
  ∃ b:Scalar H,∃ v:Fin 38→Scalar H,∀ i,
    ∃ a:Fin 38→H,f i=b + ∑ j,a j • v j
def independent (f:Fin 39→Scalar H):Prop :=
  LinearIndependent H (fun i:Fin 38 => f i.succ - f 0)
def score (h:Nat):=561 * (h - 1) - if 2≤h then 110 else 0
def hits {n:Nat} {J:Type} [DecidableEq J] (R:Fin n→Finset J) (j:J) :=
  (univ.filter fun i => j∈R i).card
def matchSet {n:Nat} (P:OuterEnd.Domain H) (u:Table H) (y:Row→H)
    (f:Fin n→Scalar H) (i:Fin n):=univ.filter fun j => row P u j (f i)=y j
def lowRank (P:OuterEnd.Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ (y:Row→H) (f:Fin 53→Scalar H),
    Function.Injective f∧flat f∧5009883 < ∑ j,(hits (matchSet P u y f) j - 1)
def highScore (P:OuterEnd.Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ (y:Row→H) (f:Fin 39→Scalar H),
    independent f∧1674055518 ≤ ∑ j,score (hits (matchSet P u y f) j)
def sampleClaim (H:Type) [Field H]:Prop :=
  ∀ f:Label→Scalar H,Function.Injective f →
    (∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s)) →
    ∀ R:Label→Finset Row,(∀ i,134350≤(R i).card) →
      ∃ s:Fin 39 ↪ Label,independent (f ∘ s) ∧
        1674055518 ≤ ∑ j,score (hits (R ∘ s) j)
theorem total_hits {J:Type} [Fintype J] [DecidableEq J] {n:Nat}
    (R:Fin n→Finset J) :
    (∑ i,(R i).card) = ∑ j:J,(univ.filter fun i => j∈R i).card:=by
  simp only [card_filter]
  rw [sum_comm (s:=(univ:Finset J))]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1
  ext
  simp
theorem excess {n m:Nat} (R:Fin n→Finset (Fin m)) (A:Nat) (h : ∀ i,A≤(R i).card) :
    n*A≤m + ∑ j,(hits R j - 1):=by
  have h₀:=sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,total_hits] at h₀
  have hh (a:Nat):a≤1 + (a - 1):=by omega
  have h₁:=sum_le_sum (s:=univ) (fun j _ => hh (hits R j))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h₁
  exact h₀.trans h₁
theorem spread (P:OuterEnd.Domain H) (u:Table H) (hu:u∉lowRank P)
    (y:Row→H) (f:Label→Scalar H) (hf:Function.Injective f)
    (ha : ∀ i,agree .first≤scalarAgreements P u (f i) y)
    (s:Fin 53 ↪ Label) : ¬ flat (f ∘ s):=by
  intro h
  apply hu
  rw [lowRank,mem_filter_univ]
  refine ⟨y,f ∘ s,hf.comp s.injective,h,?_⟩
  have hs:=excess (matchSet P u y (f ∘ s)) 134350 (fun i => ha (s i))
  exact (show ∀ b:Nat,53 * 134350≤2097152 + b→5009883 < b by omega) _ hs
theorem subset_split {A:Type} [Fintype A] [DecidableEq A] {p q:A→Prop}
    [DecidablePred p] [DecidablePred q] (S:Finset A)
    (h : ∀ a,a∉S→p a→q a):univ.filter p ⊆ S∪univ.filter q:=by
  intro a ha
  rw [mem_filter_univ] at ha
  rw [mem_union,mem_filter_univ]
  exact or_iff_not_imp_left.mpr fun hn => h a hn ha
theorem split_list (P:OuterEnd.Domain H) (h:sampleClaim H) :
    failedList P ⊆ lowRank P∪highScore P:=by
  unfold failedList highScore
  refine subset_split _ (fun u hl hu => hu.elim fun y hy => hy.elim fun f hf => ?_)
  have he:=h f hf.1 (spread P u hl y f hf.1 hf.2) (matchSet P u y f) hf.2
  exact he.elim fun s hs => ⟨y,f ∘ s,hs⟩
theorem scalar_budget {a b q:Nat} (ha:a * 2^174≤59 * q) (hb:b * 2^197≤q) :
    (a+b) * 2^161≤q:=by
  have h₀:=(Nat.mul_le_mul_left a (show 2^161 * 60≤2^174 by decide)).trans ha
  have h₁:=(Nat.mul_le_mul_left b (show 2^161 * 60≤2^197 by decide)).trans hb
  rw [← mul_assoc] at h₀ h₁
  have hs (x y z:Nat) (hx:x * 60≤59*z) (hy:y * 60≤z):x + y≤z:=by omega
  rw [add_mul]
  exact hs _ _ _ h₀ h₁
theorem bound_of_tests (P:OuterEnd.Domain H) (lift:Fin (2^32) ≃ H) (c:Row→Hˣ)
    (sample:sampleClaim H) (low:(lowRank P).card * 2^174≤59 * Fintype.card (Table H))
    (high:(highScore P).card * 2^197≤Fintype.card (Table H)) :
    Bound (layer P lift c):=by
  apply bound_of_scalar
  have hh:=(card_le_card (split_list P sample)).trans (card_union_le _ _)
  exact (Nat.mul_le_mul_right _ hh).trans (scalar_budget low high)
end
end Quad.Tasks.OuterSetup
end SourceQuadTaskOuterTests
section SourceQuadTaskNumbers
namespace Quad.Tasks.OuterSetup
open ProjectedRS
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
private theorem quotient (n k:Nat) :
    n.choose k=n.descFactorial k / k.factorial:=by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
theorem score_arithmetic :
    1674055518 * Nat.choose 928 39 + 671 * 2097152 * Nat.choose 928 39 ≤
      561 * (39 * 134350) * Nat.choose 928 39 +
      (2097152 - (941 * 134350 - 2097152 * 60)) *
        (671 * Nat.choose 868 39 + 110 * 60 * Nat.choose 868 38) +
      (941 * 134350 - 2097152 * 60) *
        (671 * Nat.choose 867 39 + 110 * 61 * Nat.choose 867 38):=by
  simp only [quotient]
  decide +kernel
theorem flat_margin:53 * agree .first=2097152 + 5009883 + 13515:=by decide
theorem old_front_cost:2^64 < 5 * 2500 * 2926067554506253:=by decide
theorem front_cost :
    2048 * (5 * limit .first) * 2926067554506253≤1856 * 2^64:=by decide
def stageOK:Bool :=
  let h:=foldCap 2097152 (agree .first) 2
  let l:=limit .first
  (late 2097152 (agree .first) 2 5 3953 27≥3701343870624) &&
  (516922051611251≤firstDual 2097152 l (h 0) (h 1) 2) &&
  (25326020679715≤simple (h 0 + 2)) &&
  (25326020679715≤simple (h 1 + 2)) &&
  (893638621912764≤probes 18 l (h 2) (h 3) true) &&
  (25326059381143≤simple (h 2 + 2)) &&
  (25326098082689≤simple (h 3 + 2)) &&
  (20792379364880436≤probes 16 l (h 4) (h 5) false) &&
  (25326098082689≤simple (h 4 + 2)) &&
  (1657324662872341≤simple (4*l)) &&
  (1325859730297873≤simple (5*l)) &&
  (6629298651489369≤simple l) &&
  (182305895221852≤simple (27*limit .middle))
theorem stage_checked:stageOK=true:=by decide +kernel
end Quad.Tasks.OuterSetup
end SourceQuadTaskNumbers
