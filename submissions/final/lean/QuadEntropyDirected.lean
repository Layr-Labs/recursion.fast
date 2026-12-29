import QuadPairReplayMiddle
import QuadPairReplayBatch
section SourceQuadPairReplayEnd
namespace Quad.Tasks.Inner.Exposure.PairReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
private theorem series_mem (s m x r i:Nat) (hi:i < r) :
    Test.mk s (m+i) (x / stride^i % radix)∈series s m x r:=by
  induction i generalizing m x r with
  | zero =>
    cases r with
    | zero => lia
    | succ r => simp [series]
  | succ i ih =>
    cases r with
    | zero => lia
    | succ r =>
      rw [series]
      apply List.mem_cons_of_mem
      have hh:=ih (m+1) (x/stride) r (by lia)
      rw [Nat.div_div_eq_div_mul,← pow_succ',show m+1+i=m+(i+1) by lia] at hh
      exact hh
variable {h k addr d:Nat} (L:List (Bundle h k addr d))
def lookup (s u:Nat):Nat :=
  match (L.flatMap Bundle.blocks).find? (fun B =>
      decide (B.s=s∧B.first < u∧u≤B.first+B.count)) with
  | none => 2^h
  | some B => B.data / stride^(u-1-B.first) % radix
theorem lookup_spec (s u:Nat) :
    lookup L s u=2^h ∨ ∃ R∈catalogue L,R.s=s∧R.m+1=u∧R.cap=lookup L s u:=by
  unfold lookup
  split
  · exact .inl rfl
  · rename_i B hB
    have htest:=List.find?_some hB
    have hb:=of_decide_eq_true htest
    obtain ⟨hs,hl,hr⟩:=hb
    have hm:=series_mem B.s B.first B.data B.count (u-1-B.first) (by lia)
    exact .inr ⟨_,List.mem_flatMap.mpr ⟨B,List.mem_of_find?_eq_some hB,hm⟩,hs,
      show B.first+(u-1-B.first)+1=u by lia,rfl⟩
def cap (s u:Nat):Nat :=
  min (2^h-s) (min (lookup L s u) (lookup L 0 u-s))
theorem cap_le (s u:Nat):cap L s u≤2^h-s:=min_le_left _ _
theorem cap_covers {s u c:Nat} (hc:cap L s u≤c) :
    2^h-s≤c ∨
    ∃ R∈catalogue L,R.m+1=u∧(R.s=s∨R.s=0)∧R.cap + R.s≤c+s:=by
  unfold cap at hc
  rcases min_le_iff.mp hc with h₀|h₀
  · exact .inl h₀
  rcases min_le_iff.mp h₀ with hs|hf
  · rcases lookup_spec L s u with he|⟨R,hR,hr,hu,he⟩
    · exact .inl (by lia)
    exact .inr ⟨R,hR,hu,.inl hr,by lia⟩
  rcases lookup_spec L 0 u with he|⟨R,hR,hr,hu,he⟩
  · exact .inl (by lia)
  exact .inr ⟨R,hR,hu,.inr hr,by lia⟩
def pairTable {m U units δ len:Nat}
    (T:Table (2^h) k m U units (numerator k addr d) (denominator addr))
    (hlen:(catalogue L).length=len)
    (hbase:k + len≤T.base)
    (hdist : ∃ j,(entry L hlen j).s=0∧(entry L hlen j).m=1 ∧
      (entry L hlen j).cap < k+δ)
    (hc : ∀ i u,2≤u→u≤(T.line i).m+1→cap L (T.line i).s u≤(T.line i).cap u) :
    PairTable T δ where
  len:=len
  test:=entry L hlen
  prices:=entry_price L hlen
  budget:=hbase
  distance:=hdist
  covers:=by
    intro i u hl hu
    rcases cap_covers L (hc i u hl hu) with hh|⟨R,hR,ha,hb,hc⟩
    · exact .inl hh
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hR
    exact .inr ⟨j.cast hlen,ha,hb,hc⟩
def middleCap:=cap middleBundles
theorem middle_replay (T:MiddleTable) (hb:21944≤T.base)
    (hc : ∀ i u,2≤u→u≤(T.line i).m+1→middleCap (T.line i).s u≤(T.line i).cap u)
    (hd : ∀ j < 4096,min 1076 (8+33*j/100)≤T.defect j):MiddleReplay:=by
  refine ⟨T,⟨pairTable middleBundles T middle_length hb ?_ hc⟩,hd⟩
  exact ⟨0,middle_first.1,middle_first.2.1,middle_first.2.2.trans_lt (by decide)⟩
end Quad.Tasks.Inner.Exposure.PairReplay
end SourceQuadPairReplayEnd
section SourceQuadEntropyConvex
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
private theorem bernoulli (a k:Nat) :
    (a+1)^k * (a+1)≤a^k * (a+1) + k * (a+1)^k:=by
  induction k with
  | zero => simp
  | succ k ih =>
    have h:=Nat.pow_le_pow_left (Nat.le_succ a) k
    rw [pow_succ,pow_succ]
    calc
      _≤(a^k * (a+1) + k * (a+1)^k) * (a+1) :=
        Nat.mul_le_mul_right _ ih
      _=a^k * a * (a+1) + k * ((a+1)^k * (a+1)) + a^k * (a+1):=by ring
      _≤_:=by rw [add_mul  k 1,one_mul,← add_assoc]; gcongr
theorem self_convex (k:Nat) :
    ((k+1)^(k+1))^2≤k^k * (k+2)^(k+2):=by
  have h:=bernoulli (k*(k+2)) k
  rw [show k*(k+2)+1=(k+1)^2 by ring] at h
  have hh:((k+1)^2)^k * (k^2+k+1)≤(k*(k+2))^k * (k+1)^2:=by
    apply Nat.le_of_add_le_add_right (b:=k * ((k+1)^2)^k)
    exact (le_of_eq (by ring)).trans h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k+1)^2 by positivity)
  rw [← pow_mul,mul_comm (k+1) 2,pow_mul,pow_succ _ k]
  calc
    _=((k+1)^2)^k * ((k+1)^2 * (k+1)^2):=by ring
    _≤((k+1)^2)^k * ((k^2+k+1)*(k+2)^2):=by
      apply Nat.mul_le_mul_left
      nlinarith
    _=((k+1)^2)^k * (k^2+k+1) * (k+2)^2:=by rw [mul_assoc]
    _≤_:=(Nat.mul_le_mul_right _ hh).trans_eq (by rw [mul_pow,pow_add (k+2) k 2]; ring)
private theorem step {f g:Nat→Nat} {k:Nat}
    (hf:f (k+1)^2≤f k * f (k+2))
    (hg:g k * g (k+2)≤g (k+1)^2)
    (hp:0 < g (k+1))
    (h:f k * g (k+1) < f (k+1) * g k) :
    f (k+1) * g (k+2) < f (k+2) * g (k+1):=by
  have ha:0 < f (k+1):=by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at h
    lia
  have hb:0 < f (k+2):=by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hf
    exact (Nat.not_lt_of_ge hf) (pow_pos ha _)
  apply Nat.lt_of_mul_lt_mul_left (a:=f (k+1) * g k)
  calc
    _=(f (k+1))^2 * (g k * g (k+2)):=by ring
    _≤_:=Nat.mul_le_mul hf hg
    _=f k * g (k+1) * (f (k+2) * g (k+1)):=by ring
    _ < _:=Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hb hp)
theorem interpolate {f g:Nat→Nat} {x y J:Nat} (hx:x≤J) (hy:J≤y)
    (hf : ∀ k,f (k+1)^2≤f k * f (k+2))
    (hg : ∀ k,g k * g (k+2)≤g (k+1)^2)
    (hp : ∀ k,0 < g k)
    (hl:f x≤g x) (hr:f y≤g y):f J≤g J:=by
  induction J,hx using Nat.le_induction with
  | base => exact hl
  | succ j hx ih =>
    have hj:=ih (by lia)
    by_contra! h
    have hbad (z:Nat) (hz:j≤z) :
        g (z+1) < f (z+1)∧f z * g (z+1) < f (z+1) * g z:=by
      induction z,hz using Nat.le_induction with
      | base =>
        refine ⟨h,?_⟩
        exact (Nat.mul_le_mul_right _ hj).trans_lt (by
          rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right h (hp j))
      | succ z _ ih =>
        have hstep:=step (hf z) (hg z) (hp _) ih.2
        have h1:g (z+2)*g (z+1)≤f (z+1)*g (z+2):=by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ ih.1.le
        exact ⟨Nat.lt_of_mul_lt_mul_right (h1.trans_lt hstep),hstep⟩
    have hh:=(hbad (y-1) (by lia)).1
    rw [Nat.sub_add_cancel (by lia)] at hh
    lia
private theorem affine (a b k:Nat) :
    (2^(a+b*(k+1)))^2=2^(a+b*k) * 2^(a+b*(k+2)):=by
  rw [← pow_mul,← pow_add]
  congr 1
  ring
private theorem even_convex (k:Nat) :
    ((2*(k+1))^(2*(k+1)))^2≤(2*k)^(2*k) * (2*(k+2))^(2*(k+2)):=by
  have e (j:Nat):(2*j)^(2*j)=2^(0+2*j)*(j^j)^2:=by
    rw [mul_pow,zero_add,pow_right_comm j]
    congr 1
    rw [← pow_mul]
  rw [e,e,e,mul_pow,affine]
  have h:=Nat.pow_le_pow_left (self_convex k) 2
  rw [mul_pow] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)
def check (F A B C D j:Nat) :=
  ((2*j)^(2*j))^F * 2^(A+B*j)≤2^(C+D*j)
theorem check_between {F A B C D x y J:Nat} (hx:x≤J) (hy:J≤y)
    (hl:check F A B C D x) (hr:check F A B C D y):check F A B C D J:=by
  apply interpolate (f:=fun j => ((2*j)^(2*j))^F * 2^(A+B*j))
    (g:=fun j => 2^(C+D*j)) hx hy _ _ (fun _ => by positivity) hl hr
  · intro k
    rw [mul_pow,affine,pow_right_comm]
    have h:=Nat.pow_le_pow_left (even_convex k) F
    rw [mul_pow _ _ F] at h
    exact (Nat.mul_le_mul_right _ h).trans_eq (by rw [mul_mul_mul_comm])
  exact fun k => (affine C D k).symm.le
theorem choose_tangent {N x J Q B f s:Nat} (hx:x≤J)
    (hb:N.choose x ^ Q≤2^B)
    (hs:(N-x)^Q * 2^s≤x^Q * 2^f) :
    N.choose J ^ Q * 2^(f*x+s*J)≤2^(B+s*x+f*J):=by
  induction J,hx using Nat.le_induction with
  | base =>
    rw [add_comm (f*x),add_assoc,pow_add 2 B]
    exact Nat.mul_le_mul_right _ hb
  | succ j hj ih =>
    have h:N.choose (j+1) ^ Q * 2^s≤N.choose j ^ Q * 2^f:=by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (j+1)^Q by positivity)
      rw [mul_right_comm,← mul_pow,Nat.choose_succ_right_eq,mul_pow,mul_assoc,
        mul_assoc _ (2^f),mul_comm (2^f)]
      refine Nat.mul_le_mul_left _ (le_trans ?_ (hs.trans ?_))
      · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by lia) _)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by lia) _)
    rw [mul_add s j 1,mul_one,← add_assoc,pow_add _ _ s,← mul_assoc,
      mul_right_comm _ _ (2^s),mul_add f j 1,mul_one,← add_assoc,pow_add _ _ f]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ih
theorem check_of_log {Q d A B C D j u:Nat}
    (hu:(2*j)^Q≤2^u) (hc:u*(2*j)*d+(A+B*j)≤C+D*j) :
    check (Q*d) A B C D j:=by
  have h:=Nat.pow_le_pow_left (Nat.pow_le_pow_left hu (2*j)) d
  rw [pow_right_comm _ Q,← pow_mul _ Q,← pow_mul 2 u,← pow_mul 2] at h
  unfold check
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hc
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyConvex
section SourceQuadEntropyProfile
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {n:Nat} {L:Line} {S:Finset (Fin n)}
  {Q d G C J:Nat}
def Label (Q d G C e w:Nat) :=
  w^(Q*d) * (2^(G*d) * (d^e)^(Q*d)) ≤
    (e^e)^(Q*d) * 2^(C*(Q*d)+G*e)
theorem label_large {e w:Nat} (he:d≤e) (hw:w≤2^C) :
    Label Q d G C e w:=by
  unfold Label
  rw [pow_add,pow_mul 2 C,mul_left_comm _ ((2^C)^(Q*d)),mul_comm ((e^e)^(Q*d))]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hw _) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ he))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left he _) _))
/-- Multiply label bounds at a fixed profile. The first label is translated
    to zero and has at least D appearances, so it costs no message bits. -/
theorem product_price {p:Plan n L.m} (hp:p∈plans L S) (hd:d≤L.D)
    (hl : ∀ e≤(sites p).card,Label Q d G C e (L.bound (sites p).card e)) :
    (∏ j,size L p j)^(Q*d) * (2^(G*d*(L.m+1)) * (d^(2*(sites p).card))^(Q*d)) ≤
    (∏ j,degree p j ^ degree p j)^(Q*d) *
      (2^(C*(Q*d)*L.m) * 2^(G*(2*(sites p).card))):=by
  let cost:=fun j:Fin (L.m+1) => if j≠0 then 2^(C*(Q*d)) else 1
  have h (j:Fin (L.m+1)) :
      size L p j ^ (Q*d) * (2^(G*d) * (d^(degree p j))^(Q*d)) ≤
      (degree p j ^ degree p j)^(Q*d) * (cost j * 2^(G*degree p j)):=by
    by_cases hj:j=0
    · subst j
      have he:=hd.trans (mem_filter.mp hp).2.2.2.2.2
      simpa [cost,size,Label] using
        (label_large (Q:=Q) (G:=G) (C:=0) he (show 1≤2^0 by decide))
    have he:degree p j≤(sites p).card:=card_le_card (filter_subset _ _)
    simpa only [size,ite_eq_right hj,cost,ite_eq_left hj,Label,pow_add] using hl _ he
  have hc:(∏ j,cost j)=2^(C*(Q*d)*L.m):=by
    unfold cost
    have hz:(univ.filter fun j:Fin (L.m+1) => j≠0)=univ.erase 0:=by ext; simp
    rw [← prod_filter,prod_const,← pow_mul,hz,
      card_erase_of_mem (mem_univ _),card_fin,Nat.add_sub_cancel]
  have hs:(∏ j,2^(G*degree p j))=2^(G*(2*(sites p).card)):=by
    rw [prod_pow_eq_pow_sum,← mul_sum,degree_sum]
  have hh:=prod_le_prod (s:=univ) (fun j _ => h j)
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,
    card_fin,prod_pow,prod_pow,prod_pow,prod_pow_eq_pow_sum,degree_sum,hc,hs,← pow_mul 2] at hh
  exact hh
private theorem combine
    {W X Y N P B F A T Z M U E V R H:Nat}
    (hX:0 < X) (hY:0 < Y) (hP:0 < P) (hB:0 < B)
    (hF:0 < F) (hH:0 < H) (hZ:0 < Z) (hU:0 < U) (hV:0 < V)
    (hw:W*X≤Y) (hn:N*P≤B*F) (ha:A*(F*H)≤T*Z)
    (hm:M*(U*Z)≤E*(X*V)) (hr:R*(Y*(B*V))≤P*(H*U)) :
    W*M*N*A*R≤T*E:=by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X*Y*P*B*F*H*Z*U*V by positivity)
  refine (le_of_eq ?_).trans ((Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hw hn) ha) (Nat.mul_le_mul hm hr)).trans_eq ?_) <;> ac_rfl
def rowCheck (Q d G m Y B f s x l J:Nat) :=
  check (Q*d) (d*(Y+B+s*x)) (2*G) (d*f*x+G*d*(m+1)) (d*(s+2*l)) J
variable {a b f s x l Y B m W N M E:Nat}
private theorem profile_bound (hq:0 < Q) (hd:0 < d)
    (hw:W^Q * 2^(C*Q*m)≤2^Y)
    (hn:N^Q * 2^(f*x+s*J)≤2^(B+s*x+f*J))
    (ha:a^Q * 2^(f+2*l)≤(b*2)^Q * (d^2)^Q)
    (hm:M^(Q*d) * (2^(G*d*(m+1)) * (d^(2*J))^(Q*d)) ≤
      E^(Q*d) * (2^(C*(Q*d)*m) * 2^(G*(2*J))))
    (hr:rowCheck Q d G m Y B f s x l J) :
    W*M*N*a^J*(2*J)^(2*J)≤(b*2)^J * E:=by
  have hw':W^(Q*d) * 2^(C*(Q*d)*m)≤2^(Y*d):=by
    have h:=Nat.pow_le_pow_left hw d
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,show C*Q*m*d=C*(Q*d)*m by ring] at h
    exact h
  have hn':N^(Q*d) * 2^((f*x+s*J)*d)≤2^((B+s*x)*d) * 2^(f*J*d):=by
    have h:=Nat.pow_le_pow_left hn d
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,add_mul (B+s*x),pow_add 2 ((B+s*x)*d)] at h
    exact h
  have ha':(a^J)^(Q*d) * (2^(f*J*d) * 2^(2*l*J*d)) ≤
      ((b*2)^J)^(Q*d) * (d^(2*J))^(Q*d):=by
    have h:=Nat.pow_le_pow_left (Nat.pow_le_pow_left ha J) d
    rw [mul_pow _ _ J,mul_pow _ _ J,mul_pow _ _ d,mul_pow _ _ d] at h
    rw [← pow_add]
    refine (le_of_eq ?_).trans (h.trans_eq ?_) <;> simp only [← pow_mul] <;>
      congr 2 <;> ring
  have hr':((2*J)^(2*J))^(Q*d) * (2^(Y*d) * (2^((B+s*x)*d) * 2^(G*(2*J)))) ≤
      2^((f*x+s*J)*d) * (2^(2*l*J*d) * 2^(G*d*(m+1))):=by
    unfold rowCheck check at hr
    simp only [← pow_add]
    refine (le_of_eq ?_).trans (hr.trans_eq ?_)
    · congr 2; ring
    congr 1; ring
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hq hd).ne').mp
  rw [mul_pow,mul_pow _ _ (Q*d),mul_pow _ _ (Q*d),mul_pow _ _ (Q*d),
    mul_pow ((b*2)^J)]
  exact combine (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hw' hn' ha' hm hr'
structure Segment (L:Line) (n a b:Nat) where
  x:Nat
  y:Nat
  Q:Nat
  d:Nat
  G:Nat
  C:Nat
  Y:Nat
  B:Nat
  f:Nat
  slope:Nat
  l:Nat
  scale:0 < Q
  width:0 < d
  first:d≤L.D
  target:((n+1)^(L.m+1) * (n.choose L.s * 2^197))^Q * 2^(C*Q*L.m)≤2^Y
  choose:(n-L.s).choose x ^ Q≤2^B
  tangent:(n-L.s-x)^Q * 2^slope≤x^Q * 2^f
  pair:a^Q * 2^(f+2*l)≤(b*2)^Q * (d^2)^Q
  left:rowCheck Q d G L.m Y B f slope x l x
  right:rowCheck Q d G L.m Y B f slope x l y
  labels : ∀ J,x≤J→J≤y → ∀ e≤J,Label Q d G C e (L.bound J e)
def Profile (L:Line) (a b:Nat) (p:Plan n L.m) :=
  let J:=(sites p).card
  (n+1)^(L.m+1) * (n.choose L.s * 2^197 * weight L a b p) *
    ((n-L.s).choose J * (2*J)^(2*J)) ≤
    L.charge * b^n * ((∏ j,degree p j ^ degree p j) * 2^J)
theorem Segment.profile (r:Segment L n a b) {p:Plan n L.m}
    (hp:p∈plans L S) (hx:r.x≤(sites p).card) (hy:(sites p).card≤r.y) :
    Profile L a b p:=by
  have hc:L.charge=1:=by
    obtain ⟨_,_,hr,hl,_⟩:=(mem_filter.mp hp).2
    exact ite_eq_left (hl.trans (Nat.add_le_add_left hr.upper _))
  have hj:(sites p).card≤n:=by simpa using card_le_univ (sites p)
  have h:=profile_bound r.scale r.width r.target (choose_tangent hx r.choose r.tangent)
    r.pair (product_price hp r.first (r.labels _ hx hy)) (check_between hx hy r.left r.right)
  simp only [Profile,weight,hc,one_mul]
  refine (le_of_eq ?_).trans ((Nat.mul_le_mul_right (b^(n-(sites p).card)) h).trans_eq ?_)
  · ac_rfl
  rw [mul_pow,mul_right_comm _ _ (b^_),mul_right_comm (b^_) (2^_),← pow_add,
    Nat.add_sub_of_le hj]
  ac_rfl
theorem budget_of_segments
    (cover : ∀ J,L.m*L.D≤L.U+J→J≤L.cap (L.m+1) →
      ∃ r:Segment L n a b,r.x≤J∧J≤r.y):Budget L n a b:=by
  apply budget_of_endpoint_bound
  intro S _ p hp
  obtain ⟨_,_,hr,hl,_⟩:=(mem_filter.mp hp).2
  obtain ⟨r,hx,hy⟩:=cover _ hl hr.upper
  exact r.profile hp hx hy
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyProfile
section SourceQuadEntropyRank
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
private def tail:Nat→Nat
  | 0 => 27184
  | 1 => 17184
  | 2 => 14367
  | 3 => 13100
  | 4 => 12400
  | _ => 12000
private theorem tail_step (i:Nat) :
    tail (i+1) + 10000*(i+1)≤tail i * (i+1):=by
  rcases i with _|_|_|_|_|i <;> simp only [tail] <;> lia
private theorem exponential (k:Nat) :
    10000 * (k+1)^k≤27184 * k^k:=by
  let t:=fun i => k.choose i * k^(k-i)
  have hr (i:Nat):(i+1) * t (i+1)≤t i:=by
    by_cases hi:i < k
    · dsimp [t]
      rw [← mul_assoc,mul_comm (i+1),Nat.choose_succ_right_eq,mul_assoc]
      apply Nat.mul_le_mul_left
      rw [show k-i=(k-(i+1))+1 by lia,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (by lia)
    simp [t,Nat.choose_eq_zero_of_lt (by lia:k < i+1)]
  have hs (i:Nat):10000 * (∑ j∈range i,t j) + tail i * t i≤27184 * k^k:=by
    induction i with
    | zero => simp [t,tail]
    | succ i ih =>
      rw [sum_range_succ,mul_add,add_assoc]
      refine le_trans (Nat.add_le_add_left ?_ _) ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
      calc
        _=10000*(i+1) * t i + tail (i+1) * ((i+1)*t (i+1)):=by rw [Nat.succ_eq_add_one]; ring
        _≤10000*(i+1) * t i + tail (i+1) * t i :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr i)) _
        _≤_:=by
          rw [← add_mul,add_comm (_ * (i+1)),mul_right_comm (tail i)]
          exact Nat.mul_le_mul_right _ (tail_step i)
  have he:(k+1)^k = ∑ i∈range (k+1),t i:=by
    rw [add_comm,add_pow,add_comm 1 k]
    refine sum_congr rfl fun i _ => ?_
    simp [t,mul_comm]
  rw [he]
  exact (Nat.le_add_right _ _).trans (hs _)
private theorem exponential_steps {e d:Nat} (he:e≤d) :
    10000^(d-e) * d^e≤27184^(d-e) * e^e:=by
  induction d,he using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    have hs:10000 * (d+1)^e≤27184 * d^e:=by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_self_pos (n:=e))
      rw [mul_assoc,← mul_pow,mul_assoc]
      have h':(d+1)*e≤(e+1)*d:=by nlinarith
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' e)).trans ?_
      rw [mul_pow,← mul_assoc]
      exact (Nat.mul_le_mul_right _ (exponential e)).trans_eq (by ring)
    rw [Nat.succ_sub h,pow_succ,pow_succ 27184,mul_assoc]
    refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [mul_left_comm,mul_comm _ 27184,mul_assoc]
    exact Nat.mul_le_mul_left _ ih
set_option exponentiation.threshold 2000
theorem entropy_slope {e d:Nat} (he:e≤d) :
    (d^e)^1000≤(e^e)^1000 * 2^(1443*(d-e)):=by
  have h:=Nat.pow_le_pow_left (exponential_steps he) 1000
  rw [mul_pow,mul_pow,pow_right_comm 10000,pow_right_comm 27184] at h
  have hu:27184^1000≤10000^1000 * 2^1443:=by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (10000^1000)^(d-e) by positivity)
  refine h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)).trans_eq ?_)
  rw [mul_pow _ _ (d-e),pow_mul 2]
  ac_rfl
variable {Q d G C e t H w:Nat}
def Need (Q d G e H:Nat) :=
  2^(G*d) * (d^e)^(Q*d)≤(e^e)^(Q*d) * 2^(G*e+d*H)
theorem Need.label (h:Need Q d G e H)
    (hw:w^Q * 2^H≤2^(C*Q)):Label Q d G C e w:=by
  have hp:=Nat.pow_le_pow_left hw d
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm H,mul_assoc C] at hp
  unfold Label
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [pow_add 2 (G*e),pow_add 2 (C*(Q*d))]
  calc
    _=(e^e)^(Q*d) * ((w^(Q*d)*2^(d*H)) * 2^(G*e)):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
theorem Need.mono (h:Need Q d G e H) (hg:d^(Q*d)≤2^G) (he:e≤t) :
    Need Q d G t H:=by
  induction t,he using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    have ht:t^t≤(t+1)^(t+1) :=
      (Nat.pow_le_pow_left (Nat.le_succ t) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))
    unfold Need
    rw [pow_succ d,mul_pow _ _ (Q*d),← mul_assoc]
    refine (Nat.mul_le_mul ih hg).trans ?_
    rw [mul_assoc,← pow_add,show G*t+d*H+G=G*(t+1)+d*H by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
theorem Need.rank (he:e≤d)
    (h:(1000*G + 1443*Q*d)*(d-e)≤1000*d*H):Need Q d G e H:=by
  have hc:=Nat.pow_le_pow_left (entropy_slope he) (Q*d)
  rw [pow_right_comm (d^e),mul_pow _ _ (Q*d),pow_right_comm (e^e),← pow_mul 2] at hc
  unfold Need
  apply (Nat.pow_le_pow_iff_left (by decide:1000≠0)).mp
  rw [mul_pow _ _ 1000,mul_pow _ _ 1000,← pow_mul 2,← pow_mul 2]
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_left_comm,← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have hh:=Nat.sub_add_cancel he
  calc
    _=(1000*G+1443*Q*d)*(d-e) + G*e*1000:=by
      have hh':G*d=G*(d-e) + G*e:=by rw [← mul_add,hh]
      rw [hh']
      ring
    _≤_:=(Nat.add_le_add_right h _).trans_eq (by ring)
theorem label_of_rank {h K slope ℓ:Nat} (he:e≤d) (hk:ℓ≤K)
    (hr:100*(d-e)≤slope*ℓ)
    (hs:(1000*G+1443*Q*d)*slope≤Q*(64-h)*d*100000)
    (hw:w≤2^(64*K-(64-h)*ℓ)):Label Q d G (64*K) e w:=by
  apply Need.label (H:=Q*(64-h)*ℓ)
  · apply Need.rank he
    apply Nat.le_of_mul_le_mul_right _ (by decide:0 < 100)
    calc
      _=(1000*G+1443*Q*d)*(100*(d-e)):=by ring
      _≤_:=Nat.mul_le_mul_left _ hr
      _≤_:=by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ hs).trans_eq (by ring)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw Q)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh:=Nat.mul_le_mul (Nat.sub_le 64 h) hk
  rw [show Q*(64-h)*ℓ=(64-h)*ℓ*Q by ring,← add_mul,Nat.sub_add_cancel hh]
theorem Need.of_logs {u l:Nat} (hu:d^Q≤2^u) (hl:0 < e→2^l≤e^Q)
    (hc:G*d + u*e*d≤l*e*d + (G*e+d*H)):Need Q d G e H:=by
  have he:2^(l*e*d)≤(e^e)^(Q*d):=by
    rcases Nat.eq_zero_or_pos e with rfl|he
    · simp
    rw [pow_mul,pow_mul 2,pow_mul _ Q,pow_right_comm e e Q]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (hl he) e) d
  have hd:(d^e)^(Q*d)≤2^(u*e*d):=by
    rw [pow_mul,pow_right_comm d e Q,pow_mul 2,pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hu e) d
  unfold Need
  refine (Nat.mul_le_mul_left _ hd).trans (le_trans ?_ (Nat.mul_le_mul_right _ he))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hc
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyRank
section SourceQuadEntropyBasis
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
private theorem choose_concave (k i:Nat) :
    (k+i).choose k * (k+(i+2)).choose k≤(k+(i+1)).choose k ^ 2:=by
  have h (j:Nat):(k+j).choose k * (k+j+1)=(k+(j+1)).choose k * (j+1):=by
    rw [Nat.choose_mul_succ_eq,add_assoc,Nat.add_sub_cancel_left]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k+i+1)*(i+2) by positivity)
  calc
    _=((k+i).choose k * (k+i+1)) * ((k+(i+2)).choose k * (i+2)):=by ring
    _=(k+(i+1)).choose k ^ 2 * ((i+1)*(k+(i+1)+1)):=by
      rw [h i,← h (i+1)]
      ring
    _≤_:=Nat.mul_le_mul_left _ (by nlinarith)
variable {Q d G C e H K Y R F t:Nat}
private theorem geometric {a b v:Nat} (k:Nat) :
    (a*b^(v*(k+1)))^2=(a*b^(v*k)) * (a*b^(v*(k+2))):=by
  rw [mul_pow,pow_two a,← mul_mul_mul_comm,← pow_mul,← pow_add]
  congr 2
  ring
theorem shifted {a b c v w:Nat} (hc:0 < c)
    (ht:t≤R) (h0:a*b^(v*0)≤((K+0).choose K)^F * (c*d^(w*0)))
    (hR:a*b^(v*R)≤((K+R).choose K)^F * (c*d^(w*R))) (hd:0 < d) :
    a*b^(v*t)≤((K+t).choose K)^F * (c*d^(w*t)):=by
  apply interpolate (f:=fun i => a*b^(v*i))
    (g:=fun i => ((K+i).choose K)^F * (c*d^(w*i))) (Nat.zero_le _) ht
    (fun i => (geometric i).le) _ _ h0 hR
  · intro i
    rw [mul_pow _ _ 2,geometric,mul_mul_mul_comm,← mul_pow,pow_right_comm _ F]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (choose_concave K i) F)
  intro i
  exact Nat.mul_pos (Nat.pow_pos (Nat.choose_pos (Nat.le_add_right _ _))) (by positivity)
private theorem change_basis (ht:t≤R) (hd:0 < d) :
    (Y^F * 2^(G*d) * (d^(R-t))^F ≤
      ((K+t).choose K)^F * 2^(C*F+G*(R-t))) ↔
    (Y^F * 2^(G*d) * (d^R)^F * (2^(G*t)) ≤
      ((K+t).choose K)^F * (2^(C*F+G*R) * d^(F*t))):=by
  have hp:0 < (d^t)^F * 2^(G*t):=by positivity
  rw [← Nat.mul_le_mul_right_iff hp]
  have hh:(d^(R-t))^F * (d^t)^F=(d^R)^F:=by
    rw [← mul_pow,← pow_add,Nat.sub_add_cancel ht]
  have hh':2^(C*F+G*(R-t)) * 2^(G*t)=2^(C*F+G*R):=by
    rw [← pow_add,add_assoc,← mul_add,Nat.sub_add_cancel ht]
  rw [← mul_assoc,mul_assoc _ ((d^(R-t))^F),hh,← mul_assoc _ ((d^t)^F),
    mul_right_comm _ ((d^t)^F),mul_assoc _ (2^(C*F+G*(R-t))),hh',mul_assoc _ (2^(C*F+G*R)),
    pow_right_comm d t,← pow_mul d F]
theorem label_of_basis {w:Nat} (hd:0 < d) (he:e≤R)
    (hw:w * (K+(R-e)).choose K≤Y)
    (hl:Y^(Q*d) * 2^(G*d) * (d^R)^(Q*d)≤2^(C*(Q*d)+G*R))
    (hr:Y^(Q*d) * 2^(G*d)≤((K+R).choose K)^(Q*d) * 2^(C*(Q*d))) :
    Label Q d G C e w:=by
  have h0:=(change_basis (K:=K) (Y:=Y) (C:=C) (G:=G)
    (F:=Q*d) (Nat.zero_le R) hd).mp (by simpa using hl)
  have hR:=(change_basis (K:=K) (Y:=Y) (C:=C) (G:=G)
    (F:=Q*d) (le_refl R) hd).mp (by simpa using hr)
  have ht:=Nat.sub_le R e
  have hh:=(change_basis ht hd).mpr
    (shifted (by positivity) ht h0 hR hd)
  rw [Nat.sub_sub_self he] at hh
  have hg:=Nat.pow_le_pow_left hw (Q*d)
  rw [mul_pow] at hg
  unfold Label
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos
    (Nat.choose_pos (Nat.le_add_right K (R-e))) (n:=Q*d))
  calc
    _=w^(Q*d) * ((K+(R-e)).choose K)^(Q*d) * 2^(G*d) * (d^e)^(Q*d):=by
      rw [← mul_assoc,mul_comm _ (w^_),← mul_assoc]
    _≤_:=(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)).trans hh
    _≤_:=Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.pow_self_pos))
def basisBound (h K d J e:Nat) :=
  if d-e≤K then 2^(64*K-(64-h)*(d-e)) else J.choose K / (d-e).choose K
theorem basis_prices {m k h δ:Nat} {line:Fin m→Line} {i:Fin m}
    {defect:Nat→Nat} (hc:(line i).cap ((line i).m+1)≤2^h) (hh:h≤64)
    (hk:k=(line i).s + K) (hd:(line i).D=d+δ)
    (hδ : ∀ j,defect j≤δ) (hb:(line i).bound=basisBound h K d) :
    Prices line defect k i:=by
  intro J e _ hu _
  rw [hb,basisBound,hk,Nat.add_sub_cancel_left]
  have hs (ℓ:Nat) (hl:ℓ≤d-e) :
      ∀ j < ℓ,defect ((line i).s+j) + (d-e)≤(line i).D-e:=by
    intro j hj
    have:=hδ ((line i).s+j)
    lia
  split
  · next he =>
      exact ⟨_,_,le_rfl,Nat.add_le_add_left he _,hs _ le_rfl,
        .inl (rank_price hh (hu.trans hc) he)⟩
  · next he =>
      exact ⟨d-e,K,(Nat.lt_of_not_ge he).le,le_rfl,hs _ (Nat.lt_of_not_ge he).le,
        .inl (by simp)⟩
theorem basis_labels {h J y:Nat} (hd:0 < d) (heq:d=K+R) (hj:J≤y)
    (hs:1000*G+1443*Q*d≤Q*(64-h)*d*1000)
    (hl:(y.choose K)^(Q*d) * 2^(G*d) * (d^R)^(Q*d)≤2^((64*K)*(Q*d)+G*R))
    (hr:(y.choose K)^(Q*d) * 2^(G*d)≤((K+R).choose K)^(Q*d) * 2^((64*K)*(Q*d))) :
    Label Q d G (64*K) e (basisBound h K d J e):=by
  unfold basisBound
  split
  · next he =>
      by_cases ht:e≤d
      · refine label_of_rank (slope:=100) (ℓ:=d-e) (h:=h) ht he le_rfl ?_ le_rfl
        exact (Nat.mul_le_mul_right 100 hs).trans_eq (by ring)
      apply label_large (Nat.le_of_not_ge ht)
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge ht)]
  · next he =>
      have hr':e≤R:=by lia
      rw [show d-e=K+(R-e) by lia]
      exact label_of_basis hd hr' ((Nat.div_mul_le_self _ _).trans
        (Nat.choose_le_choose K hj)) hl hr
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyBasis
section SourceQuadEntropyDirected
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {Q d C G h m n s x l f t K R B Y u v y a b:Nat}
theorem target_of_log (hn:n+1≤2^(h+1)) (hu:n.choose s ^ Q≤2^u)
    (hy:((h+1)*(m+1)+197+C*m)*Q+u≤Y) :
    ((n+1)^(m+1) * (n.choose s * 2^197))^Q * 2^(C*Q*m)≤2^Y:=by
  rw [mul_pow,mul_pow _ _ Q]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) Q) (Nat.mul_le_mul_right _ hu))).trans ?_
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (le_trans (le_of_eq (by ring)) hy)
theorem compare_logs (hu:a^Q≤2^u) (hv:2^v≤b^Q) (he:u+x≤v+y) :
    a^Q * 2^x≤b^Q * 2^y:=by
  refine (Nat.mul_le_mul_right _ hu).trans (le_trans ?_ (Nat.mul_le_mul_right _ hv))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he
theorem pair_of_logs (ha:a^Q≤2^u) (hb:2^v≤(b*2*d^2)^Q)
    (hc:u+(f+2*l)≤v):a^Q * 2^(f+2*l)≤(b*2)^Q * (d^2)^Q:=by
  rw [← mul_pow]
  refine (Nat.mul_le_mul_right _ ha).trans (le_trans ?_ hb)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hc
theorem endpoint_of_log (hu:(2*y)^Q≤2^u)
    (hc:u*(2*y)*d+(d*(Y+B+t*x)+2*G*y)≤d*f*x+G*d*(m+1)+d*(t+2*l)*y) :
    rowCheck Q d G m Y B f t x l y:=check_of_log hu hc
theorem basis_left (hu:y.choose K ^ Q≤2^u) (hv:d^Q≤2^v)
    (hc:u*d+G*d+v*R*d≤C*(Q*d)+G*R) :
    (y.choose K)^(Q*d) * 2^(G*d) * (d^R)^(Q*d)≤2^(C*(Q*d)+G*R):=by
  rw [pow_mul,pow_mul _ Q,pow_right_comm d R Q]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu d))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left hv R) d)).trans ?_
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hc
theorem basis_right (hu:y.choose K ^ Q≤2^u) (hv:2^v≤(K+R).choose K ^ Q)
    (hc:u*d+G*d≤v*d+C*(Q*d)) :
    (y.choose K)^(Q*d) * 2^(G*d)≤((K+R).choose K)^(Q*d) * 2^(C*(Q*d)):=by
  refine compare_logs ?_ ?_ hc
  · rw [pow_mul,pow_mul 2]
    exact Nat.pow_le_pow_left hu d
  rw [pow_mul,pow_mul _ Q]
  exact Nat.pow_le_pow_left hv d
theorem upper {j:Nat}
    (hc:PairReplay.high (a*2^40) (u+40*128^j) j=true):a^(128^j)≤2^u:=by
  have h:=PairReplay.high_bound hc
  rw [mul_pow,pow_add,pow_mul 2 40] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)
theorem choose_upper {j:Nat}
    (hc:PairReplay.high (n.descFactorial s / s.factorial) u j=true) :
    n.choose s ^ (128^j)≤2^u:=by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact PairReplay.high_bound hc
theorem choose_lower {j:Nat}
    (hc:PairReplay.low (n.descFactorial s / s.factorial) u j=true) :
    2^u≤n.choose s ^ (128^j):=by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact PairReplay.low_bound hc
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyDirected
