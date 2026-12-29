import QuadTerminalPage
import QuadEntropyDirected
import QuadTerminalGrid
section SourceQuadEntropyBinomial
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
private theorem mode_bound (n j:Nat) (hn:j < n) :
    n^n≤(n+1) * (n.choose j * (j^j * (n-j)^(n-j))):=by
  let term:=fun i => n.choose i * (j^i * (n-j)^(n-i))
  have he (i:Nat) (hi:i < n) :
      term (i+1) * ((i+1)*(n-j))=term i * (j*(n-i)):=by
    unfold term
    calc
      _=(n.choose (i+1)*(i+1))*(j^(i+1)*((n-j)^(n-(i+1))*(n-j))):=by ring
      _=_:=by
        rw [Nat.choose_succ_right_eq,← pow_succ,show n-(i+1)+1=n-i by lia,pow_succ j]
        ring
  have hm (i:Nat) (hi:i≤n):term i≤term j:=by
    rcases le_total i j with h|h
    · refine Nat.decreasingInduction' (motive:=fun t => term t≤term j) ?_ h le_rfl
      intro t ht _ ih
      refine le_trans ?_ ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos t) (Nat.sub_pos_of_lt hn))
      rw [he t (by lia)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (by lia))
    induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      refine le_trans ?_ (ih (by lia))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) (Nat.sub_pos_of_lt hn))
      rw [he i hi]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by lia) (by lia))
  have hu:=sum_le_sum (s:=range (n+1)) (fun i hi => hm i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,smul_eq_mul,card_range] at hu
  refine le_trans (le_of_eq ?_) hu
  have hh:=add_pow j (n-j) n
  rw [Nat.add_sub_of_le hn.le] at hh
  rw [hh]
  refine sum_congr rfl fun i _ => ?_
  simp only [term,Nat.cast_id,mul_comm (n.choose i)]
namespace Logs
theorem choose_upper (g:Logs) {n j:Nat} (hj:j≤n) :
    n.choose j ^ g.Q≤2^(g.bup n j):=by
  unfold bup
  split
  · next h => rcases h with rfl|rfl <;> simp
  next h =>
    have hl:=g.lower j (by lia)
    have hr:=g.lower (n-j) (by lia)
    have hh:=Nat.pow_le_pow_left (PairReplay.entropy n j hj) g.Q
    rw [mul_pow,mul_pow,pow_right_comm j,pow_right_comm (n-j),pow_right_comm n] at hh
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^g.lo j)^j * (2^g.lo (n-j))^(n-j) by positivity)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left hr _))).trans ?_
    refine hh.trans ((Nat.pow_le_pow_left (g.upper n) _).trans ?_)
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm (g.hi n),mul_comm (g.lo j),mul_comm (g.lo (n-j))]
    lia
theorem choose_lower (g:Logs) {n j:Nat} (hj:j≤n) :
    2^(g.bdown n j - g.hi (n+1))≤n.choose j ^ g.Q:=by
  by_cases h:g.bdown n j≤g.hi (n+1)
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact Nat.pow_pos (Nat.choose_pos hj)
  unfold bdown at h ⊢
  split
  · next hs => simp [hs] at h
  next hs =>
    simp only [ite_eq_right hs] at h
    have hu:=Nat.pow_le_pow_left (mode_bound n j (by lia)) g.Q
    rw [mul_pow,mul_pow,mul_pow,pow_right_comm n,pow_right_comm j,pow_right_comm (n-j)] at hu
    have hv:=(Nat.pow_le_pow_left (g.lower n (by lia)) n).trans
      (hu.trans (Nat.mul_le_mul (g.upper (n+1))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (g.upper j) j)
          (Nat.pow_le_pow_left (g.upper (n-j)) (n-j))))))
    rw [mul_left_comm,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add] at hv
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(g.hi (n+1)+(g.hi j*j+g.hi (n-j)*(n-j))) by positivity)
    refine le_trans ?_ hv
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm (g.lo n),mul_comm (g.hi j),mul_comm (g.hi (n-j))]
    lia
end Logs
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyBinomial
section SourceQuadEntropyTight
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {L:Line} {n a b m K:Nat}
theorem budget_of_sharp_segments
    (cover : ∀ J,L.m*L.D≤L.U+J→J≤L.cap (L.m+1) →
      ∃ r:Segment L n (a*L.m) (b*(L.m+1)),r.x≤J∧J≤r.y):Budget L n a b:=by
  apply budget_of_sharp_endpoint
  intro S _ p hp
  obtain ⟨_,_,hr,hl,_⟩:=(mem_filter.mp hp).2
  obtain ⟨r,hx,hy⟩:=cover _ hl hr.upper
  have h:=r.profile hp hx hy
  let J:=(sites p).card
  have hj:J≤n:=by simpa [J] using card_le_univ (sites p)
  have hd:(L.m+1)^n=(L.m+1)^J * (L.m+1)^(n-J):=by rw [← pow_add,Nat.add_sub_of_le hj]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (L.m+1)^(n-J) by positivity)
  simp only [Profile,weight,mul_pow] at h ⊢
  rw [hd] at h
  dsimp [J] at *
  refine (le_of_eq ?_).trans (h.trans_eq ?_) <;> ring
theorem sharper_rate {d f rate:Nat} {g:Logs}
    (hd:0 < d) (hr:a^g.Q * 2^rate≤b^g.Q)
    (hf:f + g.hi ((m+1)*m)≤rate + g.Q) :
    (a*m)^g.Q * 2^(f+2*g.lo (d*(m+1)))≤(b*(m+1)*2)^g.Q * (d^2)^g.Q:=by
  have h:=g.lower (d*(m+1)) (by positivity)
  have hh:((m+1)*m)^g.Q * 2^f≤2^rate * 2^g.Q:=by
    refine (Nat.mul_le_mul_right _ (g.upper _)).trans ?_
    rw [← pow_add,← pow_add,add_comm]
    exact Nat.pow_le_pow_right (by decide) hf
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (m+1)^g.Q by positivity)
  rw [pow_add,pow_mul' 2 2,mul_pow]
  calc
    _=a^g.Q * (((m+1)*m)^g.Q * 2^f) * (2^g.lo (d*(m+1)))^2:=by
      rw [mul_pow (m+1)]
      ring
    _≤_:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (Nat.pow_le_pow_left h 2)
    _=(a^g.Q * 2^rate) * (2^g.Q * ((d*(m+1))^g.Q)^2):=by ring
    _≤_:=(Nat.mul_le_mul_right _ hr).trans_eq (by
      rw [mul_pow d,pow_right_comm d 2 _,mul_pow _ _ g.Q,mul_pow b]
      ring)
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyTight
section SourceQuadEntropySchedule
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
structure Shape where
  h:Nat
  k:Nat
  δ:Nat
  gamma:Nat
  start:Nat
  rate:Nat
def Shape.ok (P:Shape) (g:Logs) (a b:Nat) :=
  P.h≤64∧a^g.Q * 2^P.rate≤b^g.Q
def Shape.defect (P:Shape) (j:Nat):=min P.δ (P.start + P.gamma*j/100)
def Shape.eps (P:Shape) (s:Nat):=P.δ - (P.start+(P.gamma*s+99)/100)
abbrev Parts:=List (Nat × Nat × Nat)
abbrev Intervals:=List (Nat × Parts)
def Uses (p:Nat→Nat→Nat→Prop) (s:Nat) (I:Intervals) :=
  ∀ z∈I,∀ r∈z.2,p (s+r.1) r.2.1 r.2.2
structure RowData where
  N:Nat
  K:Nat
  rmax:Nat
  d:Nat
  f:Nat
  l:Nat
  Y:Nat
  labels:Nat
  slopeDen:Nat
def rowData (P:Shape) (g:Logs) (s m D:Nat):RowData :=
  let K:=P.k-s
  let eps:=P.eps s
  let rmax:=D-P.δ
  let d:=rmax+eps
  ⟨2^P.h-s,K,rmax,d,P.rate+g.Q-g.hi ((m+1)*m),g.lo (d*(m+1)),
    ((P.h+1)*(m+1)+197+64*K*m)*g.Q+g.bup (2^P.h) s,m+1,
    if eps=0 then 100 else 100+P.gamma⟩
def ceilRatio (x d:Nat):=(x+d-1)/d
def Logs.chooseLo (g:Logs) (n j:Nat):=g.bdown n j - g.hi (n+1)
def cut (P:Shape) (y:Nat) (z:Nat × Nat × Nat) :=
  max z.1 (z.1+1+(y-z.1+z.2.2)/(z.2.1+1)-P.δ)
def nested (P:Shape) (g:Logs) (W:RowData) (G y u:Nat)
    (z:Nat × Nat × Nat):Bool :=
  let r:=cut P y z
  let e:=W.rmax-u
  let loss:=g.bup y z.1 + g.hi z.2.1
  let supply:=64*W.K*g.Q+g.chooseLo r z.1
  decide (0 < z.1∧z.1≤W.K∧z.1≤y∧r≤u∧loss≤supply ∧
    G*W.d+g.hi W.d*e*W.d≤g.lo e*e*W.d + (G*e+W.d*(supply-loss)))
def fullBasis (g:Logs) (W:RowData) (G y u:Nat):Bool :=
  let e0:=W.rmax-u
  let e1:=W.rmax-W.K
  let p:=g.bup y W.K*W.d + G*W.d
  let q:=g.hi W.d*W.d
  let a:=64*W.K*(g.Q*W.d)
  let b:=G + g.lo (max 1 e0)*W.d
  decide (W.K≤u∧W.K≤y∧p+q*e1≤a+b*e1 ∧
    p+q*e0≤g.chooseLo u W.K*W.d + (a+b*e0))
def splits (P:Shape) (g:Logs) (W:RowData) (G y:Nat):Nat→Parts→Bool
  | u,[] => fullBasis g W G y u
  | u,z::zs => nested P g W G y u z && splits P g W G y (cut P y z - 1) zs
def required (g:Logs) (W:RowData) (x B slope j:Nat):Nat :=
  let left:=g.hi (2*j)*(2*j)*W.d+W.d*(W.Y+B+slope*x)
  let right:=W.d*W.f*x+W.d*(slope+2*W.l)*j
  ceilRatio (left-right) (W.labels*W.d-2*j)
def gain (g:Logs) (W:RowData) (x y:Nat):Nat :=
  let B:=g.bup W.N x
  let slope:=W.f+g.lo x-g.hi (W.N-x)
  max (W.d*g.hi W.d) (max (required g W x B slope x) (required g W x B slope y))
def interval (P:Shape) (g:Logs) (W:RowData) (x y:Nat) (zs:Parts):Bool :=
  let G:=gain g W x y
  decide (0 < x∧x≤y∧y≤W.N∧2*y < W.labels*W.d ∧
    g.hi (W.N-x)≤W.f+g.lo x ∧
    (1000*G+1443*g.Q*W.d)*W.slopeDen≤g.Q*(64-P.h)*W.d*100000) &&
    splits P g W G y W.rmax zs
def intervals (P:Shape) (g:Logs) (W:RowData) (cap:Nat):Nat→Intervals→Bool
  | x,[] => decide (cap < x)
  | x,z::zs => decide (z.1≤cap) && interval P g W x z.1 z.2 &&
    intervals P g W cap (z.1+1) zs
def fits (P:Shape) (g:Logs) (s m U D cap:Nat) (I:Intervals):Bool :=
  let W:=rowData P g s m D
  decide (U+cap < m*D) ||
    (decide (s≤2^P.h∧s≤P.k∧P.δ < D ∧
      g.hi ((m+1)*m)≤P.rate+g.Q ∧
      100*(W.K+P.eps s)≤W.slopeDen*W.K) &&
     intervals P g W cap (m*D-U) I)
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropySchedule
section SourceQuadTerminalBound
namespace Quad.Tasks.Inner.Exposure.Terminal
open Entropy PairReplay
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem price_of_hint {g:Logs} {P:Shape} {j h k addr d:Nat}
    (hh:P.h≤64) (hg:g.Q=128^j)
    (hu:high (numerator k addr d) h j=true)
    (he:h + P.rate=(64+addr*8)*128^j) :
    P.ok g (numerator k addr d) (denominator addr):=by
  refine ⟨hh,?_⟩
  rw [hg]
  refine (Nat.mul_le_mul_right _ (high_bound hu)).trans_eq ?_
  rw [← pow_add,he,denominator,← pow_mul,← pow_add,← pow_mul]
end Quad.Tasks.Inner.Exposure.Terminal
end SourceQuadTerminalBound
section SourceQuadEntropyMiddleCaps
namespace Quad.Tasks.Inner.Exposure.Middle
open PairReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
def offset (s:Nat) :=
  if s=0 then 0 else if s=3840 then 6 else if s=3584 then 75 else
  if s=3328 then 115 else if s=3072 then 142 else if s=2816 then 163 else
  if s=2560 then 180 else if s=2304 then 195 else if s=2048 then 208 else
  if s=1792 then 219 else if s=1536 then 229 else if s=1280 then 238 else
  if s=1024 then 246 else if s=768 then 254 else if s=512 then 261 else
  if s=384 then 268 else if s=256 then 275 else 281
def blockAt (s u:Nat):Option Batch :=
  let first:=if s=0∨1536≤s then 1 else 2
  let i:=offset s + (u-1-first)/64
  middleBundles[i/8]?.bind (fun b => b.blocks[i%8]?)
private def raw (s u:Nat) :=
  if u=2 then middleCap s u else
  match blockAt s u with
  | none => 2^21-s
  | some B =>
    if B.s=s∧B.first<u∧u≤B.first+B.count then
      B.data / stride^(u-1-B.first) % radix
    else 2^21-s
def limit (s u:Nat):=min (2^21-s) (raw s u)
theorem block_mem {s u:Nat} {B:Batch} (h:blockAt s u=some B) :
    B∈middleBundles.flatMap Bundle.blocks:=by
  unfold blockAt at h
  obtain ⟨b,hb,hB⟩:=Option.bind_eq_some_iff.mp h
  exact List.mem_flatMap.mpr ⟨b,List.mem_of_getElem? hb,List.mem_of_getElem? hB⟩
private theorem read_mem (s m x r i:Nat) (hi:i < r) :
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
private theorem item {h k a d n:Nat} {L:List (Bundle h k a d)}
    (hl:(catalogue L).length=n) {R:Test} (hr:R∈catalogue L) :
    ∃ j,entry L hl j=R:=by
  obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hr
  exact ⟨j.cast hl,rfl⟩
theorem limit_covers (s u:Nat) :
    2^21-s≤limit s u ∨
    ∃ j,(middleTest j).m+1=u∧((middleTest j).s=s∨(middleTest j).s=0) ∧
      (middleTest j).cap + (middleTest j).s≤limit s u+s:=by
  suffices 2^21-s≤limit s u ∨
      ∃ R∈catalogue middleBundles,R.m+1=u∧(R.s=s∨R.s=0) ∧
        R.cap + R.s≤limit s u+s by
    rcases this with h|⟨R,hR,ha,hb,hc⟩
    · exact .inl h
    obtain ⟨j,hj⟩:=item middle_length hR
    change middleTest j=R at hj
    exact .inr ⟨j,by rw [hj]; exact ha,by rw [hj]; exact hb,by rw [hj]; exact hc⟩
  unfold limit
  rcases le_total (2^21-s) (raw s u) with h|h
  · exact .inl (le_min le_rfl h)
  rw [min_eq_right h]
  unfold raw
  split
  · exact cap_covers middleBundles le_rfl
  split
  · exact .inl le_rfl
  next B hB =>
    split
    · next he =>
      obtain ⟨hs,hl,hr⟩:=he
      have hm:=read_mem B.s B.first B.data B.count (u-1-B.first) (by lia)
      exact .inr ⟨_,List.mem_flatMap.mpr ⟨B,block_mem hB,hm⟩,
        show B.first+(u-1-B.first)+1=u by lia,.inl hs,Nat.add_le_add_left hs.le _⟩
    exact .inl le_rfl
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleCaps
section SourceQuadEntropyAffine
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {K u e hi lo p q a b F:Nat}
private theorem shift_test {e hi t:Nat} (he:hi=e+t) :
    (2^(p+q*e)≤(K+t).choose K ^ F * 2^(a+b*e)) ↔
    (2^(p+q*hi)*2^(b*t)≤(K+t).choose K ^ F * (2^(a+b*hi)*2^(q*t))):=by
  apply Iff.trans (Nat.mul_le_mul_right_iff
    (show 0 < 2^(q*t+b*t) by positivity)).symm
  rw [mul_assoc _ (2^(a+b*e)),← pow_add,← pow_add,← pow_add,← pow_add]
  rw [he,show p+q*(e+t)+b*t=p+q*e+(q*t+b*t) by ring,
    show a+b*(e+t)+q*t=a+b*e+(q*t+b*t) by ring]
theorem choose_interval (hl:lo≤e) (he:e≤hi)
    (h0:p+q*hi≤a+b*hi)
    (h1:2^(p+q*lo)≤(K+(hi-lo)).choose K ^ F * 2^(a+b*lo)) :
    2^(p+q*e)≤(K+(hi-e)).choose K ^ F * 2^(a+b*e):=by
  have h:2^(p+q*hi)≤(K+0).choose K ^ F * 2^(a+b*hi):=by
    simpa using Nat.pow_le_pow_right (by decide:0 < 2) h0
  apply (shift_test (by lia:hi=e+(hi-e))).mpr
  exact shifted (by positivity) (by lia:hi-e≤hi-lo)
    ((shift_test (by lia:hi=hi+0)).mp h)
    ((shift_test (by lia:hi=lo+(hi-lo))).mp h1) (by decide)
variable {W:RowData} {g:Logs} {G J y w:Nat}
theorem fullBasis.label
    (h:fullBasis g W G y u=true) (hu:u≤W.rmax)
    (he:W.rmax-u≤e) (hk:e+W.K≤W.rmax)
    (hw:w*(W.rmax-e).choose W.K≤y.choose W.K) :
    Label g.Q W.d G (64*W.K) e w:=by
  simp only [fullBasis,decide_eq_true_eq] at h
  obtain ⟨hku,hky,hl,hr⟩:=h
  have hc:=g.choose_lower hku
  have he':=Nat.pow_le_pow_left hc W.d
  rw [← pow_mul 2,← pow_mul _ g.Q] at he'
  have hstep:=choose_interval (K:=W.K) (F:=g.Q*W.d) he (by lia:e≤W.rmax-W.K) hl
    (by
      rw [show W.K+(W.rmax-W.K-(W.rmax-u))=u by lia]
      refine le_trans ?_ (Nat.mul_le_mul_right _ he')
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hr)
  rw [show W.K+(W.rmax-W.K-e)=W.rmax-e by lia] at hstep
  have hw':=Nat.pow_le_pow_left ((Nat.pow_le_pow_left hw g.Q).trans (g.choose_upper hky)) W.d
  rw [← pow_mul _ g.Q,mul_pow _ _ (g.Q*W.d),← pow_mul 2] at hw'
  have hd:=Nat.pow_le_pow_left (Nat.pow_le_pow_left (g.upper W.d) W.d) e
  rw [← pow_mul W.d,← pow_mul 2,← pow_mul 2,pow_right_comm W.d] at hd
  have he'':2^(g.lo (max 1 (W.rmax-u))*W.d*e)≤(e^e)^(g.Q*W.d):=by
    rcases Nat.eq_zero_or_pos e with rfl|hp
    · simp
    have hv:=(g.lower (max 1 (W.rmax-u)) (by lia)).trans
      (Nat.pow_le_pow_left (by lia:max 1 (W.rmax-u)≤e) g.Q)
    rw [pow_mul 2,pow_mul 2,pow_right_comm e e,pow_mul e]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hv W.d) e
  unfold Label
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos
    (Nat.choose_pos (by lia:W.K≤W.rmax-e)) (n:=g.Q*W.d))
  calc
    _=(w^(g.Q*W.d) * ((W.rmax-e).choose W.K)^(g.Q*W.d)) *
        (2^(G*W.d) * (W.d^e)^(g.Q*W.d)):=by rw [← mul_assoc,mul_comm _ (w^_)]
    _≤_:=Nat.mul_le_mul hw' (Nat.mul_le_mul_left _ hd)
    _≤_:=by
      rw [← pow_add,← pow_add,← add_assoc]
      refine hstep.trans ?_
      apply Nat.mul_le_mul_left
      rw [add_mul G,← add_assoc,pow_add _ _ (g.lo _ * W.d * e),mul_comm]
      exact Nat.mul_le_mul_right _ he''
variable {P:Shape} {z:Nat × Nat × Nat} {s:Nat} {prior:Nat→Nat→Nat→Prop}
def Offers (P:Shape) (prior:Nat→Nat→Nat→Prop) (W:RowData)
    (s J e w:Nat) :=
  (w*(W.rmax-e).choose W.K≤J.choose W.K) ∧
  ∀ r ℓ m U,ℓ≤r→ℓ≤W.K→ r+e≤W.rmax→prior (s+ℓ) m U →
    J-ℓ+U < (m+1)*(r+P.δ-ℓ)→w*r.choose ℓ≤J.choose ℓ*m
private theorem cut_gt (P:Shape) (y:Nat) (z:Nat × Nat × Nat) :
    y-z.1+z.2.2 < (z.2.1+1)*(cut P y z+P.δ-z.1):=by
  have h:z.1+1+(y-z.1+z.2.2)/(z.2.1+1)-P.δ≤cut P y z:=le_max_right _ _
  exact (Nat.lt_mul_div_succ _ (by lia:0 < z.2.1+1)).trans_le
    (Nat.mul_le_mul_left _ (by lia))
private theorem nested.label (hz:nested P g W G y u z=true)
    (he:W.rmax-u≤e) (hj:J≤y)
    (hw:Offers P prior W s J e w) (hp:prior (s+z.1) z.2.1 z.2.2)
    (hk:cut P y z+e≤W.rmax)
    (hg:W.d^(g.Q*W.d)≤2^G) :
    Label g.Q W.d G (64*W.K) e w:=by
  simp only [nested,decide_eq_true_eq] at hz
  obtain ⟨_,hℓ,hy,_,hl,h⟩:=hz
  have hr:z.1≤cut P y z:=le_max_left _ _
  have hbound:=hw.2 _ _ _ _ hr hℓ hk hp (lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.sub_le_sub_right hj _) _) (cut_gt P y z))
  have hh:=hbound.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hj))
  have hw':=Nat.pow_le_pow_left hh g.Q
  rw [mul_pow,mul_pow] at hw'
  have hprice:=le_trans (Nat.mul_le_mul_left (w^g.Q) (g.choose_lower hr))
    (hw'.trans (Nat.mul_le_mul (g.choose_upper hy) (g.upper z.2.1)))
  rw [← pow_add] at hprice
  have hg':=Need.of_logs (g.upper W.d) (g.lower (W.rmax-u)) h
  apply (hg'.mono hg he).label
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(g.chooseLo (cut P y z) z.1) by positivity)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ hprice).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold Logs.chooseLo at *; lia)
theorem splits.label {zs:Parts} (h:splits P g W G y u zs=true)
    (hu:u≤W.rmax) (he:W.rmax-u≤e) (hk:e+W.K≤W.rmax)
    (hj:J≤y) (hw:Offers P prior W s J e w)
    (hp : ∀ z∈zs,prior (s+z.1) z.2.1 z.2.2)
    (hg:W.d^(g.Q*W.d)≤2^G) :
    Label g.Q W.d G (64*W.K) e w:=by
  induction zs generalizing u with
  | nil =>
    exact fullBasis.label (by simpa [splits] using h) hu he hk
      (hw.1.trans (Nat.choose_le_choose _ hj))
  | cons z zs ih =>
    rw [splits,Bool.and_eq_true] at h
    by_cases hz:cut P y z+e≤W.rmax
    · exact nested.label h.1 he hj hw (hp z (by simp)) hz hg
    have hcut:cut P y z≤u:=(of_decide_eq_true h.1).2.2.2.1
    exact ih h.2 (by lia) (by lia) (fun _ hx => hp _ (List.mem_cons_of_mem _ hx))
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyAffine
section SourceQuadEntropyReach
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
theorem ceil_le {a b c:Nat} (hb:0 < b):ceilRatio a b≤c↔a≤b*c:=by
  rw [ceilRatio,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb,Nat.succ_mul,mul_comm c b]
  lia
variable {P:Shape} {g:Logs} {L:Line} {W:RowData}
  {a b G J e:Nat} {prior:Nat→Nat→Nat→Prop}
structure Ready (P:Shape) (g:Logs) (L:Line) (W:RowData)
    (prior:Nat→Nat→Nat→Prop):Prop where
  small:SmallBound L P.k P.defect prior
  dim:L.s≤P.k
  dim_eq:W.K=P.k-L.s
  defect:P.δ < L.D
  d_eq:W.d=W.rmax+P.eps L.s
  r_eq:W.rmax=L.D-P.δ
  den:W.slopeDen=if P.eps L.s=0 then 100 else 100+P.gamma
  bound:100*(W.K+P.eps L.s)≤W.slopeDen*W.K
namespace Ready
theorem positive (h:Ready P g L W prior):0 < W.d:=by
  rw [h.d_eq,h.r_eq]
  have:=h.defect
  lia
theorem width (h:Ready P g L W prior):W.d≤L.D:=by
  have:P.eps L.s≤P.δ:=Nat.sub_le _ _
  rw [h.d_eq,h.r_eq]
  have:=h.defect
  lia
theorem den_pos (h:Ready P g L W prior):0 < W.slopeDen:=by
  rw [h.den]
  split <;> lia
private theorem rank_span (h:Ready P g L W prior) (he:e≤W.d)
    (ℓ:Nat) (hℓ:ℓ=ceilRatio (100*(W.d-e)) W.slopeDen)
    (u:Nat) (hu:u < ℓ):P.defect (L.s+u)+ℓ≤L.D-e:=by
  have hu':u≤ℓ-1:=by lia
  have hm:W.slopeDen*(ℓ-1) < 100*(W.d-e):=lt_of_not_ge fun hg =>
    (by lia : ¬ℓ≤ℓ-1) (by rw [hℓ] at *; exact (ceil_le h.den_pos).mpr hg)
  have hd:=h.defect
  rw [h.den] at hm
  have heq:=h.d_eq
  have hr:=h.r_eq
  split at hm
  · have:P.defect (L.s+u)≤P.δ:=min_le_left _ _
    lia
  next hp =>
    have hx:=Nat.mul_le_mul_left P.gamma hu'
    rw [add_mul] at hm
    have hb:P.defect (L.s+u)≤P.start+(P.gamma*L.s+P.gamma*u)/100:=by
      rw [← mul_add]; exact min_le_right _ _
    unfold Shape.eps at hp heq
    lia
theorem offers (h:Ready P g L W prior)
    (hl:L.m*L.D≤L.U+J) (hu:J≤L.cap (L.m+1)) (he:e≤J)
    (hk:e+W.K≤W.rmax):Offers P prior W L.s J e (L.bound J e):=by
  have hd:=h.defect
  have hr:=h.r_eq
  have hK:=h.dim_eq
  have hs:=h.dim
  have hx (r ℓ:Nat) (ha:r+e≤W.rmax) (u:Nat) (_:u < ℓ) :
      P.defect (L.s+u)+r≤L.D-e:=by
    have:P.defect (L.s+u)≤P.δ:=min_le_left _ _
    lia
  constructor
  · have hle:W.K≤W.rmax-e:=by lia
    have hb:=(h.small J e hl hu he _ _ hle (by lia) (hx _ _ (by lia))).1
    rw [← hK,Nat.sub_self,pow_zero,mul_one] at hb
    exact (Nat.le_div_iff_mul_le (Nat.choose_pos hle)).mp hb
  intro r ℓ m U hℓ hk' hr' hp hj
  have hb:=(h.small J e hl hu he r ℓ hℓ (by lia) (hx _ _ hr')).2 m U hp
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos hℓ)).mp
  exact hb (hj.trans_le (Nat.mul_le_mul_left _ (by lia)))
theorem rank_label (h:Ready P g L W prior)
    (hl:L.m*L.D≤L.U+J) (hu:J≤L.cap (L.m+1)) (he:e≤J)
    (hk:W.rmax≤e+W.K) (hh:P.h≤64) (hj:J≤2^P.h)
    (hg:(1000*G+1443*g.Q*W.d)*W.slopeDen≤g.Q*(64-P.h)*W.d*100000) :
    Label g.Q W.d G (64*W.K) e (L.bound J e):=by
  have hK:=h.dim_eq
  have hs:=h.dim
  by_cases hed:e≤W.d
  · let ℓ:=ceilRatio (100*(W.d-e)) W.slopeDen
    have hd:=h.d_eq
    have hℓ:ℓ≤W.K:=(ceil_le h.den_pos).mpr (le_trans (by lia) h.bound)
    have hm:=(h.small J e hl hu he ℓ ℓ le_rfl (by lia) (h.rank_span hed ℓ rfl)).1
    rw [← hK] at hm
    exact label_of_rank hed hℓ ((ceil_le h.den_pos).mp (le_refl ℓ)) hg
      (hm.trans (rank_price hh hj hℓ))
  have hm:=(h.small J e hl hu he 0 0 le_rfl (by lia) (by simp)).1
  apply label_large (le_of_not_ge hed)
  rw [hK,pow_mul]
  simpa using hm
end Ready
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyReach
