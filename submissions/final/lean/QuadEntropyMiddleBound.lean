import QuadEntropyReach
section SourceQuadEntropyEnd
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {P:Shape} {g:Logs} {L:Line} {W:RowData}
  {a b G J e x y u m B t cap:Nat} {prior:Nat→Nat→Nat→Prop}
private theorem endpoint (hm:W.labels=m+1)
    (hj:2*J < W.labels*W.d) (hg:required g W x B t J≤G) :
    rowCheck g.Q W.d G m W.Y B W.f t x W.l J:=by
  refine endpoint_of_log (g.upper (2*J)) ?_
  have ht:=(ceil_le (Nat.sub_pos_of_lt hj)).mp hg
  rw [Nat.sub_le_iff_le_add,Nat.sub_mul,hm] at ht
  rw [add_comm ((m+1)*W.d*G-2*J*G)] at ht
  have hlt:=Nat.mul_le_mul_right G hj.le
  rw [hm] at hlt
  have hle:=Nat.sub_add_cancel hlt
  let A:=g.hi (2*J)*(2*J)*W.d+W.d*(W.Y+B+t*x)
  let C:=W.d*W.f*x+W.d*(t+2*W.l)*J
  calc
    _=A + 2*J*G:=by unfold A; ring
    _≤C+((m+1)*W.d*G-2*J*G)+2*J*G:=Nat.add_le_add_right ht _
    _=_:=by rw [add_assoc,hle]; unfold C; ring
private theorem cover {I:Intervals} (h:intervals P g W cap x I=true)
    (hj:x≤J) (hu:J≤cap) :
    ∃ l z,z∈I∧x≤l∧l≤J∧J≤z.1∧z.1≤cap ∧
      interval P g W l z.1 z.2=true:=by
  induction I generalizing x with
  | nil => simp [intervals] at h; lia
  | cons z zs ih =>
    simp only [intervals,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hJ:J≤z.1
    · exact ⟨x,z,by simp,le_rfl,hj,hJ,h.1.1,h.1.2⟩
    obtain ⟨l,t,ht,hl,hj',ht',he⟩:=ih h.2 (by lia)
    have hi:=h.1.2
    simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at hi
    have hz:=hi.1.2.1
    exact ⟨l,t,List.mem_cons_of_mem _ ht,by lia,hj',ht',he⟩
def admissible (P:Shape) (g:Logs) (W:RowData) (x y G:Nat) :=
  0 < x∧x≤y∧y≤W.N∧2*y < W.labels*W.d ∧
    g.hi (W.N-x)≤W.f+g.lo x ∧
    (1000*G+1443*g.Q*W.d)*W.slopeDen≤g.Q*(64-P.h)*W.d*100000
def plateau (g:Logs) (W:RowData) (x y:Nat) :=
  let B:=g.bup W.N x
  let t:=W.f+g.lo x-g.hi (W.N-x)
  max (required g W x B t x) (required g W x B t y)
def Standard (P:Shape) (g:Logs) (G:Nat)
    (r:Segment L (2^P.h) a b) :=
  r.Q=g.Q∧r.C=64*(P.k-L.s)∧r.G=G ∧
  r.Y=((P.h+1)*(L.m+1)+197+64*(P.k-L.s)*L.m)*g.Q+g.bup (2^P.h) L.s
theorem segment_from_gain
    (hP:P.ok g a b)
    (hW:Ready P g L (rowData P g L.s L.m L.D) prior)
    (hs:L.s≤2^P.h)
    (hf:g.hi ((L.m+1)*L.m)≤P.rate + g.Q)
    (hl:L.m*L.D-L.U≤x) (hu:y≤L.cap (L.m+1))
    (hr:admissible P g (rowData P g L.s L.m L.D) x y G)
    (hG:plateau g (rowData P g L.s L.m L.D) x y≤G)
    (hlabels:let W:=rowData P g L.s L.m L.D
      ∀ j e,j≤y→e+W.K≤W.rmax→Offers P prior W L.s j e (L.bound j e) →
        Label g.Q W.d G (64*W.K) e (L.bound j e)) :
    ∃ r:Segment L (2^P.h) (a*L.m) (b*(L.m+1)),r.x=x∧r.y=y ∧
      Standard P g G r:=by
  let W:=rowData P g L.s L.m L.D
  let t:=W.f+g.lo x-g.hi (W.N-x)
  let B:=g.bup W.N x
  change admissible P g W x y G at hr
  obtain ⟨hx,hxy,hy,hden,hsm,hg⟩:=hr
  refine ⟨⟨x,y,g.Q,W.d,G,64*W.K,W.Y,B,W.f,t,W.l,g.pos,hW.positive,hW.width,
    ?_,g.choose_upper (hxy.trans hy),?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have hn:2^P.h+1≤2^(P.h+1):=by
      rw [pow_succ]; have h2:0 < 2^P.h:=by positivity
      lia
    exact target_of_log hn (g.choose_upper hs) le_rfl
  · exact compare_logs (g.upper (W.N-x)) (g.lower x hx) (by dsimp [t]; lia)
  · refine sharper_rate hW.positive hP.2 ?_
    change (P.rate+g.Q-g.hi ((L.m+1)*L.m)) + _≤_
    lia
  · exact endpoint (W:=W) (g:=g) rfl (by lia)
      ((le_max_left _ _).trans hG)
  · exact endpoint (W:=W) (g:=g) rfl hden
      ((le_max_right _ _).trans hG)
  intro j hj hj' e he
  have hlj:L.m*L.D≤L.U+j:=by lia
  have huj:=hj'.trans hu
  by_cases hk:W.rmax≤e+W.K
  · exact hW.rank_label hlj huj he hk hP.1 ((hj'.trans hy).trans (Nat.sub_le _ _)) hg
  have ht:e+W.K≤W.rmax:=by lia
  exact hlabels j e hj' ht (hW.offers hlj huj he ht)
theorem make_segment {zs:Parts}
    (hP:P.ok g a b)
    (hW:Ready P g L (rowData P g L.s L.m L.D) prior)
    (hs:L.s≤2^P.h)
    (hf:g.hi ((L.m+1)*L.m)≤P.rate + g.Q)
    (hl:L.m*L.D-L.U≤x) (hu:y≤L.cap (L.m+1))
    (hr:interval P g (rowData P g L.s L.m L.D) x y zs=true)
    (hp : ∀ z∈zs,prior (L.s+z.1) z.2.1 z.2.2) :
    ∃ r:Segment L (2^P.h) (a*L.m) (b*(L.m+1)),r.x=x∧r.y=y ∧
      Standard P g (gain g (rowData P g L.s L.m L.D) x y) r:=by
  let W:=rowData P g L.s L.m L.D
  let G:=gain g W x y
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at hr
  apply segment_from_gain hP hW hs hf hl hu (G:=G) hr.1 (le_max_right _ _)
  intro _ j e hj ht hw
  have hh:W.d^(g.Q*W.d)≤2^G:=by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left (g.upper _) _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  exact splits.label hr.2 le_rfl (by rw [Nat.sub_self]; exact Nat.zero_le _) ht hj hw hp hh
theorem budget_of_intervals {I:Intervals}
    (hP:P.ok g a b) (hb:SmallBound L P.k P.defect prior)
    (hp:Uses prior L.s I)
    (h:fits P g L.s L.m L.U L.D (L.cap (L.m+1)) I=true) :
    Budget L (2^P.h) a b:=by
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with hi|⟨⟨hs,hk,hd,hf,hw⟩,hi⟩
  · exact budget_of_inactive hi
  have hW:Ready P g L (rowData P g L.s L.m L.D) prior :=
    ⟨hb,hk,rfl,hd,rfl,rfl,rfl,hw⟩
  apply budget_of_sharp_segments
  intro J hl hu
  obtain ⟨l,z,hz,hx,hj,hj',hy,hr⟩:=cover hi (by lia:L.m*L.D-L.U≤J) hu
  obtain ⟨r,rfl,he,_⟩:=make_segment hP hW hs hf hx hy hr (hp z hz)
  exact ⟨r,hj,hj'.trans_eq he.symm⟩
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyEnd
section SourceQuadEntropySharing
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
def broaden (L:Line) (M U cap:Nat):Line :=
  { L with m:=M,U:=U,cap:=fun _ => cap }
def checkedGains (g:Logs) (W:RowData):Nat→Intervals→Bool
  | _,[] => true
  | x,z::zs => decide (gain g W x z.1≤(64*W.K)*g.Q) &&
    checkedGains g W (z.1+1) zs
def shared_fits (P:Shape) (g:Logs) (s m U D cap:Nat) (I:Intervals):Bool :=
  fits P g s m U D cap I && checkedGains g (rowData P g s m D) (m*D-U) I
variable {M U cap m Q d G Y f l t b B J x z:Nat}
private theorem restrict_row (hm:m≤M) (hg:G≤t*Q)
    (hr:rowCheck Q d G M (t*M*Q+b) B f z x l J) :
    rowCheck Q d G m (t*m*Q+b) B f z x l J:=by
  unfold rowCheck check at *
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < 2^(d*(t*Q)*(M-m)) by positivity)
  rw [mul_assoc,← pow_add,← pow_add]
  have hh:m+(M-m)=M:=Nat.add_sub_of_le hm
  refine le_trans (le_of_eq ?_) (hr.trans ?_)
  · congr 2
    conv_rhs => rw [← hh]
    ring
  apply Nat.pow_le_pow_right (by decide)
  have h:=Nat.mul_le_mul_right (d*(M-m)) hg
  conv_lhs => rw [← hh]
  nlinarith
private theorem restrict_pair {a c:Nat} (hm:m≤M)
    (hp:(a*M)^Q * 2^f≤(b*(M+1)*2)^Q * c) :
    (a*m)^Q * 2^f≤(b*(m+1)*2)^Q * c:=by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (M+1)^Q by positivity)
  rw [mul_right_comm,mul_right_comm _ c,← mul_pow,← mul_pow]
  have h:a*m*(M+1)≤a*M*(m+1):=by nlinarith
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h Q)).trans ?_
  rw [mul_pow (a*M),mul_right_comm]
  refine (Nat.mul_le_mul_right _ hp).trans_eq ?_
  rw [mul_right_comm,← mul_pow]
  congr 2
  ring
variable {P:Shape} {g:Logs} {L:Line} {a:Nat} {W:RowData}
  {prior:Nat→Nat→Nat→Prop} {I:Intervals}
theorem restrict_segment (r:Segment (broaden L M U cap) (2^P.h) (a*M) (b*(M+1)))
    (hr:Standard P g G r) (hg:G≤64*(P.k-L.s)*g.Q)
    (hm:L.m≤M) (hs:L.s≤2^P.h) :
    ∃ r':Segment L (2^P.h) (a*L.m) (b*(L.m+1)),r'.x=r.x∧r'.y=r.y:=by
  let Y:=fun m => ((P.h+1)*(m+1)+197+64*(P.k-L.s)*m)*g.Q+g.bup (2^P.h) L.s
  let t:=P.h+1+64*(P.k-L.s)
  have ht:r.G≤t*r.Q:=by
    rw [hr.1,hr.2.2.1]
    exact hg.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hY (m:Nat):Y m=t*m*r.Q + ((P.h+1+197)*g.Q+g.bup (2^P.h) L.s):=by
    rw [hr.1]; unfold Y t; ring
  have he:r.Y=Y M:=hr.2.2.2
  have hrow (j:Nat) (h:rowCheck r.Q r.d r.G M r.Y r.B r.f r.slope r.x r.l j) :
      rowCheck r.Q r.d r.G L.m (Y L.m) r.B r.f r.slope r.x r.l j:=by
    rw [he,hY] at h
    rw [hY]
    exact restrict_row hm ht h
  refine ⟨⟨r.x,r.y,r.Q,r.d,r.G,r.C,Y L.m,r.B,r.f,r.slope,r.l,r.scale,r.width,r.first,
    ?_,r.choose,r.tangent,restrict_pair hm r.pair,hrow _ r.left,hrow _ r.right,r.labels⟩,rfl,rfl⟩
  rw [hr.1,hr.2.1]
  have hn:2^P.h+1≤2^(P.h+1):=by
    rw [pow_succ]
    have h:0 < 2^P.h:=by positivity
    lia
  exact target_of_log hn (g.choose_upper hs) le_rfl
private theorem share_cover (h:intervals P g W cap x I=true)
    (hg:checkedGains g W x I=true) (hj:x≤J) (hu:J≤cap) :
    ∃ l z,z∈I∧x≤l∧l≤J∧J≤z.1∧z.1≤cap ∧
      interval P g W l z.1 z.2=true∧gain g W l z.1≤64*W.K*g.Q:=by
  induction I generalizing x with
  | nil => simp [intervals] at h; lia
  | cons z zs ih =>
    simp only [intervals,checkedGains,Bool.and_eq_true,decide_eq_true_eq] at h hg
    by_cases hJ:J≤z.1
    · exact ⟨x,z,by simp,le_rfl,hj,hJ,h.1.1,h.1.2,hg.1⟩
    obtain ⟨l,t,ht,hl,hj',ht',he⟩:=ih h.2 hg.2 (by lia)
    have hi:=h.1.2
    simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at hi
    have hz:=hi.1.2.1
    exact ⟨l,t,List.mem_cons_of_mem _ ht,by lia,hj',ht',he⟩
theorem budget_of_shared_intervals
    (hP:P.ok g a b) (hb:SmallBound (broaden L M U cap) P.k P.defect prior)
    (hp:Uses prior L.s I)
    (hm:L.m≤M) (hl:M*L.D-U≤L.m*L.D-L.U) (hu:L.cap (L.m+1)≤cap)
    (h:shared_fits P g L.s M U L.D cap I=true) :
    Budget L (2^P.h) a b:=by
  simp only [shared_fits,fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h,hg⟩:=h
  rcases h with hi|⟨⟨hs,hk,hd,hf,hw⟩,hi⟩
  · exact budget_of_inactive (by lia)
  have hW:Ready P g (broaden L M U cap) (rowData P g L.s M L.D) prior :=
    ⟨hb,hk,rfl,hd,rfl,rfl,rfl,hw⟩
  apply budget_of_sharp_segments
  intro J hj hcap
  obtain ⟨l,z,hz,hx,hj,hj',hy,hr,hG⟩:=share_cover hi hg
    (by lia:M*L.D-U≤J) (hcap.trans hu)
  obtain ⟨r,hrx,hry,hstd⟩:=make_segment hP hW hs hf hx hy hr (hp z hz)
  obtain ⟨r',he,he'⟩:=restrict_segment r hstd hG hm hs
  exact ⟨r',by rw [he,hrx]; exact hj,by rw [he',hry]; exact hj'⟩
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropySharing
section SourceQuadEntropyEdge
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {P:Shape} {g:Logs} {L:Line} {W:RowData}
  {a b G J e x y M U cap w:Nat} {prior:Nat→Nat→Nat→Prop}
def edge (g:Logs) (W:RowData) (G y:Nat):Bool :=
  let u:=W.rmax-4
  fullBasis g W G y u && decide (4≤W.rmax ∧
    g.bup y W.K * W.d + G*W.d + g.hi W.d * W.d * 4 ≤
      g.chooseLo u W.K * W.d + (64*W.K)*(g.Q*W.d))
theorem edge.label (h:edge g W G y=true)
    (hk:e+W.K≤W.rmax) (hw:w*(W.rmax-e).choose W.K≤y.choose W.K) :
    Label g.Q W.d G (64*W.K) e w:=by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,hu,hc⟩:=h
  by_cases he:4≤e
  · exact fullBasis.label hf (by lia) (by lia) hk hw
  simp only [fullBasis,decide_eq_true_eq] at hf
  obtain ⟨hle,hky,_⟩:=hf
  have hh:w*(W.rmax-4).choose W.K≤y.choose W.K :=
    le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by lia))) hw
  have hb:=(Nat.pow_le_pow_left hh g.Q).trans (g.choose_upper hky)
  rw [mul_pow] at hb
  have h1:=Nat.pow_le_pow_left
    (le_trans (Nat.mul_le_mul_left _ (g.choose_lower hle)) hb) W.d
  rw [mul_pow,← pow_mul,← pow_mul 2,← pow_mul 2] at h1
  have hd:=Nat.pow_le_pow_left (Nat.pow_le_pow_left (g.upper W.d) W.d) e
  rw [← pow_mul W.d,← pow_mul 2,← pow_mul 2,pow_right_comm W.d] at hd
  unfold Label
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.pow_self_pos))
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < 2^(g.chooseLo (W.rmax-4) W.K*W.d) by positivity)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ hd)).trans ?_
  rw [← pow_add,← pow_add,← pow_add,← add_assoc]
  apply Nat.pow_le_pow_right (by decide)
  have:=Nat.mul_le_mul_left (g.hi W.d * W.d) (by lia:e≤4)
  lia
def edgeInterval (P:Shape) (g:Logs) (W:RowData) (x y:Nat):Bool :=
  let G:=plateau g W x y
  decide (0 < x∧x≤y∧y≤W.N∧2*y < W.labels*W.d ∧
    g.hi (W.N-x)≤W.f+g.lo x ∧
    (1000*G+1443*g.Q*W.d)*W.slopeDen≤g.Q*(64-P.h)*W.d*100000∧G≤64*W.K*g.Q) &&
    edge g W G y
def edgeIntervals (P:Shape) (g:Logs) (W:RowData) (cap:Nat) :
    Nat→Intervals→Bool
  | x,[] => decide (cap < x)
  | x,z::zs => decide (z.1≤cap) && edgeInterval P g W x z.1 &&
    edgeIntervals P g W cap (z.1+1) zs
def edgeFits (P:Shape) (g:Logs) (s m U D cap:Nat) (I:Intervals):Bool :=
  let W:=rowData P g s m D
  decide (s≤2^P.h∧s≤P.k∧P.δ < D ∧
    g.hi ((m+1)*m)≤P.rate+g.Q∧100*(W.K+P.eps s)≤W.slopeDen*W.K) &&
    edgeIntervals P g W cap (m*D-U) I
private theorem edge_cover {I:Intervals} (h:edgeIntervals P g W cap x I=true)
    (hj:x≤J) (hu:J≤cap) :
    ∃ l y,x≤l∧l≤J∧J≤y∧y≤cap∧edgeInterval P g W l y=true:=by
  induction I generalizing x with
  | nil => simp [edgeIntervals] at h; lia
  | cons z zs ih =>
    simp only [edgeIntervals,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hJ:J≤z.1
    · exact ⟨x,z.1,le_rfl,hj,hJ,h.1.1,h.1.2⟩
    obtain ⟨l,y,hl,hj',ht',he⟩:=ih h.2 (by lia)
    have hi:=h.1.2
    simp only [edgeInterval,Bool.and_eq_true,decide_eq_true_eq] at hi
    have hz:=hi.1.2.1
    exact ⟨l,y,by lia,hj',ht',he⟩
theorem budget_of_edge {I:Intervals}
    (hP:P.ok g a b) (hb:SmallBound (broaden L M U cap) P.k P.defect prior)
    (hm:L.m≤M) (hl:M*L.D-U≤L.m*L.D-L.U) (hu:L.cap (L.m+1)≤cap)
    (h:edgeFits P g L.s M U L.D cap I=true) :
    Budget L (2^P.h) a b:=by
  simp only [edgeFits,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hk,hd,hf,hw⟩,hi⟩:=h
  have hW:Ready P g (broaden L M U cap) (rowData P g L.s M L.D) prior :=
    ⟨hb,hk,rfl,hd,rfl,rfl,rfl,hw⟩
  apply budget_of_sharp_segments
  intro J hj hcap
  obtain ⟨x,y,hx,hj,hj',hy,hr⟩:=edge_cover hi
    (by lia:M*L.D-U≤J) (hcap.trans hu)
  simp only [edgeInterval,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨h0,hxy,hyn,hden,hsm,hg,hG⟩,he⟩:=hr
  have hs':=segment_from_gain hP hW hs hf hx hy
    ⟨h0,hxy,hyn,hden,hsm,hg⟩ le_rfl (by
      intro _ j e hJ hk hw
      exact edge.label he hk (hw.1.trans (Nat.choose_le_choose _ hJ)))
  obtain ⟨r,hrx,hry,hstd⟩:=hs'
  obtain ⟨r',he,he'⟩:=restrict_segment r hstd hG hm hs
  exact ⟨r',by rw [he,hrx]; exact hj,by rw [he',hry]; exact hj'⟩
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyEdge
section SourceQuadEntropyMiddleBound
namespace Quad.Tasks.Inner.Exposure.Middle
open Entropy PairReplay
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def P:Shape:=⟨21,4096,1076,33,8,16329032901⟩
theorem sampler_price:P.ok Terminal.logs (numerator 4096 20 8) (denominator 20) :=
  Terminal.price_of_hint (j:=4) (h:=43800509243)
    (by decide) rfl (by decide +kernel) (by decide)
def count:Nat:=78150
def short (i:Nat):=if i/4399≤13 then 3840-256*(i/4399) else 2176-128*(i/4399)
def labels (i:Nat):=i%4399+1
def index (s m:Nat):=(if 512≤s then (3840-s)/256 else (2176-s)/128)*4399+(m-1)
def aligned (t:Nat):=t%256=0∨t≤512∧t%128=0
instance (t:Nat):Decidable (aligned t):=by unfold aligned; infer_instance
variable (f:Nat→Nat)
def prev (i:Nat):=if labels i=1 then 0 else f (i-1)
def step (i:Nat):=f i + 1 - prev f i
def prior (s t m U:Nat) :=
  s < t∧t≤3840∧aligned t∧1≤m∧m≤4399∧f (index t m)=U
private theorem short_mono {i j:Nat} (h:i ≤ j) : short j ≤ short i := by
  have hd : i/4399 ≤ j/4399 := Nat.div_le_div_right h
  unfold short
  split_ifs with hj hi
  · exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 256 hd) _
  · exact False.elim (hi (hd.trans hj))
  · have hj' : 14 ≤ j/4399 := Nat.lt_of_not_ge hj
    exact (Nat.sub_le_sub_left (Nat.mul_le_mul_left 128 hj') 2176).trans
      ((by decide : 2176-128*14 ≤ 3840-256*13).trans
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left 256 (by assumption)) _))
  · exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 128 hd) _
theorem prior_index {i t m U:Nat} (hp:prior f (short i) t m U) :
    index t m < i∧short (index t m)=t∧labels (index t m)=m:=by
  obtain ⟨ht,hu,ha,hm,hm',_⟩:=hp
  have hm0 : m-1 < 4399 := (Nat.sub_lt hm (by decide : 0 < 1)).trans_le hm'
  have he : short (index t m)=t := by
    unfold short index
    rw [Nat.mul_comm _ 4399, Nat.mul_add_div (by decide : 0 < 4399),
      Nat.div_eq_of_lt hm0,Nat.add_zero]
    unfold aligned at ha
    by_cases h:512≤t
    · have hq : (3840-t)/256 ≤ 13 := Nat.div_le_div_right (Nat.sub_le_sub_left h 3840)
      have hd : 256 ∣ t := by
        rcases ha with ha|ha
        · exact Nat.dvd_of_mod_eq_zero ha
        rw [Nat.le_antisymm ha.1 h]
        decide
      rw [ite_eq_left h, ite_eq_left hq, Nat.mul_div_cancel' (Nat.dvd_sub (by decide : 256 ∣ 3840) hd),
        Nat.sub_sub_self hu]
    · have h' : t≤512 := Nat.le_of_not_ge h
      have hq : 13 < (2176-t)/128 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
        have h0 : 128 ∣ t := ha.elim
          (fun a => dvd_trans (by decide : 128 ∣ 256) (Nat.dvd_of_mod_eq_zero a))
          (fun a => Nat.dvd_of_mod_eq_zero a.2)
        omega
      have hd : 128 ∣ t := ha.elim
        (fun a => dvd_trans (by decide : 128 ∣ 256) (Nat.dvd_of_mod_eq_zero a))
        (fun a => Nat.dvd_of_mod_eq_zero a.2)
      rw [ite_eq_right h, ite_eq_right hq.not_ge, Nat.mul_div_cancel' (Nat.dvd_sub (by decide : 128 ∣ 2176) hd),
        Nat.sub_sub_self (h'.trans (by decide))]
  refine ⟨Nat.lt_of_not_ge (fun h => ht.not_ge (he ▸ short_mono h)),he,?_⟩
  unfold labels index
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hm0,Nat.sub_add_cancel hm]
def allows (s D J e w:Nat) :=
  ∃ R ℓ:Nat,ℓ≤R∧s+ℓ≤4096 ∧
  (∀ u < ℓ,P.defect (s+u)+R≤D-e) ∧
  (J.choose ℓ * (2^64)^(4096-s-ℓ) / R.choose ℓ≤w ∨
   ∃ m U,prior f s (s+ℓ) m U∧J-ℓ+U < (m+1)*(D-e-ℓ)∧J.choose ℓ*m/R.choose ℓ≤w)
theorem feasible (i J e:Nat) :
    ∃ w,allows f (short i) (step f i) J e w:=by
  exact ⟨_,0,0,le_rfl,by unfold short; split <;> lia,by intro u hu; lia,.inl le_rfl⟩
noncomputable def line (i:Fin count):Line where
  s:=short i.val
  m:=labels i.val
  U:=prev f i.val
  D:=step f i.val
  cap:=limit (short i.val)
  bound J e:=Nat.find (feasible f i.val J e)
theorem line_small (i:Fin count) (M U c:Nat) :
    SmallBound (broaden (line f i) M U c) 4096 P.defect (prior f (short i.val)):=by
  intro J e _ _ _ R ℓ hR hk hd
  constructor
  · exact Nat.find_min' (feasible f i.val J e) ⟨R,ℓ,hR,hk,hd,.inl le_rfl⟩
  intro m U hp hh
  exact Nat.find_min' (feasible f i.val J e) ⟨R,ℓ,hR,hk,hd,.inr ⟨m,U,hp,hh,le_rfl⟩⟩
variable (hm : ∀ i:Fin count,prev f i.val≤f i.val)
include hm in
theorem line_total (i:Fin count):(line f i).total=f i.val:=by
  change prev f i.val + step f i.val - 1=_
  have:=hm i
  unfold step
  lia
include hm in
theorem line_prices (i:Fin count):Prices (line f) P.defect 4096 i:=by
  intro J e _ _ _
  obtain ⟨R,ℓ,hR,hk,hd,hw⟩:=Nat.find_spec (feasible f i.val J e)
  refine ⟨R,ℓ,hR,hk,hd,?_⟩
  rcases hw with hw | ⟨m,U,hp,hh,hw⟩
  · exact .inl hw
  obtain ⟨hj,hs,he⟩:=prior_index f hp
  let j:Fin count:=⟨_,hj.trans i.isLt⟩
  have hu:(line f j).total=U:=(line_total f hm j).trans hp.2.2.2.2.2
  have hl:(line f j).m=m:=he
  refine .inr ⟨j,hj,hs,?_,?_⟩
  · rw [hu,hl]
    exact hh
  rw [hl]
  exact hw
include hm in
theorem line_previous (i:Fin count) :
    (line f i).m=1 ∨
    ∃ j < i,(line f j).s=(line f i).s∧(line f j).m + 1=(line f i).m ∧
      (line f j).total≤(line f i).U:=by
  by_cases hi:labels i.val=1
  · exact .inl hi
  have h:i.val-1 < i.val:=by unfold labels at hi; lia
  let j:Fin count:=⟨_,h.trans i.isLt⟩
  refine .inr ⟨j,h,?_,?_,?_⟩
  · change short (i.val-1)=short i.val
    unfold labels at hi
    unfold short
    split_ifs <;> lia
  · change labels (i.val-1)+1=labels i.val
    unfold labels at *
    lia
  rw [line_total f hm]
  exact le_of_eq (by change f (i.val-1)=prev f i.val; simp [prev,hi])
theorem cost:21944 + ∑ i,(line f i).charge≤101084:=by
  have hh : ∑ i,(line f i).charge ≤ ∑ _:Fin count,1:=by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold Line.charge
    split <;> decide
  refine (Nat.add_le_add_left hh 21944).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  decide
include hm in
theorem middle_of_budgets (ht:f 78149≤41366763)
    (hb : ∀ i,Budget (line f i) (2^21) (numerator 4096 20 8) (denominator 20)) :
    MiddleReplay:=by
  let T:MiddleTable:={
    len:=count,line:=line f,defect:=P.defect,base:=21944
    positive:=by intro i; change 0 < step f i.val; have:=hm i; unfold step; lia
    previous:=line_previous f hm
    final:=by
      refine ⟨⟨78149,by decide⟩,rfl,rfl,?_⟩
      rw [line_total f hm]
      exact ht
    prices:=line_prices f hm
    budget:=hb
    cost:=cost f }
  let Q:PairTable T 1076:={
    len:=17848,test:=middleTest,prices:=middle_test_price,budget:=le_rfl
    distance:=⟨0,middle_first.1,middle_first.2.1,middle_first.2.2.trans_lt (by decide)⟩
    covers:=fun i u _ _ => limit_covers (short i.val) u }
  exact ⟨T,⟨Q⟩,fun _ _ => le_rfl⟩
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleBound
