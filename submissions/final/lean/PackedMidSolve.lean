import PackedMidRows
section SourceFrontCheckForwardScale
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {a b y:Nat}
def loadForward:XIR := .seq Last.z99.ir Last.z100.ir
def rowKeeper (j:Nat):=8 < j∧j≠204∧j≠1131∧j≠1135 ∧
  j≠1139∧j≠1140∧j≠1141∧j≠1142
private theorem high_ne {j i:Nat} (h:65536≤j) (hi:i<65536:=by decide) : j≠i:=
  Nat.ne_of_gt (hi.trans_le h)
private theorem high_row {j:Nat} (h:65536≤j):rowKeeper j:=
  ⟨Nat.lt_of_lt_of_le (by decide) h,high_ne h,high_ne h,high_ne h,
    high_ne h,high_ne h,high_ne h,high_ne h⟩
theorem loadForward_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord x) (hy:rd s.M 1131=toWord y)
    (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hl:65536≤y) (hu:y+i < 2^34) :
    let N:=(semXIR I loadForward s).M
    Inv N∧2^34≤N.size ∧
    rd N 1135=toWord (x+i+1)∧rd N 1140=toWord (y+i+1) ∧
    rd N 1139=rd s.M (y+i) ∧
    ∀ j,j≠1135→j≠1139→j≠1140→ rd N j=rd s.M j:=by
  have ho':rd s.M 1101=toWord 1:=ho
  refine ⟨inv_sem I (by simp +decide [loadForward,Last.z99,Last.z100,Last.z98,Last.z97,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj' hj''
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [loadForward,Last.z99,Last.z100,Last.z98,Last.z97,Op.ir,semXIR,runPrims_cons,
        runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ho',hx,hy,hi,plusWord,toNat_toWord]
theorem nextRow (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1131=toWord x) (hw:rd s.M 1103=toWord w) :
    let N:=(semXIR I Last.z36.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+w) ∧
    ∀ j,j≠1131→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z36,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,fun _ hj => rd_set_ne hj.symm⟩
  simp only [Last.z36,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,hx,hw,plusWord,
    rd_set_self (by lia:1131 < s.M.size)]
def span31:XIR := .loopK 204 1145 (toWord 31) (scaleCell 1135 1140)
attribute [local irreducible] semXIR
theorem step_shape (I:Array Word) (s:St) :
    semXIR I Last.z104.ir s =
      semXIR I Last.z36.ir (semXIR I span31 (semXIR I loadForward s)):=by
  simp only [Last.z104,Last.z103,Last.z102,Op.ir,semXIR_seq,loadForward]
  rfl
theorem scale_next (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1135=toWord a) (hq:rd s.M 1140=toWord b)
    (hc:rd s.M 1145=toWord n) (ho:rd s.M 1101=1)
    (hx:rd s.M 1131=toWord x) (hw:rd s.M 1103=toWord w)
    (hn:n≤31) (hl:65536≤a) (hsep:a+n≤b) (hu:b+n≤2^34) :
    let N:=(semXIR I Last.z36.ir (semXIR I span31 s)).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+w) ∧
    (∀ j < n,scalar (rd N (b+j))=scalar (rd s.M (b+j)) -
      scalar (rd s.M 1139) * scalar (rd s.M (a+j))) ∧
    ∀ j,rowKeeper j→(j < b∨b+n≤j)→ rd N j=rd s.M j:=by
  have h:=scaleSpan I hv hs (by unfold dstOK;decide) (by unfold dstOK;decide)
    (by decide) (by decide) (by decide) hp hq ho (by lia) (by lia) hu hl (Or.inl hsep)
    (c:=204) (by decide) (by decide) hc hn (by decide) (by decide) (by decide)
  obtain ⟨hv',hs',hp',hf⟩:=nextRow I h.valid h.size
    ((h.frame 1131 (by unfold guard;decide) (by lia)).trans hx)
    ((h.frame 1103 (by unfold guard;decide) (by lia)).trans hw)
  refine ⟨hv',hs',hp',?_,?_⟩
  · intro j hj
    exact (congrArg scalar (hf _ (by lia))).trans (h.updated _ hj)
  intro j hj he
  unfold rowKeeper at hj
  exact (hf _ (by lia)).trans (h.frame _ (by unfold guard;lia) he)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckForwardScale
section SourceFrontCheckForwardRow
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {e y:Nat}
attribute [local irreducible] semXIR scalar
theorem forwardRow (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord x) (hy:rd s.M 1131=toWord y)
    (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hc:rd s.M 1145=toWord (e-i-1)) (hw:rd s.M 1103=toWord w)
    (hn:e-i-1≤31) (hl:65536≤x) (hsep:x+w≤y) (hu:y+w≤2^34)
    (he:i < e) (he':e≤w) :
    let N:=(semXIR I Last.z104.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (y+w) ∧
    (∀ c,i < c→c < e→scalar (rd N (y+c))=scalar (rd s.M (y+c)) -
      scalar (rd s.M (y+i)) * scalar (rd s.M (x+c))) ∧
    ∀ j,rowKeeper j→(j≤y+i∨y+e≤j)→ rd N j=rd s.M j:=by
  obtain ⟨hvi,hsi,hp,hq,hval,hf⟩:=loadForward_run I hv hs hx hy hi ho (by lia) (by lia)
  obtain ⟨hv',hs',hptr,hg,hg'⟩:=scale_next I hvi hsi hp hq
    ((hf _ (by decide) (by decide) (by decide)).trans hc)
    ((hf _ (by decide) (by decide) (by decide)).trans ho)
    ((hf _ (by decide) (by decide) (by decide)).trans hy)
    ((hf _ (by decide) (by decide) (by decide)).trans hw) hn (by lia) (by lia) (by lia)
  rw [step_shape]
  refine ⟨hv',hs',hptr,?_,?_⟩
  · intro c hc' hec
    have h:=hg (c-i-1) (by lia)
    rw [show y+i+1+(c-i-1)=y+c by lia,show x+i+1+(c-i-1)=x+c by lia,
      hval,hf _ (by lia) (by lia) (by lia),hf _ (by lia) (by lia) (by lia)] at h
    exact h
  intro j hj hj'
  exact (hg' j hj (by lia)).trans (hf j (by unfold rowKeeper at hj;lia)
    (by unfold rowKeeper at hj;lia) (by unfold rowKeeper at hj;lia))
theorem row_bound (h:work+m*w≤2^34) (hp:p < m) :
    row w p+w≤2^34:=by
  have h':=Nat.mul_le_mul_right w hp
  rw [Nat.succ_mul] at h'
  unfold row;lia
theorem row_le (w p:Nat):65536≤row w p:=by unfold row work;lia
theorem row_next (w p:Nat):row w (p+1)=row w p+w:=by rw [row,row,Nat.succ_mul,add_assoc]
theorem sep_row (w:Nat) (h:i < j):row w i+w≤row w j:=by
  have h':=Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at h'
  unfold row;lia
theorem sep_cell (h:i≠j) (hc:p < w) :
    cell w i p < row w j∨row w j+w≤cell w i p:=skip_cell h hc
theorem cell_lo (w i p:Nat):65536≤cell w i p :=
  (row_le _ _).trans (Nat.le_add_right _ _)
theorem cell_end (hi:i < m) (hp:p < w):cell w i p < work + m*w:=by
  have:=sep_row w hi
  unfold cell;unfold row at *;lia
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckForwardRow
section SourceFrontCheckRect
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
structure Room (w r t c u v:Nat):Prop where
  below:t+32≤r
  left:t+32≤w
  right:c+v≤w
  sep:c+v≤t∨t+32≤c
  cap:row w (r+u)+w≤2^34
def apart (w r c u v p:Nat) :=
  ∀ i,r≤ i→i < r+u → ∀ j,c≤j→j < c+v→p≠cell w i j
def preserved (p:Nat) :=
  Desc.outside p∧p≠202∧p≠203∧(p < 1149∨1153 < p)
noncomputable def goal (M:Mem) (w t i j:Nat) :=
  buf M w i j - ∑ h∈Ico t (t+32),buf M w i h * buf M w h j
structure Effect (M N:Mem) (w r t c u v:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  hit : ∀ i,r≤ i→i < r+u → ∀ j,c≤j→j < c+v→buf N w i j=goal M w t i j
  frame : ∀ p,preserved p→apart w r c u v p→ rd N p=rd M p
theorem preserved_cell (w i j:Nat):preserved (cell w i j):=by
  have:=cell_lo w i j;unfold preserved Desc.outside;omega
theorem cell_inj (hj:j < w) (hv:v < w)
    (he:cell w i j=cell w u v):i=u∧j=v:=by
  by_cases h:i=u
  · subst u;unfold cell at he;lia
  have hh:=sep_cell h hj
  rw [he] at hh
  unfold cell at hh;lia
theorem Effect.unchanged (h:Effect M N w r t c u v) (hc:c+v≤w)
    {i j:Nat} (hj:j < w) (hp:i < r∨r+u≤ i∨j < c∨c+v≤j) :
    buf N w i j=buf M w i j:=by
  apply congrArg scalar
  apply h.frame _ (preserved_cell ..)
  intro l hl hl' k hk hk' he
  have:=cell_inj hj (by lia) he;lia
theorem Effect.target (h:Effect M N w r t c u v) (R:Room w r t c u v)
    (hj:j < w) (hp:i < r∨r+u≤ i∨j < c∨c+v≤j) :
    goal N w t i j=goal M w t i j:=by
  rw [goal,goal,h.unchanged R.right hj hp]
  congr 1;apply sum_congr rfl
  intro k hk
  rw [mem_Ico] at hk
  obtain ⟨hb,hl,hr,hs,_⟩:=R
  rw [h.unchanged hr (by lia:k < w) (by lia),h.unchanged hr hj (by lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRect
section SourceFrontCheckRectCompose
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
theorem Room.cut (h:Room w r t c u v)
    {r' c' u' v':Nat}
    (hr:r≤r') (hc:c≤c') (hu:r'+u'≤r+u) (hv:c'+v'≤c+v) :
    Room w r' t c' u' v':=by
  obtain ⟨hb,hl,hw,hs,hm⟩:=h
  refine ⟨by omega,hl,by omega,by omega,?_⟩
  have hp:=Nat.mul_le_mul_right w hu
  unfold row at hm ⊢;omega
theorem Effect.initial (h:Inv M) (hs:2^34≤M.size) (he:u=0∨v=0) :
    Effect M M w r t c u v:=by
  refine ⟨h,hs,?_,fun _ _ _ => rfl⟩
  intros;lia
theorem Effect.vertical (h:Effect M N w r t c u v) (h':Effect N P w (r+u) t c n v)
    (hr:Room w r t c (u+n) v):Effect M P w r t c (u+n) v:=by
  have hw:=hr.right
  refine ⟨h'.valid,h'.size,?_,?_⟩
  · intro i hi hi' j hj hj'
    by_cases a:i < r+u
    · rw [h'.unchanged hw (by lia) (by lia),h.hit _ hi a j hj hj']
    rw [h'.hit _ (by lia) (by lia) j hj hj',
      h.target (hr.cut le_rfl le_rfl (by lia) (by lia)) (by lia) (by lia)]
  intro p hp he
  exact (h'.frame _ hp (fun i hi hi' => he i (by lia) (by lia))).trans
    (h.frame _ hp (fun i hi hi' => he i hi (by lia)))
theorem Effect.horizontal (h:Effect M N w r t c u v) (h':Effect N P w r t (c+v) u n)
    (hr:Room w r t c u (v+n)):Effect M P w r t c u (v+n):=by
  have hw:=hr.right
  refine ⟨h'.valid,h'.size,?_,?_⟩
  · intro i hi hi' j hj hj'
    by_cases a:j < c+v
    · rw [h'.unchanged (by lia) (by lia) (by lia),h.hit _ hi hi' j hj a]
    rw [h'.hit _ hi hi' j (by lia) (by lia),
      h.target (hr.cut le_rfl le_rfl (by lia) (by lia)) (by lia) (by lia)]
  intro p hp he
  exact (h'.frame _ hp (fun i hi hi' j hj hj' => he i hi hi' j (by lia) (by lia))).trans
    (h.frame _ hp (fun i hi hi' j hj hj' => he i hi hi' j hj (by lia)))
theorem Effect.trans (h:Effect M N w r t c u v)
    (hv:Inv P) (hs:2^34≤P.size)
    (hf : ∀ i,preserved i→ rd P i=rd N i):Effect M P w r t c u v:=by
  refine ⟨hv,hs,?_,fun p hp he => (hf p hp).trans (h.frame _ hp he)⟩
  intro i hi hi' j hj hj'
  exact (congrArg scalar (hf _ (preserved_cell ..))).trans (h.hit i hi hi' j hj hj')
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectCompose
section SourceFrontCheckRectDesc
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
def desc (w r t c:Nat):Desc :=
  ⟨cell w r t,cell w t c,cell w r c,w,w,w⟩
theorem cell_add (w p c i j:Nat):cell w p c + i*w + j=cell w (p+i) (c+j):=by
  unfold cell row;rw [add_mul];lia
theorem addrX (w r t c i j:Nat) :
    (desc w r t c).addrX i j=cell w (r+i) (t+j):=cell_add ..
theorem addrY (w r t c i j:Nat) :
    (desc w r t c).addrY i j=cell w (r+i) (c+j):=cell_add ..
theorem addrB (w r t c i j:Nat) :
    (desc w r t c).addrB i j=cell w (t+i) (c+j):=cell_add ..
theorem Room.safe (h:Room w r t c 16 16) (hs:2^34≤M.size) :
    (desc w r t c).Safe M:=by
  obtain ⟨hb,hl,hr,hsep,hcap⟩:=h
  have hlo:=cell_lo w r t
  have hbo:=cell_lo w t c
  have hyo:=cell_lo w r c
  have hh:=Nat.mul_le_mul_right w hb
  have ht:row w (t+32)≤row w (r+16):=by
    unfold row;rw [add_mul r];lia
  refine ⟨hlo.trans' (by decide),hbo.trans' (by decide),hyo.trans' (by decide),?_,?_,?_,?_,?_,?_⟩
  · change cell w r t + 16*w + 32≤_
    rw [cell_add];unfold cell;lia
  · change cell w t c + 32*w + 16≤_
    rw [cell_add];unfold cell;lia
  · change cell w r c + 16*w + 16≤_
    rw [cell_add];unfold cell;lia
  · change cell w r c + 16*w + 16≤_
    rw [cell_add];unfold cell;lia
  · intro i hi j hj l hl k hk
    rw [addrX,addrY]
    intro he
    have:=cell_inj (by lia) (by lia) he
    lia
  · change 16≤w;lia
theorem target (M:Mem) (w r t c i j:Nat) :
    (desc w r t c).target M i j=goal M w t (r+i) (c+j):=by
  simp only [Desc.target,addrX,addrY,addrB,goal,buf]
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _),sum_Ico_eq_sub _ (Nat.le_add_right t 32),
    sum_range_add,add_sub_cancel_left]
theorem effect_desc (h:(desc w r t c).State M 16 N) (hs:2^34≤M.size) :
    Effect M N w r t c 16 16:=by
  refine ⟨h.valid,h.size.symm ▸ hs,?_,?_⟩
  · intro i hi hi' j hj hj'
    have hp:=h.done (i-r) (by lia) (j-c) (by lia)
    rw [addrY,target,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] at hp
    exact hp
  intro p hp he
  refine h.keep _ hp.1 (fun i hi j hj => ?_)
  rw [addrY]
  exact he _ (by lia) (by lia) _ (by lia) (by lia)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectDesc
section SourceFrontCheckRectSetup
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
structure Base (M:Mem) (w:Nat):Prop where
  valid:Inv M
  size:2^34≤M.size
  strideA:rd M 23=toWord w
  strideB:rd M 24=toWord w
  strideC:rd M 25=toWord w
  count:rd M 26=16
  down:rd M 1151=toWord (16*w)
  step:rd M 1105=16
def fixed (j:Nat):=(23≤j∧j≤26)∨j=1151∨j=1105
theorem Base.transfer (h:Base M w) (hv:Inv N) (hs:2^34≤N.size)
    (hf : ∀ j,fixed j→ rd N j=rd M j):Base N w where
  valid:=hv
  size:=hs
  strideA:=(hf _ (by unfold fixed;decide)).trans h.strideA
  strideB:=(hf _ (by unfold fixed;decide)).trans h.strideB
  strideC:=(hf _ (by unfold fixed;decide)).trans h.strideC
  count:=(hf _ (by unfold fixed;decide)).trans h.count
  down:=(hf _ (by unfold fixed;decide)).trans h.down
  step:=(hf _ (by unfold fixed;decide)).trans h.step
theorem setup (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1152=toWord (cell w r t)) (hy:rd s.M 1153=toWord (cell w r c))
    (hb:rd s.M 1149=toWord (cell w t c)) :
    let N:=(semXIR I Last.z116.ir s).M
    (desc w r t c).Start N∧2^34≤N.size ∧ ∀ j,Desc.outside j→ rd N j=rd s.M j:=by
  have hs:=h.size
  refine ⟨⟨inv_sem I (by simp +decide [Last.z116,Op.ir,WF]) h.valid,?_,?_,?_,?_,?_,?_,?_⟩,
    (size_sem ..).symm ▸ hs,?_⟩
  all_goals
    try intro j hj;unfold Desc.outside at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z116,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
        hx,hy,hb,h.strideA,h.strideB,h.strideC,h.count,desc,XOp.eval,BitVec.or_self]
  all_goals rfl
theorem bump (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1152=toWord (cell w r t)) (hy:rd s.M 1153=toWord (cell w r c))
    (hd:rd s.M 1151=toWord (16*w)) :
    let N:=(semXIR I Last.z118.ir s).M
    Inv N∧2^34≤N.size∧rd N 1152=toWord (cell w (r+16) t) ∧
      rd N 1153=toWord (cell w (r+16) c) ∧ ∀ j,j≠1152→j≠1153→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z118,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z118,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hx,hy,hd,plusWord]
  all_goals exact congrArg toWord (cell_add _ _ _ _ 0)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectSetup
section SourceFrontCheckRectStep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
theorem from_previous (h:Effect M N w r t c u v)
    (hf : ∀ i,preserved i→ rd M i=rd P i) :
    Effect P N w r t c u v:=by
  have he:buf M w=buf P w:=by
    funext i j
    exact congrArg scalar (hf _ (preserved_cell ..))
  refine ⟨h.valid,h.size,?_,fun _ hp ha => (h.frame _ hp ha).trans (hf _ hp)⟩
  intro i hi hi' j hj hj'
  rw [h.hit _ hi hi' _ hj hj',goal,he];rfl
theorem low (h:(desc w r t c).State M 16 N) (p:Nat) (hp:Desc.outside p) (hl:p < 65536) :
    rd N p=rd M p:=by
  have:=cell_lo w r c
  refine h.keep _ hp (fun i _ j _ => ?_)
  change p≠cell w r c+i*w+j
  lia
theorem rectStep (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1152=toWord (cell w r t)) (hy:rd s.M 1153=toWord (cell w r c))
    (hb:rd s.M 1149=toWord (cell w t c)) (hr:Room w r t c 16 16) :
    let N:=(semXIR I Last.z120.ir s).M
    Base N w∧rd N 1152=toWord (cell w (r+16) t)∧rd N 1153=toWord (cell w (r+16) c) ∧
      rd N 1149=toWord (cell w t c)∧rd N 1150=rd s.M 1150∧Effect s.M N w r t c 16 16:=by
  obtain ⟨h₀,hs₀,hf₀⟩:=setup I h hx hy hb
  have h₁:=Desc.panel_run I (hr.safe hs₀) h₀
  have hf (p:Nat) (hp:Desc.outside p) (hl:p < 65536) :
      rd (semXIR I panel (semXIR I Last.z116.ir s)).M p=rd s.M p :=
    (low h₁ p hp hl).trans (hf₀ _ hp)
  have hz:=h₁.size.symm ▸ hs₀
  obtain ⟨hv,hs,h₃,h₄,hf'⟩:=bump I h₁.valid hz
    ((hf _ (by unfold Desc.outside;decide) (by decide)).trans hx)
    ((hf _ (by unfold Desc.outside;decide) (by decide)).trans hy)
    ((hf _ (by unfold Desc.outside;decide) (by decide)).trans h.down)
  rw [show Last.z120.ir = .seq Last.z116.ir (.seq panel Last.z118.ir) by rfl,
    semXIR_seq,semXIR_seq]
  refine ⟨h.transfer hv hs ?_,h₃,h₄,?_,?_,?_⟩
  · intro j hj;unfold fixed at hj
    exact (hf' _ (by lia) (by lia)).trans (hf _ (by unfold Desc.outside;lia) (by lia))
  · exact (hf' _ (by decide) (by decide)).trans
      ((hf _ (by unfold Desc.outside;decide) (by decide)).trans hb)
  · exact (hf' _ (by decide) (by decide)).trans (hf _ (by unfold Desc.outside;decide) (by decide))
  apply Effect.trans (from_previous (effect_desc h₁ hs₀) (fun _ hp => hf₀ _ hp.1)) hv hs
  exact fun j hj => hf' _ (by unfold preserved at hj;lia) (by unfold preserved at hj;lia)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectStep
section SourceFrontCheckRectVertical
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
structure Vertical (M:Mem) (w r t c n:Nat) (s:St):Prop where
  cfg:Base s.M w
  x:rd s.M 1152=toWord (cell w (r+n*16) t)
  y:rd s.M 1153=toWord (cell w (r+n*16) c)
  b:rd s.M 1149=toWord (cell w t c)
  base:rd s.M 1150=rd M 1150
  action:Effect M s.M w r t c (n*16) 16
def verticalIR (m:Nat):=XIR.loopK 203 1125 (toWord m) Last.z120.ir
theorem vertical (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1152=toWord (cell w r t)) (hy:rd s.M 1153=toWord (cell w r c))
    (hb:rd s.M 1149=toWord (cell w t c)) (hr:Room w r t c (n*16) 16)
    (hc:rd s.M 1125=toWord n) (hn:n≤m) (hm:m < 2^64) :
    Vertical s.M w r t c n (semXIR I (verticalIR m) s):=by
  refine run_prefix I Last.z120.ir (Vertical s.M w r t c) h.valid (by decide) (by decide)
    (by decide) hm (by decide) hc hn ?_ ?_
  · have hv:=inv_entryK h.valid (by decide:4 < 203) (n:=1125) (K:=toWord m)
    have hs:2^34≤(entryK 203 1125 (toWord m) s.M).size:=by rw [size_entryK];exact h.size
    refine ⟨h.transfer hv hs ?_,?_,?_,?_,?_,?_⟩
    · intro j hj;unfold fixed at hj;exact entryK_frame _ (by lia) (by unfold cTmp;lia)
    · rw [entryK_frame _ (by decide) (by decide)];exact hx
    · rw [entryK_frame _ (by decide) (by decide)];exact hy
    · rw [entryK_frame _ (by decide) (by decide)];exact hb
    · exact entryK_frame _ (by decide) (by decide)
    apply Effect.trans (Effect.initial h.valid h.size (Or.inl rfl)) hv hs
    exact fun i hi => entryK_frame _ hi.2.2.1.symm (by have:=hi.1.1;unfold cTmp;lia)
  intro j a hj ha
  obtain ⟨hv,hx',hy',hb',hc',hu⟩:=rectStep I ha.cfg ha.x ha.y ha.b
    (hr.cut (Nat.le_add_right r (j*16)) le_rfl (by lia) le_rfl)
  have hv':=inv_decS (c:=203) (s:=semXIR I Last.z120.ir a) hv.valid (by decide)
  have hs':2^34≤(decS 203 (semXIR I Last.z120.ir a)).M.size:=by
    simp only [decS,size_set];exact hv.size
  refine ⟨hv.transfer hv' hs' ?_,?_,?_,?_,?_,?_⟩
  · exact fun i hi => rd_decS (by unfold fixed at hi;lia) _
  · rw [rd_decS (by decide),hx',Nat.succ_mul,add_assoc]
  · rw [rd_decS (by decide),hy',Nat.succ_mul,add_assoc]
  · rw [rd_decS (by decide),hb']
  · rw [rd_decS (by decide),hc',ha.base]
  rw [Nat.succ_mul]
  apply Effect.trans (ha.action.vertical hu
    (hr.cut le_rfl le_rfl (by lia) le_rfl)) hv' hs'
  exact fun i hi => rd_decS hi.2.2.1.symm _
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectVertical
section SourceFrontCheckRectCol
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
theorem low_read (h:Effect M N w r t c u v)
    {q:Nat} (hq:preserved q) (hsmall:q < 65536):rd N q=rd M q:=by
  apply h.frame _ hq
  intro i _ _ j _ _
  have:=cell_lo w i j
  lia
theorem colStart (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1146=toWord (cell w r t)) (hy:rd s.M 1150=toWord (cell w r c)) :
    let N:=(semXIR I Last.z115.ir s).M
    Inv N∧2^34≤N.size∧rd N 1152=toWord (cell w r t) ∧
      rd N 1153=toWord (cell w r c) ∧ ∀ j,j≠1152→j≠1153→ rd N j=rd s.M j:=by
  have hs:=h.size
  refine ⟨inv_sem I (by simp +decide [Last.z115,Op.ir,WF]) h.valid,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z115,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hx,hy,
        XOp.eval,BitVec.or_self]
theorem colBump (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1149=toWord (cell w t c)) (hy:rd s.M 1150=toWord (cell w r c)) :
    let N:=(semXIR I Last.z122.ir s).M
    Inv N∧2^34≤N.size∧rd N 1149=toWord (cell w t (c+16)) ∧
      rd N 1150=toWord (cell w r (c+16)) ∧ ∀ j,j≠1149→j≠1150→ rd N j=rd s.M j:=by
  have hs:=h.size
  have hd:rd s.M 1105=toWord 16:=h.step
  refine ⟨inv_sem I (by simp +decide [Last.z122,Op.ir,WF]) h.valid,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z122,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hx,hy,
        hd,plusWord,cell,add_assoc]
def colIR (u:Nat):=XIR.seq Last.z115.ir (.seq (verticalIR u) Last.z122.ir)
theorem col (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1146=toWord (cell w r t)) (hy:rd s.M 1150=toWord (cell w r c))
    (hb:rd s.M 1149=toWord (cell w t c)) (hr:Room w r t c (n*16) 16)
    (hc:rd s.M 1125=toWord n) (hn:n≤m) (hm:m < 2^64) :
    let N:=(semXIR I (colIR m) s).M
    Base N w∧rd N 1149=toWord (cell w t (c+16))∧rd N 1150=toWord (cell w r (c+16)) ∧
      Effect s.M N w r t c (n*16) 16:=by
  obtain ⟨hv,hs,hx',hy',hf⟩:=colStart I h hx hy
  have h₁:=h.transfer hv hs (fun j hj => hf _ (by unfold fixed at hj;lia) (by unfold fixed at hj;lia))
  have h₂:=vertical I h₁ hx' hy' ((hf _ (by decide) (by decide)).trans hb) hr
    ((hf _ (by decide) (by decide)).trans hc) hn hm
  obtain ⟨hv',hs',hb',hc',hf'⟩:=colBump I h₂.cfg h₂.b (h₂.base.trans ((hf _ (by decide) (by decide)).trans hy))
  rw [colIR,semXIR_seq,semXIR_seq]
  refine ⟨h₂.cfg.transfer hv' hs' ?_,hb',hc',?_⟩
  · intro j hj;unfold fixed at hj;exact hf' _ (by lia) (by lia)
  apply Effect.trans (from_previous h₂.action ?_) hv' hs'
  · intro j hj;unfold preserved at hj;exact hf' _ (by lia) (by lia)
  · intro j hj;unfold preserved at hj;exact hf _ (by lia) (by lia)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectCol
section SourceFrontCheckRectHorizontal
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
structure Horizontal (M:Mem) (w r t c n j:Nat) (s:St):Prop where
  cfg:Base s.M w
  x:rd s.M 1146=toWord (cell w r t)
  y:rd s.M 1150=toWord (cell w r (c+j*16))
  b:rd s.M 1149=toWord (cell w t (c+j*16))
  cnt:rd s.M 1125=toWord n
  action:Effect M s.M w r t c (n*16) (j*16)
def rectIR (u v:Nat):=XIR.loopK 202 1126 (toWord v) (colIR u)
theorem horizontal (I:Array Word) (h:Base s.M w)
    (hx:rd s.M 1146=toWord (cell w r t)) (hy:rd s.M 1150=toWord (cell w r c))
    (hb:rd s.M 1149=toWord (cell w t c)) (hr:Room w r t c (n*16) (m*16))
    (hc:rd s.M 1125=toWord n) (hd:rd s.M 1126=toWord m)
    (hu:n≤u) (hu':u < 2^64) (hv:m≤v) (hv':v < 2^64) :
    Effect s.M (semXIR I (rectIR u v) s).M w r t c (n*16) (m*16):=by
  suffices H:Horizontal s.M w r t c n m (semXIR I (rectIR u v) s) from H.action
  refine run_prefix I (colIR u) (Horizontal s.M w r t c n) h.valid (by decide) (by decide)
    (by decide) hv' (by decide) hd hv ?_ ?_
  · have h₀:=inv_entryK h.valid (by decide:4 < 202) (n:=1126) (K:=toWord v)
    have hs:2^34≤(entryK 202 1126 (toWord v) s.M).size:=by rw [size_entryK];exact h.size
    refine ⟨h.transfer h₀ hs ?_,?_,?_,?_,?_,?_⟩
    · intro j hj;unfold fixed at hj;exact entryK_frame _ (by lia) (by unfold cTmp;lia)
    · rw [entryK_frame _ (by decide) (by decide)];exact hx
    · rw [entryK_frame _ (by decide) (by decide)];exact hy
    · rw [entryK_frame _ (by decide) (by decide)];exact hb
    · rw [entryK_frame _ (by decide) (by decide)];exact hc
    apply Effect.trans (Effect.initial h.valid h.size (Or.inr rfl)) h₀ hs
    exact fun i hi => entryK_frame _ hi.2.1.symm (by have:=hi.1.1;unfold cTmp;lia)
  intro j a hj ha
  obtain ⟨h₁,hb',hy',h₂⟩:=col I ha.cfg ha.x ha.y ha.b
    (hr.cut le_rfl (Nat.le_add_right c (j*16)) le_rfl (by lia)) ha.cnt hu hu'
  have h₀:=inv_decS (c:=202) (s:=semXIR I (colIR u) a) h₁.valid (by decide)
  have hs:2^34≤(decS 202 (semXIR I (colIR u) a)).M.size:=by
    simp only [decS,size_set];exact h₁.size
  refine ⟨h₁.transfer h₀ hs ?_,?_,?_,?_,?_,?_⟩
  · exact fun i hi => rd_decS (by unfold fixed at hi;lia) _
  · rw [rd_decS (by decide),low_read h₂ (by unfold preserved Desc.outside;decide) (by decide),ha.x]
  · rw [rd_decS (by decide),hy',Nat.succ_mul,add_assoc]
  · rw [rd_decS (by decide),hb',Nat.succ_mul,add_assoc]
  · rw [rd_decS (by decide),low_read h₂ (by unfold preserved Desc.outside;decide) (by decide),ha.cnt]
  rw [Nat.succ_mul]
  apply Effect.trans (ha.action.horizontal h₂
    (hr.cut le_rfl le_rfl le_rfl (by lia))) h₀ hs
  exact fun i hi => rd_decS hi.2.1.symm _
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectHorizontal
section SourceFrontCheckRectLaunch
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
def descriptor (w a b:Nat):=XIR.blk [
  .op .or 23 1103 1103,.op .or 24 1103 1103,.op .or 25 1103 1103,
  .const 26 16,.op .or 1149 a a,.op .or 1150 b b,.const 1151 (toWord (16*w))]
def keeps (j:Nat):=preserved j∧(j < 23∨26 < j)
variable {a b:Nat}
theorem initDescriptor (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hw:rd s.M 1103=toWord w) (hd:rd s.M 1105=16)
    (hx:rd s.M a=toWord (cell w t c)) (hy:rd s.M b=toWord (cell w r c))
    (ha:26 < a) (hb:26 < b) (hb':b≠1149) :
    let N:=(semXIR I (descriptor w a b) s).M
    Base N w∧rd N 1149=toWord (cell w t c)∧rd N 1150=toWord (cell w r c) ∧
      ∀ j,keeps j→ rd N j=rd s.M j:=by
  refine ⟨⟨inv_sem I (by simp +decide [descriptor,WF,Prim.dst]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold keeps preserved at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [descriptor,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hy,hw,hd,XOp.eval,BitVec.or_self]
structure Product (M N:Mem) (w r t c u v:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  hit : ∀ i,r≤ i→i < r+u → ∀ j,c≤j→j < c+v→buf N w i j=goal M w t i j
  frame : ∀ p,keeps p→apart w r c u v p→ rd N p=rd M p
theorem Product.from_previous (h:Product M N w r t c u v)
    (hf : ∀ i,65536≤ i→ rd M i=rd P i)
    (hg : ∀ i,keeps i→apart w r c u v i→ rd M i=rd P i) :
    Product P N w r t c u v:=by
  have he:buf M w=buf P w:=by
    funext i j
    exact congrArg scalar (hf _ (by have:=cell_lo w i j;lia))
  refine ⟨h.valid,h.size,?_,fun i hp ha => (h.frame _ hp ha).trans (hg i hp ha)⟩
  intro i hi hi' j hj hj'
  rw [h.hit _ hi hi' _ hj hj',goal,he];rfl
def launch (w a b u v:Nat):=XIR.seq (descriptor w a b) (rectIR u v)
theorem runLaunch (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hw:rd s.M 1103=toWord w) (hd:rd s.M 1105=16)
    (hx:rd s.M a=toWord (cell w t c)) (hy:rd s.M b=toWord (cell w r c))
    (ha:26 < a) (hb:26 < b) (hb':b≠1149)
    (hz:rd s.M 1146=toWord (cell w r t)) (hr:Room w r t c (n*16) (m*16))
    (hc:rd s.M 1125=toWord n) (he:rd s.M 1126=toWord m)
    (hu:n≤u) (hu':u < 2^64) (hv:m≤v) (hv':v < 2^64) :
    Product s.M (semXIR I (launch w a b u v) s).M w r t c (n*16) (m*16):=by
  obtain ⟨h₀,hb₀,hy₀,hf⟩:=initDescriptor I h hs hw hd hx hy ha hb hb'
  have h₁:=horizontal I h₀ ((hf _ (by unfold keeps preserved Desc.outside;decide)).trans hz)
    hy₀ hb₀ hr ((hf _ (by unfold keeps preserved Desc.outside;decide)).trans hc)
    ((hf _ (by unfold keeps preserved Desc.outside;decide)).trans he) hu hu' hv hv'
  rw [launch,semXIR_seq]
  refine Product.from_previous ⟨h₁.valid,h₁.size,h₁.hit,fun p hp => h₁.frame p hp.1⟩
    (fun i hi => hf _ (by unfold keeps preserved Desc.outside;omega)) (fun i hi _ => hf i hi)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectLaunch
section SourceFrontCheckForwardSweep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {e:Nat} {t:St}
def intact (w i e n j:Nat) :=
  ∀ p,i < p→p < n→j≤row w p+i∨row w p+e≤j
structure Cleared (M:Mem) (w i e:Nat) (n:Nat) (t:St):Prop where
  valid:Inv t.M
  size:2^34≤t.M.size
  ptr:rd t.M 1131=toWord (row w (i+1+n))
  cleared : ∀ r,i < r→ r < i+1+n → ∀ c,i < c→c < e →
    buf t.M w r c=buf M w r c - buf M w r i * buf M w i c
  frame : ∀ j,rowKeeper j→j≠203→intact w i e (i+1+n) j→ rd t.M j=rd M j
theorem Cleared.low (h:Cleared M w i e n t) {p:Nat}
    (hj:rowKeeper p) (hk:p≠203) (hl:p < 65536) :
    rd t.M p=rd M p:=by
  refine h.frame p hj hk (fun r _ _ => ?_)
  have:=row_le w r
  lia
theorem Cleared.next (h:Cleared M w i e n t) (hc:p < w) (he:e≤w) :
    rd t.M (row w (i+1+n)+p)=rd M (row w (i+1+n)+p):=by
  have:=row_le w (i+1+n)
  refine h.frame _ (high_row (cell_lo _ _ _)) (high_ne (cell_lo _ _ _)) (fun r _ hr => ?_)
  have:=sep_row w hr
  lia
theorem Cleared.pivot (h:Cleared M w i e n t) (hc:p < w) :
    rd t.M (row w i+p)=rd M (row w i+p):=by
  have:=row_le w i
  refine h.frame _ (high_row (cell_lo _ _ _)) (high_ne (cell_lo _ _ _)) (fun r hir _ => ?_)
  have:=sep_row w hir
  lia
attribute [local irreducible] semXIR scalar
theorem sweep (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hy:rd s.M 1131=toWord (row w (i+1)))
    (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hc:rd s.M 1145=toWord (e-i-1)) (hw:rd s.M 1103=toWord w)
    (hn:e-i-1≤31) (hu:work+m*w≤2^34)
    (he:i < e) (he':e≤w) (hm:i < m) (hm':m < 2^34)
    (hk:rd s.M 1132=toWord (m-i-1)) :
    Cleared s.M w i e (m-i-1)
      (semXIR I (.loopK 203 1132 (toWord (m-1)) Last.z104.ir) s):=by
  refine run_prefix I Last.z104.ir (Cleared s.M w i e)
    hv (by decide) (by decide) (by decide) (by lia) (by decide) hk (by lia) ?_ ?_
  · refine ⟨inv_entryK hv (by decide),?_,?_,by intros;lia,?_⟩
    · rw [size_entryK];exact hs
    · rw [entryK_frame _ (by decide) (by decide)];exact hy
    intro j hj he _
    exact entryK_frame _ he.symm (by unfold cTmp;have:=hj.1;lia)
  intro n t hn' hh
  obtain ⟨hv',hs',hp',ha,hf⟩:=forwardRow I hh.valid hh.size
    ((hh.low (by unfold rowKeeper;decide) (by decide) (by decide)).trans hx) hh.ptr
    ((hh.low (by unfold rowKeeper;decide) (by decide) (by decide)).trans hi)
    ((hh.low (by unfold rowKeeper;decide) (by decide) (by decide)).trans ho)
    ((hh.low (by unfold rowKeeper;decide) (by decide) (by decide)).trans hc)
    ((hh.low (by unfold rowKeeper;decide) (by decide) (by decide)).trans hw)
    hn (row_le ..) (sep_row _ (by lia)) (row_bound hu (by lia)) he he'
  refine ⟨inv_decS hv' (by decide),?_,?_,?_,?_⟩
  · simp only [decS,size_set];exact hs'
  · rw [rd_decS (by decide),hp',show i+1+(n+1)=i+1+n+1 by lia,row_next]
  · intro p hp hp' c h₁ h₂
    have hlo:=row_le w p
    by_cases h:p=i+1+n
    · subst p
      unfold buf cell
      rw [rd_decS (by lia),ha _ h₁ h₂,hh.next (by lia) he',hh.next (by lia) he',
        hh.pivot (by lia)]
    have hsep:=sep_row w (show p < i+1+n by lia)
    have hrd:rd (decS 203 (semXIR I Last.z104.ir t)).M (cell w p c)=rd t.M (cell w p c):=by
      unfold cell
      rw [rd_decS (by lia),hf _ (high_row (hlo.trans (Nat.le_add_right _ c))) (by lia)]
    exact (congrArg scalar hrd).trans (hh.cleared p hp (by lia) c h₁ h₂)
  intro j hj he' ha'
  rw [rd_decS he'.symm,hf _ hj (ha' _ (by lia) (by lia)),
    hh.frame _ hj he' (fun r hr hr' => ha' r hr (by lia))]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckForwardSweep
section SourceFrontCheckForwardPre
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {e:Nat} {t:St}
theorem sweepPre (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hc:rd s.M 1129=toWord e) (hw:rd s.M 1103=toWord w) (hk:rd s.M 1107=toWord m)
    (he:i < e) (hu:e < 2^34) (hm:i < m) (hm':m < 2^34) :
    let N:=(semXIR I Last.z96.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (row w (i+1)) ∧
    rd N 1132=toWord (m-i-1)∧rd N 1145=toWord (e-i-1) ∧
    ∀ j,j≠1131→j≠1132→j≠1145→ rd N j=rd s.M j:=by
  have ho':rd s.M 1101=toWord 1:=ho
  refine ⟨inv_sem I (by simp +decide [Last.z96,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj' hj''
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z96,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hi,ho',hc,hw,hk,plusWord,sub_toWord,row_next]
theorem sweepPost (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hw:rd s.M 1103=toWord w) :
    let N:=(semXIR I Last.z107.ir s).M
    Inv N∧2^34≤N.size∧rd N 1122=toWord (row w (i+1))∧rd N 1123=toWord (i+1) ∧
    ∀ j,j≠1122→j≠1123→ rd N j=rd s.M j:=by
  have ho':rd s.M 1101=toWord 1:=ho
  refine ⟨inv_sem I (by simp +decide [Last.z107,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z107,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hi,ho',hw,plusWord,row_next]
def sweepIR (m:Nat):=XIR.seq (.seq Last.z96.ir
  (.loopK 203 1132 (toWord (m-1)) Last.z104.ir)) Last.z107.ir
theorem last_sweep:Last.z108.ir=sweepIR 352:=rfl
theorem middle_sweep:Middle.z135.ir=sweepIR 5184:=rfl
def postReg (j:Nat):=rowKeeper j∧j≠203∧j≠1132∧j≠1145∧j≠1122∧j≠1123
structure Swept (M N:Mem) (m w i e:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  pos:rd N 1122=toWord (row w (i+1))
  index:rd N 1123=toWord (i+1)
  cleared : ∀ r,i < r→ r < m → ∀ c,i < c→c < e →
    buf N w r c=buf M w r c - buf M w r i * buf M w i c
  frame : ∀ j,postReg j→intact w i e m j→ rd N j=rd M j
attribute [local irreducible] semXIR scalar
theorem sweep_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hc:rd s.M 1129=toWord e) (hw:rd s.M 1103=toWord w) (hk:rd s.M 1107=toWord m)
    (he:i < e) (he':e≤w) (hm:i < m) (hm':m < 2^34)
    (hn:e-i-1≤31) (hu:work+m*w≤2^34) (hw':w < 2^34) :
    Swept s.M (semXIR I (sweepIR m) s).M m w i e:=by
  obtain ⟨hv',hs',hy,hk',hc',hf⟩:=sweepPre I hv hs hx hi ho hc hw hk he (by lia) hm hm'
  have h:=sweep I hv' hs' ((hf _ (by decide) (by decide) (by decide)).trans hx) hy
    ((hf _ (by decide) (by decide) (by decide)).trans hi)
    ((hf _ (by decide) (by decide) (by decide)).trans ho) hc'
    ((hf _ (by decide) (by decide) (by decide)).trans hw)
    hn hu he he' hm hm' hk'
  have hlow (j:Nat) (hl:rowKeeper j) (hj:j≠203) (hl':j < 65536)
      (hj':j≠1132) (hj'':j≠1145) :
      rd (semXIR I (.loopK 203 1132 (toWord (m-1)) Last.z104.ir)
        (semXIR I Last.z96.ir s)).M j=rd s.M j :=
    (h.low hl hj hl').trans (hf j hl.2.2.1 hj' hj'')
  obtain ⟨hvf,hsf,hpf,hif,hff⟩:=sweepPost I h.valid h.size
    ((hlow 1122 (by unfold rowKeeper;decide) (by decide) (by decide) (by decide) (by decide)).trans hx)
    ((hlow 1123 (by unfold rowKeeper;decide) (by decide) (by decide) (by decide) (by decide)).trans hi)
    ((hlow 1101 (by unfold rowKeeper;decide) (by decide) (by decide) (by decide) (by decide)).trans ho)
    ((hlow 1103 (by unfold rowKeeper;decide) (by decide) (by decide) (by decide) (by decide)).trans hw)
  rw [sweepIR,semXIR_seq,semXIR_seq]
  refine ⟨hvf,hsf,hpf,hif,?_,?_⟩
  · intro r hr hr' c h₁ h₂
    have e₁:=cell_lo w r c
    have e₂:=cell_lo w r i
    have e₃:=cell_lo w i c
    have hh:=h.cleared r hr (by lia) c h₁ h₂
    unfold buf at hh ⊢
    rw [hff _ (by lia) (by lia),hh,hf _ (by lia) (by lia) (by lia),
      hf _ (by lia) (by lia) (by lia),hf _ (by lia) (by lia) (by lia)]
  intro j hj heq
  rw [show m=i+1+(m-i-1) by lia] at heq
  exact (hff _ hj.2.2.2.2.1 hj.2.2.2.2.2).trans ((h.frame j hj.1 hj.2.1 heq).trans
    (hf j hj.1.2.2.1 hj.2.2.1 hj.2.2.2.1))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckForwardPre
section SourceFrontCheckDelayStep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {e t a b:Nat}
def delayStep (k:Nat):=XIR.seq Last.z56.ir (.seq (.loopK 204 1138 (toWord k)
  (scaleCell 1135 1140)) Last.z67.ir)
def delay (k:Nat):=XIR.seq Last.z53.ir (.loopK 203 1132 (toWord 31) (delayStep k))
theorem last_delay:Last.z71.ir=delay 256:=rfl
theorem middle_delay:Middle.z98.ir=delay 4096:=rfl
theorem delayPre (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hi:rd s.M 1123=toWord i)
    (hc:rd s.M 1129=toWord e) (hw:rd s.M 1103=toWord w)
    (hp:rd s.M 1127=toWord (row w t)) (ht:rd s.M 1128=toWord t)
    (ht':t≤ i) (he:i < e) (he':e≤w) (hu:w < 2^34) :
    let N:=(semXIR I Last.z53.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (cell w i t) ∧
    rd N 1137=toWord (cell w t e)∧rd N 1132=toWord (i-t) ∧
    rd N 1138=toWord (w-e) ∧
    ∀ j,j≠1131→j≠1132→j≠1137→j≠1138→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z53,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj' hj'' hj'''
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z53,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hi,hc,hw,hp,ht,plusWord,sub_toWord,cell]
theorem delayLoad (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord x) (hc:rd s.M 1129=toWord e)
    (hp:rd s.M 1131=toWord a) (hq:rd s.M 1137=toWord b)
    (ho:rd s.M 1101=1) (hu:a < 2^34) :
    let N:=(semXIR I Last.z56.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (a+1) ∧
    rd N 1135=toWord b∧rd N 1140=toWord (x+e)∧rd N 1139=rd s.M a ∧
    ∀ j,j≠1131→j≠1135→j≠1139→j≠1140→ rd N j=rd s.M j:=by
  have ho':rd s.M 1101=toWord 1:=ho
  refine ⟨inv_sem I (by simp +decide [Last.z56,Last.z54,Last.z55,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_,?_⟩
  all_goals have hr (x:Word):XOp.or.eval x x=x:=BitVec.or_self
  all_goals
    try intro j hj hj' hj'' hj'''
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z56,Last.z54,Last.z55,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hc,hp,hq,ho',plusWord,toNat_toWord,hr]
theorem delayNext (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1137=toWord x) (hw:rd s.M 1103=toWord w) :
    let N:=(semXIR I Last.z67.ir s).M
    Inv N∧2^34≤N.size∧rd N 1137=toWord (x+w) ∧
    ∀ j,j≠1137→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z67,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,fun _ hj => rd_set_ne hj.symm⟩
  simp only [Last.z67,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,hx,hw,plusWord,
    rd_set_self (by lia:1137 < s.M.size)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckDelayStep
section SourceFrontCheckDelayCell
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {e t:Nat}
attribute [local irreducible] semXIR scalar
theorem delayCell (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hc:rd s.M 1129=toWord e)
    (hp:rd s.M 1131=toWord (cell w i t)) (hq:rd s.M 1137=toWord (cell w t e))
    (ho:rd s.M 1101=1) (hw:rd s.M 1103=toWord w) (hd:rd s.M 1138=toWord (w-e))
    (ht:t < i) (he:i < e) (he':e≤w) (hu:row w i+w≤2^34)
    (hl:w-e≤k) (hk:k < 2^34) :
    let N:=(semXIR I (delayStep k) s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (cell w i (t+1)) ∧
    rd N 1137=toWord (cell w (t+1) e) ∧
    (∀ c,e≤c→c < w→buf N w i c=buf s.M w i c - buf s.M w i t * buf s.M w t c) ∧
    ∀ j,rowKeeper j→j≠1137→(j < row w i+e∨row w i+w≤j)→ rd N j=rd s.M j:=by
  have h₁:=row_le w t
  have h₂:=row_le w i
  have h₃:=sep_row w ht
  obtain ⟨hvi,hsi,hpi,hqi,hri,h₀,hf⟩:=delayLoad I hv hs hx hc hp hq ho
    (by unfold cell;lia)
  have h:=scaleSpan I hvi hsi (by unfold dstOK;decide) (by unfold dstOK;decide)
    (by decide) (by decide) (by decide) hqi hri
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans ho)
    (by lia) (by unfold cell;lia) (by lia) (by unfold cell;lia)
    (Or.inl (by unfold cell;lia))
    (c:=204) (by decide) (by decide)
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hd)
    hl (by lia) (by decide) (by decide)
  obtain ⟨hvf,hsf,hpf,hff⟩:=delayNext I h.valid h.size
    ((h.frame 1137 (by unfold guard;decide) (by lia)).trans
      ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hq))
    ((h.frame 1103 (by unfold guard;decide) (by lia)).trans
      ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hw))
  rw [delayStep,semXIR_seq,semXIR_seq]
  refine ⟨hvf,hsf,?_,?_,?_,?_⟩
  · rw [hff _ (by decide),h.frame _ (by unfold guard;decide) (by lia),hpi]
    rfl
  · rw [hpf,cell,cell,row_next];congr 1;lia
  · intro c hc' hc''
    have hval:=h.updated (c-e) (by lia)
    rw [show row w i+e+(c-e)=cell w i c by unfold cell;lia,
      show cell w t e+(c-e)=cell w t c by unfold cell;lia,
      h₀,hf _ (by unfold cell;lia) (by unfold cell;lia) (by unfold cell;lia) (by unfold cell;lia),
      hf _ (by unfold cell;lia) (by unfold cell;lia) (by unfold cell;lia) (by unfold cell;lia)] at hval
    exact (congrArg scalar (hff (cell w i c) (by unfold cell;lia))).trans hval
  intro j hj he₁' hh
  unfold rowKeeper at hj
  exact (hff j he₁').trans ((h.frame _ (by unfold guard;lia) (by lia)).trans
    (hf _ (by lia) (by lia) (by lia) (by lia)))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckDelayCell
section SourceFrontCheckDelaySpan
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Finset
variable {e t:Nat} {u:St}
attribute [local irreducible] semXIR scalar
def stable (j:Nat):=rowKeeper j∧j≠1137∧j≠203
structure Delayed (M:Mem) (w i t e:Nat) (n:Nat) (u:St):Prop where
  valid:Inv u.M
  size:2^34≤u.M.size
  ptr:rd u.M 1131=toWord (cell w i (t+n))
  val:rd u.M 1137=toWord (cell w (t+n) e)
  updated : ∀ c,e≤c→c < w→buf u.M w i c=buf M w i c -
    ∑ h∈Ico t (t+n),buf M w i h * buf M w h c
  frame : ∀ j,stable j→(j < row w i+e∨row w i+w≤j)→ rd u.M j=rd M j
theorem Delayed.low (h:Delayed M w i t e n u) {p:Nat}
    (hj:stable p) (hl:p < 65536):rd u.M p=rd M p:=by
  have:=row_le w i
  exact h.frame p hj (by lia)
theorem delaySpan (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hc:rd s.M 1129=toWord e)
    (hp:rd s.M 1131=toWord (cell w i t)) (hq:rd s.M 1137=toWord (cell w t e))
    (ho:rd s.M 1101=1) (hw:rd s.M 1103=toWord w) (hd:rd s.M 1138=toWord (w-e))
    (hj:rd s.M 1132=toWord (i-t))
    (ht:t≤ i) (he:i < e) (he':e≤w) (hu:row w i+w≤2^34)
    (hl:w-e≤k) (hk:k < 2^34) (hn:i-t≤31) :
    Delayed s.M w i t e (i-t)
      (semXIR I (.loopK 203 1132 (toWord 31) (delayStep k)) s):=by
  refine run_prefix I (delayStep k) (Delayed s.M w i t e)
    hv (by decide) (by decide) (by decide) (by decide) (by decide) hj hn ?_ ?_
  · refine ⟨inv_entryK hv (by decide),?_,?_,?_,?_,?_⟩
    · rw [size_entryK];exact hs
    · rw [entryK_frame _ (by decide) (by decide)];exact hp
    · rw [entryK_frame _ (by decide) (by decide)];exact hq
    · intro c _ _
      have:=cell_lo w i c
      simp only [Nat.add_zero,Ico_self,Finset.sum_empty,sub_zero,buf]
      rw [entryK_frame _ (by lia) (by unfold cTmp;lia)]
    exact fun _ h _ => entryK_frame _ h.2.2.symm (by have:=h.1.1;unfold cTmp;lia)
  intro n u hn' h
  obtain ⟨hv',hs',hp',hq',hval,hf⟩:=delayCell I h.valid h.size
    ((h.low (by unfold stable rowKeeper;decide) (by decide)).trans hx)
    ((h.low (by unfold stable rowKeeper;decide) (by decide)).trans hc) h.ptr h.val
    ((h.low (by unfold stable rowKeeper;decide) (by decide)).trans ho)
    ((h.low (by unfold stable rowKeeper;decide) (by decide)).trans hw)
    ((h.low (by unfold stable rowKeeper;decide) (by decide)).trans hd)
    (by lia) he he' hu hl hk
  refine ⟨inv_decS hv' (by decide),?_,?_,?_,?_,?_⟩
  · simp only [decS,size_set];exact hs'
  · rw [rd_decS (by decide)];exact hp'
  · rw [rd_decS (by decide)];exact hq'
  · intro c hc' hw'
    have j₁:=cell_lo w i c
    have j₂:=cell_lo w i (t+n)
    have j₃:=cell_lo w (t+n) c
    have j₄:=sep_row w (show t+n < i by lia)
    have he₁:buf u.M w i (t+n)=buf s.M w i (t+n) :=
      congrArg scalar (h.frame _ (by unfold stable;exact ⟨high_row j₂,high_ne j₂,high_ne j₂⟩) (by unfold cell;lia))
    have he₂:buf u.M w (t+n) c=buf s.M w (t+n) c :=
      congrArg scalar (h.frame _ (by unfold stable;exact ⟨high_row j₃,high_ne j₃,high_ne j₃⟩) (by unfold cell;lia))
    have he₃:buf (decS 203 (semXIR I (delayStep k) u)).M w i c =
        buf (semXIR I (delayStep k) u).M w i c:=by
      unfold buf;rw [rd_decS (by lia)]
    rw [he₃,hval _ hc' hw',h.updated _ hc' hw',he₁,he₂,show t+(n+1)=t+n+1 by lia,
      sum_Ico_succ_top (by lia)]
    abel
  intro j h₁ h₂
  rw [rd_decS h₁.2.2.symm,hf _ h₁.1 h₁.2.1 h₂,h.frame _ h₁ h₂]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckDelaySpan
section SourceFrontCheckDeferred
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Finset
variable {e t:Nat} {N:Mem}
attribute [local irreducible] semXIR scalar
def kept (j:Nat):=8 < j∧j≠203∧j≠204∧j≠1116∧(j < 1130∨1145 < j)
structure Deferred (M N:Mem) (w i t e:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  updated : ∀ c,e≤c→c < w→buf N w i c=buf M w i c -
    ∑ h∈Ico t i,buf M w i h * buf M w h c
  frame : ∀ j,kept j→(j < row w i+e∨row w i+w≤j)→ rd N j=rd M j
theorem deferred (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row w i)) (hi:rd s.M 1123=toWord i)
    (hc:rd s.M 1129=toWord e) (hw:rd s.M 1103=toWord w)
    (hp:rd s.M 1127=toWord (row w t)) (ht:rd s.M 1128=toWord t)
    (ho:rd s.M 1101=1)
    (ht':t≤ i) (he:i < e) (he':e≤w) (hu:row w i+w≤2^34)
    (hl:w-e≤k) (hk:k < 2^34) (hn:i-t≤31) :
    Deferred s.M (semXIR I (delay k) s).M w i t e:=by
  have hlo:=row_le w i
  obtain ⟨hvi,hsi,hpi,hqi,hj,hd,hf⟩:=delayPre I hv hs hx hi hc hw hp ht ht' he he' (by lia)
  have h:=delaySpan I hvi hsi
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hx)
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hc) hpi hqi
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans ho)
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hw)
    hd hj ht' he he' hu hl hk hn
  rw [delay,semXIR_seq]
  refine ⟨h.valid,h.size,?_,?_⟩
  · have heq:buf (semXIR I Last.z53.ir s).M w=buf s.M w:=by
      funext p c
      have:=cell_lo w p c
      exact congrArg scalar (hf _ (by lia) (by lia) (by lia) (by lia))
    intro c h₁ h₂
    rw [h.updated _ h₁ h₂,heq,Nat.add_sub_of_le ht']
  intro j hj h'
  unfold kept at hj
  exact (h.frame _ (by unfold stable rowKeeper;lia) h').trans
    (hf _ (by lia) (by lia) (by lia) (by lia))
theorem Deferred.cell_eq (h:Deferred M N w i t e) (hp:p≠i∨j < e) (hj:j < w) :
    buf N w p j=buf M w p j:=by
  have hl:=cell_lo w p j
  apply congrArg scalar
  apply h.frame _ (by unfold kept;lia)
  by_cases he:p=i
  · subst p;unfold cell;lia
  have:=sep_cell he hj;lia
theorem Divided.cell_eq (h:Divided M N (row w i) w i) (hp:p≠i∨j < i) (hj:j < w) :
    buf N w p j=buf M w p j:=by
  have hl:=cell_lo w p j
  apply congrArg scalar
  apply h.frame _ (by unfold used clean;lia)
  by_cases he:p=i
  · subst p;unfold cell;lia
  have:=sep_cell he hj;lia
theorem Swept.cell_eq (h:Swept M N m w i e) (hp:p≤ i∨j≤ i∨e≤j)
    (he:e≤w) (hj:j < w):buf N w p j=buf M w p j:=by
  have hl:=cell_lo w p j
  apply congrArg scalar
  apply h.frame _ ⟨high_row hl,high_ne hl,high_ne hl,high_ne hl,high_ne hl,high_ne hl⟩
  intro r hr _
  by_cases eq:p=r
  · subst p;unfold cell;lia
  have:=sep_cell eq hj;lia
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckDeferred
section SourceFrontCheckPivotEffect
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Quad.Recovery.Masks.Tri
variable {M₁ M₂ N:Mem} {e t:Nat}
theorem pivotEffect (hv:buf M w i i≠0)
    (hd:Deferred M M₁ w i t e)
    (hm:Divided M₁ M₂ (row w i) w i)
    (hs:Swept M₂ N m w i e) (hi:i < e) (he:e≤w) :
    Block.Pivot m w i t e (buf M w) (buf N w):=by
  have keep (p c:Nat) (hc:c < w) (hp:p≠i∨c < i) :
      buf M₂ w p c=buf M w p c:=by
    rw [hm.cell_eq hp hc,hd.cell_eq (by lia) hc]
  have same (p c:Nat) (hc:c < w) (hp:p≠i∨c < i)
      (h:p≤ i∨c≤ i∨e≤c):buf N w p c=buf M w p c:=by
    rw [hs.cell_eq h he hc,keep p c hc hp]
  have h₀:buf M₁ w i i=buf M w i i:=hd.cell_eq (by lia) (by lia)
  have h₁ (c:Nat) (h:i < c) (hc:c < w) :
      buf N w i c=buf M₁ w i c * (buf M w i i)⁻¹:=by
    rw [hs.cell_eq (by lia) he hc,← h₀]
    exact hm.right c h hc
  refine ⟨hv,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun p hp c hc => same p c hc (by lia) (by lia)
  · rw [hs.cell_eq (by lia) he (by lia),← h₀]
    exact hm.diag
  · exact fun p hp _ c hc => same p c (by lia) (by lia) (by lia)
  · intro c h hc
    rw [h₁ c h (by lia),hd.cell_eq (by lia) (by lia)]
  · intro c h hc
    rw [h₁ c (by lia) hc,hd.updated c h hc]
  · intro p hp hp' c hc hc'
    rw [hs.cleared p hp hp' c hc hc',keep p c (by lia) (by lia),
      keep p i (by lia) (by lia),hs.cell_eq (by lia) he (by lia)]
  · exact fun p hp _ c h hc => same p c hc (by lia) (by lia)
theorem pivot_frame (hd:Deferred M M₁ w i t e)
    (hm:Divided M₁ M₂ (row w i) w i)
    (hs:Swept M₂ N m w i e) (hi:i < e) (he:e≤w) (hi':i < m)
    (hr:kept p) (hx:p≠1122) (hy:p≠1123)
    (hp:p < work∨work+m*w≤p):rd N p=rd M p:=by
  have h₁ (j:Nat) (hj:j < m):p < row w j∨row w j+w≤p:=by
    have hh:=sep_row w hj
    unfold row at hh ⊢;lia
  have:=h₁ i hi'
  have h₀:intact w i e m p:=by
    intro r _ hr'
    have:=h₁ r hr'
    lia
  unfold kept at hr
  rw [hs.frame _ (by unfold postReg rowKeeper;lia) h₀,
    hm.frame _ (by unfold used clean;lia) (by lia),
    hd.frame _ hr (by lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotEffect
section SourceFrontCheckPivotExecute
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Quad.Recovery.Masks.Tri
variable {M₁ M₂ N:Mem} {e t:Nat}
def body (m k:Nat) :=
  XIR.seq (delay k) (.seq (normalize (k+32-1)) (sweepIR m))
def column (m k:Nat) :=
  XIR.seq (pickRows m (k+32)) (body m k)
theorem last_shape (I:Array Word) (s:St) :
    semXIR I Last.z110.ir s=semXIR I (column 352 256) s:=by
  simp only [Last.z110,Last.z73,Last.z72,Last.z109,Op.ir,column,pickRows,body,semXIR_seq,
    norm_last,last_search,last_swap,last_delay,last_sweep]
theorem middle_shape (I:Array Word) (s:St) :
    semXIR I Middle.z137.ir s=semXIR I (column 5184 4096) s:=by
  simp only [Middle.z137,Middle.z100,Middle.z99,Middle.z136,Op.ir,column,pickRows,body,semXIR_seq,
    norm_middle,middle_search,middle_swap,middle_delay,middle_sweep]
structure Setup (M:Mem) (m w i t e:Nat):Prop where
  valid:Inv M
  size:2^34≤M.size
  ptr:rd M 1122=toWord (row w i)
  col:rd M 1123=toWord i
  end_eq:rd M 1129=toWord e
  width:rd M 1103=toWord w
  first:rd M 1127=toWord (row w t)
  start_eq:rd M 1128=toWord t
  one:rd M 1101=1
  height:rd M 1107=toWord m
  max:rd M 1100=0xffffffffffffffff
structure Bounds (m w i t e:Nat):Prop where
  start:t≤ i
  stop:i < e
  right:e≤w
  height:i < m
  mlim:m < 2^34
  cap:work + m*w≤2^34
  length:e=t+32
def keepExcept (i:Nat):=kept i∧i≠1122∧i≠1123
def unchanged (M N:Mem) (m w:Nat) :=
  ∀ j,keepExcept j→(j < work∨work+m*w≤j)→ rd N j=rd M j
theorem Setup.transfer (h:Setup M m w i t e)
    (hv:Inv N) (hs:2^34≤N.size)
    (h₁:rd N 1122=toWord (row w (i+1))) (h₂:rd N 1123=toWord (i+1))
    (hf:unchanged M N m w) :
    Setup N m w (i+1) t e:=by
  refine ⟨hv,hs,h₁,h₂,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [hf _ (by unfold keepExcept kept;decide) (by exact Or.inl (by decide))]
  exact h.end_eq
  exact h.width
  exact h.first
  exact h.start_eq
  exact h.one
  exact h.height
  exact h.max
attribute [local irreducible] semXIR scalar
theorem pivot_body (I:Array Word) (h:Setup s.M m (k+32) i t e)
    (h':Bounds m (k+32) i t e) (hd:buf s.M (k+32) i i≠0) :
    let N:=(semXIR I (body m k) s).M
    Setup N m (k+32) (i+1) t e∧unchanged s.M N m (k+32) ∧
      Block.Pivot m (k+32) i t e (buf s.M (k+32)) (buf N (k+32)):=by
  obtain ⟨ht,hi,he,hm,hm',hu,h₀⟩:=h'
  have hh:=row_bound hu hm
  have hl:=row_le (k+32) i
  have a:=deferred I h.valid h.size h.ptr h.col h.end_eq h.width h.first h.start_eq h.one
    ht hi he hh (k:=k) (by lia) (by lia) (by lia)
  have b:=divided I a.valid a.size
    ((a.frame 1122 (by unfold kept;decide) (by lia)).trans h.ptr)
    ((a.frame 1123 (by unfold kept;decide) (by lia)).trans h.col)
    ((a.frame 1100 (by unfold kept;decide) (by lia)).trans h.max) hl hh
    ((a.frame 1103 (by unfold kept;decide) (by lia)).trans h.width)
    ((a.frame 1101 (by unfold kept;decide) (by lia)).trans h.one) (by lia)
  have hf (p:Nat) (hp:1100≤p) (hp':p < 1130) (hpn:p≠1116) :
      rd (semXIR I (normalize (k+32-1)) (semXIR I (delay k) s)).M p=rd s.M p:=by
    rw [b.frame _ (by unfold used clean;lia) (by lia),a.frame _ (by unfold kept;lia) (by lia)]
  have c:=sweep_run I b.valid b.size
    ((hf 1122 (by decide) (by decide) (by decide)).trans h.ptr)
    ((hf 1123 (by decide) (by decide) (by decide)).trans h.col)
    ((hf 1101 (by decide) (by decide) (by decide)).trans h.one)
    ((hf 1129 (by decide) (by decide) (by decide)).trans h.end_eq)
    ((hf 1103 (by decide) (by decide) (by decide)).trans h.width)
    ((hf 1107 (by decide) (by decide) (by decide)).trans h.height)
    hi he hm hm' (by lia) hu (by lia)
  rw [body,semXIR_seq,semXIR_seq]
  have hf':unchanged s.M
      (semXIR I (sweepIR m) (semXIR I (normalize (k+32-1)) (semXIR I (delay k) s))).M m (k+32) :=
    fun _ h₁ => pivot_frame a b c hi he hm h₁.1 h₁.2.1 h₁.2.2
  exact ⟨h.transfer c.valid c.size c.pos c.index hf',hf',pivotEffect hd a b c hi he⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotExecute
section SourceFrontCheckPivotColumn
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Quad.Recovery.Masks.Tri
variable {M₁ M₂ N:Mem} {e t:Nat} {A B:Buf K}
attribute [local irreducible] semXIR scalar
inductive Reordered (m:Nat) (A:Buf K):Buf K→Prop
  | refl:Reordered m A A
  | swap {B:Buf K} (h:Reordered m A B) (i j:Nat) (hi:i≤j) (hj:j < m) :
      Reordered m A (exchange i j B)
theorem Reordered.full (h:Reordered m A B) (hA:Full k m A):Full k m B:=by
  induction h with
  | refl => exact hA
  | swap _ _ _ hi hj ih => exact full_swapped ih hi hj
theorem Exchange.config (h:Exchange M N w m i j) (hs:Setup M m w i t e) :
    Setup N m w i t e:=by
  refine ⟨h.valid,h.size,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [h.frame _ (by unfold untouched;decide) (by exact Or.inl (by decide))]
  exact hs.ptr
  exact hs.col
  exact hs.end_eq
  exact hs.width
  exact hs.first
  exact hs.start_eq
  exact hs.one
  exact hs.height
  exact hs.max
theorem column_run (I:Array Word) (h:Setup s.M m (k+32) i t e)
    (h':Bounds m (k+32) i t e) (hi:i < k) (hA:Full k m A)
    (hp:Reordered m A B) (hf:Forward m (k+32) i t e B (buf s.M (k+32))) :
    let N:=(semXIR I (column m k) s).M
    Setup N m (k+32) (i+1) t e∧unchanged s.M N m (k+32) ∧
    ∃ C,Reordered m A C∧Forward m (k+32) (i+1) t e C (buf N (k+32)):=by
  have ha:=active hf (hp.full hA) (by lia) hi h'.stop
  obtain ⟨j,he⟩:=found_entry I h.valid h.size h.ptr h.col h.height h.width h.one h.max
    h'.height (by lia) h'.mlim h'.cap ha
  obtain ⟨hx,hh,hq⟩:=pivot_body I (he.config h) h' he.diag
  have hv:=exchanged hf (by lia) h'.start he.bound.1 he.bound.2 he.table
  rw [column,semXIR_seq]
  refine ⟨hx,?_,exchange i j B,.swap hp _ _ he.bound.1 he.bound.2,
    Quad.Recovery.Masks.Tri.Block.advance hv hq h'.height h'.start h'.stop h'.right⟩
  intro p hg hd
  exact (hh p hg hd).trans (he.frame p (by unfold keepExcept kept at hg;unfold untouched;lia) hd)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotColumn
section SourceFrontCheckPanelPivot
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Quad.Recovery.Masks.Tri
variable {N:Mem} {e t:Nat} {A B:Buf K}
attribute [local irreducible] semXIR scalar
def carried (M N:Mem) (m w:Nat) :=
  ∀ j,keepExcept j→j≠202→(j < work∨work+m*w≤j)→ rd N j=rd M j
structure State (M:Mem) (A:Buf K) (k m t:Nat) (n:Nat) (s:St):Prop where
  cfg:Setup s.M m (k+32) (t+n) t (t+32)
  saved:carried M s.M m (k+32)
  ok : ∃ B,Reordered m A B∧Forward m (k+32) (t+n) t (t+32) B (buf s.M (k+32))
theorem Setup.congr (h:Setup M m w i t e) (hv:Inv N) (hs:2^34≤N.size)
    (hf : ∀ j,8 < j→j≠202→ rd N j=rd M j) :
    Setup N m w i t e:=by
  refine ⟨hv,hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hf _ (by decide) (by decide)]
  exact h.ptr
  exact h.col
  exact h.end_eq
  exact h.width
  exact h.first
  exact h.start_eq
  exact h.one
  exact h.height
  exact h.max
theorem buf_congr (w:Nat) (hf : ∀ j,8 < j→j≠202→ rd N j=rd M j) :
    buf N w=buf M w:=by
  funext p c
  have:=cell_lo w p c
  exact congrArg scalar (hf _ (by lia) (by lia))
theorem panelPivot (I:Array Word) (b:XIR) (he : ∀ s,semXIR I b s=semXIR I (column m k) s)
    (h:Setup s.M m (k+32) t t (t+32)) (ht:t+32≤k) (hk:k≤m) (hm:m < 2^34)
    (hu:work+m*(k+32)≤2^34) (hA:Full k m A)
    (hp:Reordered m A B) (hf:Forward m (k+32) t t (t+32) B (buf s.M (k+32))) :
    State s.M A k m t 32 (semXIR I (.loopK 202 1100 32 b) s):=by
  have hn:32≤(rd s.M 1100).toNat:=by rw [h.max];decide
  refine run_full I b (State s.M A k m t) h.valid (by decide) (by decide)
    (by decide) (by decide:32 < 2^64) hn ?_ ?_
  · have heq (j:Nat) (hj:8 < j) (h₂:j≠202) :
        rd (entryK 202 1100 (toWord 32) s.M) j=rd s.M j :=
      entryK_frame _ h₂.symm (by unfold cTmp;lia)
    refine ⟨h.congr (inv_entryK h.valid (by decide)) ((size_entryK ..).symm ▸ h.size) heq,
      fun j hj h₂ _ => heq _ hj.1.1 h₂,B,hp,?_⟩
    dsimp only
    rwa [buf_congr _ heq]
  intro n u h₁ hh
  obtain ⟨C,hC,hF⟩:=hh.ok
  have hb:Bounds m (k+32) (t+n) t (t+32) :=
    ⟨by lia,by lia,by lia,by lia,hm,hu,rfl⟩
  obtain ⟨hcfg,hfr,D,hD,hG⟩:=column_run I hh.cfg hb (by lia) hA hC hF
  rw [he]
  let v:=semXIR I (column m k) u
  have heq (j:Nat) (_:8 < j) (h₂:j≠202) :
      rd (decS 202 v).M j=rd v.M j:=rd_decS h₂.symm v
  have hsz:2^34≤(decS 202 v).M.size:=by
    simp only [decS,size_set];exact hcfg.size
  refine ⟨hcfg.congr (inv_decS hcfg.valid (by decide)) hsz heq,?_,D,hD,?_⟩
  · intro j hj h₂ h₃
    exact (heq _ hj.1.1 h₂).trans ((hfr _ hj h₃).trans (hh.saved _ hj h₂ h₃))
  rw [buf_congr _ heq]
  exact hG
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPanelPivot
section SourceFrontCheckRectApply
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
open Quad.Recovery.Masks.Tri.Block
theorem Product.unchanged (h:Product M N w r t c u v) (hc:c+v≤w)
    {i j:Nat} (hj:j < w) (hp:i < r∨r+u≤ i∨j < c∨c+v≤j) :
    buf N w i j=buf M w i j:=by
  apply congrArg scalar
  apply h.frame _ ⟨preserved_cell ..,Or.inr (by have:=cell_lo w i j;lia)⟩
  intro l hl hl' k hk hk' he
  have:=cell_inj hj (by lia) he;lia
theorem trailing (h:Product M N w (t+32) t (t+32) u v)
    (hu:t+32+u=m) (hv:t+32+v=w) :
    Trailing m w t (t+32) (buf M w) (buf N w):=by
  refine ⟨fun p hp j hj => h.unchanged (by lia) hj (Or.inl hp),
    fun p hp hp' j hj => h.unchanged (by lia) (by lia) (by lia),
    fun p hp hp' j hj hj' => h.hit p hp (by lia) j hj (by lia)⟩
theorem leading (h:Product M N (k+32) k t 0 u t) (ht:t+32≤k) :
    Leading k u t (t+32) (buf M (k+32)) (buf N (k+32)):=by
  refine ⟨fun p _ j hj h' => h.unchanged (by lia) hj (by lia),
     fun p hp hp' j hj => h.hit p hp hp' j (by lia) (by lia)⟩
theorem apart_of (h:r+u≤m) (h':c+v≤w)
    (h₀:p < work∨work+m*w≤p):apart w r c u v p:=by
  intro i _ hi j _ hj he
  have:=Nat.mul_le_mul_right w (by lia:i+1≤m)
  rw [Nat.succ_mul] at this
  unfold cell row at he
  lia
def reset (j:Nat):=(j < 1125∨1126 < j)∧(j < 1146∨1148 < j)
theorem forwardPrep (I:Array Word) (h:Setup s.M m w (t+32) t (t+32))
    (hc:rd s.M 1125=toWord (u+2)) (hd:rd s.M 1126=toWord (v+2))
    (he:rd s.M 1124=toWord 2) (hu:u < 2^34) (hv:v < 2^34) :
    let N:=(semXIR I Last.z113.ir s).M
    Inv N∧2^34≤N.size∧rd N 1146=toWord (cell w (t+32) t) ∧
    rd N 1147=toWord (cell w (t+32) (t+32))∧rd N 1148=toWord (cell w t (t+32)) ∧
    rd N 1125=toWord u∧rd N 1126=toWord v ∧ ∀ j,reset j→ rd N j=rd s.M j:=by
  have hs:=h.size
  refine ⟨inv_sem I (by simp +decide [Last.z113,Op.ir,WF]) h.valid,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold reset at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z113,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,h.ptr,h.start_eq,h.end_eq,h.first,hc,hd,he,plusWord,cell,sub_toWord,Nat.add_sub_cancel]
theorem reversePrep (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hl:rd s.M 1109=toWord (row w k)) (ht:rd s.M 1128=toWord t)
    (hd:rd s.M 1126=toWord (v+2)) (he:rd s.M 1124=toWord 2) (hv:v < 2^34) :
    let N:=(semXIR I Last.z152.ir s).M
    Inv N∧2^34≤N.size∧rd N 1146=toWord (cell w k t)∧rd N 1126=toWord v ∧
      ∀ j,j≠1126→j≠1146→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z152,Op.ir,WF]) h,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z152,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hl,ht,hd,he,plusWord,cell,sub_toWord,Nat.add_sub_cancel]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectApply
section SourceFrontCheckRectTrailing
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
open RecursionFast Lvm.X Pivot Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7500
variable {s:St} {i j n m k x p w d r t c u v:Nat} {M N P:Mem}
attribute [local irreducible] scalar semXIR
open Quad.Recovery.Masks.Tri.Block
def productF (w a b:Nat):=XIR.seq Last.z113.ir (launch w 1148 1147 a b)
def productR (w a b:Nat):=XIR.seq Last.z152.ir (launch w 1122 1109 a b)
def held (j:Nat):=keeps j∧reset j
structure Post (M N:Mem) (m w u v:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  rows:rd N 1125=toWord u
  cols:rd N 1126=toWord v
  frame : ∀ j,held j→(j < work∨work + m*w≤j)→ rd N j=rd M j
variable {a b:Nat}
theorem runF (I:Array Word) (h:Setup s.M m w (t+32) t (t+32))
    (hc:rd s.M 1125=toWord (u+2)) (hd:rd s.M 1126=toWord (v+2))
    (he:rd s.M 1124=toWord 2) (hh:rd s.M 1105=16)
    (hu:t+32+u*16=m) (hv:t+32+v*16=w)
    (ha:u≤a) (hb:v≤b) (ha':a < 2^34) (hb':b < 2^34)
    (hcap:row w m+w≤2^34) :
    let N:=(semXIR I (productF w a b) s).M
    Post s.M N m w u v∧Trailing m w t (t+32) (buf s.M w) (buf N w):=by
  obtain ⟨hv₀,hs,hx,hy,hz,hu₀,hv₁,hf⟩:=forwardPrep I h hc hd he (by lia) (by lia)
  have hr:Room w (t+32) t (t+32) (u*16) (v*16) :=
    ⟨le_rfl,by lia,le_of_eq hv,Or.inr le_rfl,by rw [hu];exact hcap⟩
  have ht:=runLaunch I hv₀ hs ((hf _ (by unfold reset;decide)).trans h.width)
    ((hf _ (by unfold reset;decide)).trans hh) hz hy (by decide) (by decide)
    (by decide) hx hr hu₀ hv₁ ha (by lia) hb (by lia)
  rw [productF,semXIR_seq]
  refine ⟨⟨ht.valid,ht.size,?_,?_,?_⟩,?_⟩
  · exact (ht.frame _ (by unfold keeps preserved Desc.outside;decide)
      (apart_of hu.le hv.le (Or.inl (by decide)))).trans hu₀
  · exact (ht.frame _ (by unfold keeps preserved Desc.outside;decide)
      (apart_of hu.le hv.le (Or.inl (by decide)))).trans hv₁
  · exact fun j hj hj' => (ht.frame _ hj.1 (apart_of hu.le hv.le hj')).trans (hf _ hj.2)
  have hh':buf (semXIR I Last.z113.ir s).M w=buf s.M w:=by
    funext i j
    exact congrArg scalar (hf _ (by have:=cell_lo w i j;unfold reset;lia))
  exact hh' ▸ trailing ht hu hv
theorem runR (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hl:rd s.M 1109=toWord (row (k+32) k)) (ht:rd s.M 1128=toWord t)
    (hx:rd s.M 1122=toWord (row (k+32) t)) (hw:rd s.M 1103=toWord (k+32))
    (hc:rd s.M 1125=toWord u) (hd:rd s.M 1126=toWord (v+2))
    (he:rd s.M 1124=toWord 2) (hh:rd s.M 1105=16)
    (hu:t+32≤k) (hv:v*16=t)
    (ha:u≤a) (hb:v≤b) (ha':a < 2^34) (hb':b < 2^34)
    (hcap:row (k+32) (k+u*16)+(k+32)≤2^34) :
    let N:=(semXIR I (productR (k+32) a b) s).M
    Post s.M N (k+u*16) (k+32) u v ∧
    Leading k (u*16) t (t+32) (buf s.M (k+32)) (buf N (k+32)):=by
  obtain ⟨hv₀,hs₀,hz,hv₁,hf⟩:=reversePrep I h hs hl ht hd he (by lia)
  have hr:Room (k+32) k t 0 (u*16) (v*16) :=
    ⟨hu,by lia,by lia,Or.inl (by lia),hcap⟩
  have ht':=runLaunch I hv₀ hs₀ ((hf _ (by decide) (by decide)).trans hw)
    ((hf _ (by decide) (by decide)).trans hh)
    ((hf _ (by decide) (by decide)).trans hx)
    ((hf _ (by decide) (by decide)).trans hl) (by decide) (by decide)
    (by decide) hz hr ((hf _ (by decide) (by decide)).trans hc) hv₁ ha (by lia) hb (by lia)
  rw [productR,semXIR_seq]
  refine ⟨⟨ht'.valid,ht'.size,?_,?_,?_⟩,?_⟩
  · exact (ht'.frame _ (by unfold keeps preserved Desc.outside;decide)
      (apart_of le_rfl hr.right (Or.inl (by decide)))).trans ((hf _ (by decide) (by decide)).trans hc)
  · exact (ht'.frame _ (by unfold keeps preserved Desc.outside;decide)
      (apart_of le_rfl hr.right (Or.inl (by decide)))).trans hv₁
  · intro j hj hj';have hj₀:=hj.2;unfold reset at hj₀
    exact (ht'.frame _ hj.1 (apart_of le_rfl hr.right hj')).trans (hf _ (by lia) (by lia))
  have hh':buf (semXIR I Last.z152.ir s).M (k+32)=buf s.M (k+32):=by
    funext i j
    have:=cell_lo (k+32) i j
    exact congrArg scalar (hf _ (by lia) (by lia))
  rw [hv] at ht'
  exact hh' ▸ leading ht' hu
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Rect
end SourceFrontCheckRectTrailing
section SourceFrontCheckBridgePanels
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
def okCell (j:Nat) :=
  8 < j∧(j < 20∨27 < j)∧(j < 64∨96≤j)∧j≠199 ∧
    (j < 201∨204 < j)∧(j < 512∨1024≤j)∧(j < 1116∨1153 < j∨j=1124)
def noTouch (m w j:Nat):=okCell j∧(j < work∨work+m*w≤j)
def protectedBy (M N:Mem) (m w:Nat) :=
  ∀ j,noTouch m w j→ rd N j=rd M j
theorem okHeld (h:okCell j):held j:=by
  unfold okCell at h;unfold held keeps preserved Desc.outside Rect.reset;omega
theorem okExcept (h:okCell j):keepExcept j∧j≠202:=by
  unfold okCell at h;unfold keepExcept kept;lia
theorem lowPc (i:Nat) (hl:1100≤ i) (hu:i < 1116):noTouch m w i:=by
  exact ⟨by unfold okCell;lia,Or.inl (by unfold work;lia)⟩
theorem const_transfer (h:Constants k m M) (hf:protectedBy M N m (k+32)) :
    Constants k m N:=by
  constructor
  all_goals rw [hf _ (lowPc _ (by decide) (by decide))]
  exact h.max
  exact h.zero
  exact h.width
  exact h.step
  exact h.half
  exact h.dim
  exact h.height
  exact h.buf
  exact h.low
  exact h.src
  exact h.dest
  exact h.vals
  exact h.err
structure Geometry (k m:Nat):Prop where
  aligned:16∣k
  pads:16∣m
  len:k≤m
  lim:m < 2^34
  cap:row (k+32) m+(k+32)≤2^34
structure Board (k m t:Nat) (M:Mem):Prop where
  valid:Inv M
  size:2^34≤M.size
  cs:Constants k m M
  one:rd M 1101=1
  ptr:rd M 1122=toWord (row (k+32) t)
  col:rd M 1123=toWord t
  two:rd M 1124=toWord 2
  rows:rd M 1125=toWord ((m-t)/16)
  cols:rd M 1126=toWord ((k+32-t)/16)
theorem prep (I:Array Word) (h:Board k m t s.M) :
    let N:=(semXIR I Last.z28.ir s).M
    Setup N m (k+32) t t (t+32) ∧ ∀ j,(j < 1127∨1129 < j)→ rd N j=rd s.M j:=by
  have hs:=h.size
  have hd:rd s.M 1104=toWord 32:=h.cs.step
  have hr (x:Word):XOp.or.eval x x=x:=BitVec.or_self
  refine ⟨⟨inv_sem I (by simp +decide [Last.z28,Op.ir,WF]) h.valid,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    try intro j hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z28,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,h.ptr,h.col,h.cs.width,h.cs.height,h.cs.max,h.one,hd,hr,plusWord]
  all_goals rfl
def pivots (z:XIR):=XIR.seq Last.z28.ir (.loopK 202 1100 32 z)
def pass (k a b:Nat) (z:XIR):=XIR.seq (pivots z) (productF (k+32) a b)
structure Good (A:Buf K) (k m t:Nat) (M:Mem):Prop where
  board:Board k m t M
  valid : ∃ B,Reordered m A B∧Forward m (k+32) t t (t+32) B (buf M (k+32))
structure PivotsDone (M N:Mem) (A:Buf K) (k m t:Nat):Prop where
  cfg:Setup N m (k+32) (t+32) t (t+32)
  saved:protectedBy M N m (k+32)
  rows:rd N 1125=rd M 1125
  cols:rd N 1126=rd M 1126
  valid : ∃ B,Reordered m A B∧Forward m (k+32) (t+32) t (t+32) B (buf N (k+32))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBridgePanels
section SourceFrontCheckBridgeStep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
theorem pivots_run (I:Array Word) (z:XIR)
    (he : ∀ s,semXIR I z s=semXIR I (column m k) s)
    (g:Geometry k m) (h:Good A k m t s.M) (hA:Full k m A) (ht:t+32≤k) :
    PivotsDone s.M (semXIR I (pivots z) s).M A k m t:=by
  obtain ⟨hc,hf⟩:=prep I h.board
  obtain ⟨B,hB,hF⟩:=h.valid
  have hw:buf (semXIR I Last.z28.ir s).M (k+32)=buf s.M (k+32):=by
    funext i j
    exact congrArg scalar (hf _ (by have:=cell_lo (k+32) i j;omega))
  have hu:=g.cap;unfold row at hu
  have hP:=panelPivot I z he hc ht g.len g.lim (by omega) hA hB (by rw [hw];exact hF)
  rw [pivots,semXIR_seq]
  refine ⟨hP.cfg,?_,?_,?_,hP.ok⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩:=okExcept hj.1
    have h₃:=hj.1;unfold okCell at h₃
    exact (hP.saved _ h₁ h₂ hj.2).trans (hf _ (by omega))
  all_goals exact (hP.saved _ (by unfold keepExcept kept;decide) (by decide)
    (Or.inl (by decide))).trans (hf _ (by decide))
theorem pass_run (I:Array Word) (z:XIR)
    (he : ∀ s,semXIR I z s=semXIR I (column m k) s)
    (g:Geometry k m) (h:Good A k m t s.M) (hA:Full k m A)
    (ht:t+32≤k) (halign:16∣t)
    (ha:m≤t+32+a*16) (hb:k≤t+b*16) (ha':a < 2^34) (hb':b < 2^34) :
    let N:=(semXIR I (pass k a b z) s).M
    Good A k m (t+32) N∧protectedBy s.M N m (k+32):=by
  have h₁:=pivots_run I z he g h hA ht
  let u:=(m-(t+32))/16
  let v:=(k+32-(t+32))/16
  have hkm:=g.len;have hk:=g.aligned;have hm:=g.pads
  have hc:rd (semXIR I (pivots z) s).M 1125=toWord (u+2) :=
    h₁.rows.trans (h.board.rows.trans (congrArg toWord (by unfold u;lia)))
  have hd:rd (semXIR I (pivots z) s).M 1126=toWord (v+2) :=
    h₁.cols.trans (h.board.cols.trans (congrArg toWord (by unfold v;lia)))
  have hi:noTouch m (k+32) 1124:=by unfold noTouch okCell;exact ⟨by decide,Or.inl (by decide)⟩
  have h₂:=runF I h₁.cfg hc hd ((h₁.saved _ hi).trans h.board.two)
    ((h₁.saved _ (lowPc _ (by decide) (by decide))).trans h.board.cs.half)
    (by unfold u;lia) (by unfold v;lia) (by unfold u;lia:u≤a)
    (by unfold v;lia:v≤b) ha' hb' g.cap
  rw [pass,semXIR_seq]
  obtain ⟨hp,ht'⟩:=h₂
  have hf:protectedBy s.M (semXIR I (productF (k+32) a b) (semXIR I (pivots z) s)).M m (k+32) :=
    fun j hj => (hp.frame _ (okHeld hj.1) hj.2).trans (h₁.saved _ hj)
  refine ⟨⟨⟨hp.valid,hp.size,const_transfer h.board.cs hf,
    (hf _ (lowPc _ (by decide) (by decide))).trans h.board.one,
    ?_,?_,(hf _ hi).trans h.board.two,hp.rows,hp.cols⟩,?_⟩,hf⟩
  · exact (hp.frame _ (by unfold held keeps preserved Desc.outside Rect.reset;decide)
      (Or.inl (by decide))).trans h₁.cfg.ptr
  · exact (hp.frame _ (by unfold held keeps preserved Desc.outside Rect.reset;decide)
      (Or.inl (by decide))).trans h₁.cfg.col
  obtain ⟨B,hB,hF⟩:=h₁.valid
  exact ⟨B,hB,Block.finish hF ht' (by lia) (by lia) _⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBridgeStep
section SourceFrontCheckBridgeLoop
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
theorem protectedBy.trans (h:protectedBy M N m w) (h':protectedBy N P m w) :
    protectedBy M P m w:=fun j hj => (h' _ hj).trans (h _ hj)
theorem Good.advance (h:Good A k m t M) (hv:Inv N) (hs:2^34≤N.size)
    (hf : ∀ j,8 < j→j≠201→ rd N j=rd M j) :
    Good A k m t N∧protectedBy M N m (k+32):=by
  have hf':protectedBy M N m (k+32):=by
    intro j hj;have hl:=hj.1;unfold okCell at hl
    exact hf j (by lia) (by lia)
  refine ⟨⟨⟨hv,hs,const_transfer h.board.cs hf',?_,?_,?_,?_,?_,?_⟩,?_⟩,hf'⟩
  all_goals try rw [hf _ (by decide) (by decide)]
  exact h.board.one
  exact h.board.ptr
  exact h.board.col
  exact h.board.two
  exact h.board.rows
  exact h.board.cols
  have hw:buf N (k+32)=buf M (k+32):=by
    funext i j;have:=cell_lo (k+32) i j
    exact congrArg scalar (hf _ (by lia) (by lia))
  rw [hw];exact h.valid
def band (k a b n:Nat) (z:XIR):=XIR.loopK 201 1100 (toWord n) (pass k a b z)
structure During (M:Mem) (A:Buf K) (k m t j:Nat) (s:St):Prop where
  ok:Good A k m (t+j*32) s.M
  frame:protectedBy M s.M m (k+32)
theorem band_run (I:Array Word) (z:XIR)
    (he : ∀ s,semXIR I z s=semXIR I (column m k) s)
    (g:Geometry k m) (h:Good A k m t s.M) (hA:Full k m A)
    (ht:t+n*32≤k) (halign:16∣t)
    (ha:m≤t+32+a*16) (hb:k≤t+b*16) (ha':a < 2^34) (hb':b < 2^34) :
    During s.M A k m t n (semXIR I (band k a b n z) s):=by
  have hl:=g.len;have hm:=g.lim
  have hn:n≤(rd s.M 1100).toNat:=by
    rw [h.board.cs.max]
    have:(0xffffffffffffffff:Word).toNat=2^64-1:=by decide
    lia
  refine run_full I (pass k a b z) (During s.M A k m t) h.board.valid (by decide)
    (by decide) (by decide) (by lia) hn ?_ ?_
  · have hx:=h.advance (N:=entryK 201 1100 (toWord n) s.M)
      (inv_entryK h.board.valid (by decide)) ((size_entryK ..).symm ▸ h.board.size)
      (fun j hj hj' => entryK_frame _ hj'.symm (by unfold cTmp;lia))
    exact ⟨hx.1,hx.2⟩
  intro j q hj hq
  obtain ⟨hp,hf⟩:=pass_run I z he g hq.ok hA (by lia) (by lia)
    (by lia:m≤t+j*32+32+a*16) (by lia:k≤t+j*32+b*16) ha' hb'
  let y:=semXIR I (pass k a b z) q
  have hs:2^34≤(decS 201 y).M.size:=by
    simp only [decS,size_set];exact hp.board.size
  have hx:=hp.advance (inv_decS hp.board.valid (by decide)) hs
    (fun j _ hj => rd_decS hj.symm _)
  exact ⟨(show t+j*32+32=t+(j+1)*32 by lia) ▸ hx.1,
      hq.frame.trans (hf.trans hx.2)⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBridgeLoop
section SourceFrontCheckBridgeInitial
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
def openIR (k m:Nat):=XIR.blk [.op .or 1122 1108 1108,.const 1123 0,.const 1124 2,
   .const 1125 (toWord (m/16)),.const 1126 (toWord ((k+32)/16))]
def framed (M N:Mem) (m w:Nat) :=
  ∀ j,noTouch m w j→j≠1124→ rd N j=rd M j
theorem framed.thenP (h:framed M N m w) (h':protectedBy N P m w) :
    framed M P m w:=fun j hj hx => (h' _ hj).trans (h _ hj hx)
theorem startup (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hc:Constants k m s.M) (ho:rd s.M 1101=1) :
    let N:=(semXIR I (openIR k m) s).M
    Good (buf s.M (k+32)) k m 0 N∧framed s.M N m (k+32):=by
  have hf (j:Nat) (hj:j < 1122∨1126 < j) :
      rd (semXIR I (openIR k m) s).M j=rd s.M j:=by
    simp (disch:=omega) only [openIR,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hw:buf (semXIR I (openIR k m) s).M (k+32)=buf s.M (k+32):=by
    funext i j;have:=cell_lo (k+32) i j
    exact congrArg scalar (hf _ (by lia))
  have hf':framed s.M (semXIR I (openIR k m) s).M m (k+32):=by
    intro j hj hj'
    have:=hj.1;unfold okCell at this
    exact hf j (by lia)
  have cs:Constants k m (semXIR I (openIR k m) s).M:=by
    constructor
    all_goals rw [hf _ (by decide)]
    exact hc.max
    exact hc.zero
    exact hc.width
    exact hc.step
    exact hc.half
    exact hc.dim
    exact hc.height
    exact hc.buf
    exact hc.low
    exact hc.src
    exact hc.dest
    exact hc.vals
    exact hc.err
  refine ⟨⟨⟨inv_sem I (by simp +decide [openIR,WF,Prim.dst]) h,
    (size_sem ..).symm ▸ hs,cs,(hf _ (by decide)).trans ho,?_,?_,?_,?_,?_⟩,
    _,Reordered.refl,by rw [hw];exact Block.initial _⟩,hf'⟩
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [openIR,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
        hc.buf,XOp.eval,BitVec.or_self,row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero]
  all_goals rfl
def lastFwd:=XIR.seq (openIR 256 352) (band 256 20 16 8 Last.z110.ir)
def middleFwd:=XIR.seq (.seq (openIR 4096 5184) (band 4096 322 256 32 Middle.z137.ir))
  (.seq (band 4096 258 192 32 Middle.z137.ir) (.seq
    (band 4096 194 128 32 Middle.z137.ir) (band 4096 130 64 32 Middle.z137.ir)))
theorem lastFwd_eq:Last.z130.ir=lastFwd:=rfl
theorem middleFwd_eq:Middle.z184.ir=middleFwd:=rfl
structure Fwd (M N:Mem) (k m:Nat):Prop where
  board:Board k m k N
  frame:framed M N m (k+32)
  result : ∃ B,Reordered m (buf M (k+32)) B ∧
    Forward m (k+32) k k (k+32) B (buf N (k+32))
theorem last_geometry:Geometry 256 352:=by constructor <;> decide
theorem middle_geometry:Geometry 4096 5184:=by constructor <;> decide
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBridgeInitial
section SourceFrontCheckBridgeForward
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
theorem last_forward (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hc:Constants 256 352 s.M) (ho:rd s.M 1101=1)
    (hA:Full 256 352 (buf s.M (256+32))) :
    Fwd s.M (semXIR I Last.z130.ir s).M 256 352:=by
  obtain ⟨hg,hf⟩:=startup I h hs hc ho
  have hw:=band_run I Last.z110.ir (last_shape I) last_geometry hg hA
    (n:=8) (a:=20) (b:=16) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [lastFwd_eq,lastFwd,semXIR_seq]
  exact ⟨hw.ok.board,hf.thenP hw.frame,hw.ok.valid⟩
theorem middle_forward (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hc:Constants 4096 5184 s.M) (ho:rd s.M 1101=1)
    (hA:Full 4096 5184 (buf s.M (4096+32))) :
    Fwd s.M (semXIR I Middle.z184.ir s).M 4096 5184:=by
  obtain ⟨hg,hf⟩:=startup I h hs hc ho
  have h₁:=band_run I Middle.z137.ir (middle_shape I) middle_geometry hg hA
    (n:=32) (a:=322) (b:=256) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂:=band_run I Middle.z137.ir (middle_shape I) middle_geometry h₁.ok hA
    (n:=32) (a:=258) (b:=192) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃:=band_run I Middle.z137.ir (middle_shape I) middle_geometry h₂.ok hA
    (n:=32) (a:=194) (b:=128) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄:=band_run I Middle.z137.ir (middle_shape I) middle_geometry h₃.ok hA
    (n:=32) (a:=130) (b:=64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [middleFwd_eq,middleFwd,semXIR_seq,semXIR_seq,semXIR_seq,semXIR_seq]
  exact ⟨h₄.ok.board,(((hf.thenP h₁.frame).thenP h₂.frame).thenP h₃.frame).thenP h₄.frame,h₄.ok.valid⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBridgeForward
section SourceFrontCheckBackProduct
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
variable {y:Nat}
theorem address (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hy:rd s.M 1131=toWord y) (hi:rd s.M 1123=toWord i) :
    let N:=(semXIR I Last.z30.ir s).M
    Inv N∧2^34≤N.size∧rd N 1133=toWord (y+i) ∧
      ∀ j,j≠1133→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z30,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,fun _ hj => by simp only [Last.z30,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne hj.symm]⟩
  simp only [Last.z30,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self
    (by lia:1133 < s.M.size),hy,hi,plusWord]
def backProduct:=XIR.seq Last.z141.ir Last.z142.ir
theorem backProduct_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hy:rd s.M 1131=toWord y) (hi:rd s.M 1123=toWord i)
    (hl:65536≤y) (hu:y+i < 2^34) :
    let N:=(semXIR I backProduct s).M
    Inv N∧2^34≤N.size∧rd N (y+i)=rd N 1139 ∧
    scalar (rd N 1139)=scalar (rd s.M (y+i)) * scalar (rd s.M 1144) ∧
    ∀ j,8 < j→j≠1133→j≠1139→j≠y+i→ rd N j=rd s.M j:=by
  obtain ⟨hv₀,hs₀,hp,hf₀⟩:=address I hv hs hy hi
  obtain ⟨hvi,hsi,he,hf⟩:=productCell_run I hv₀ hs₀ (a:=1139) (b:=1144) (d:=1139)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hu hp
  let q:=semXIR I (productCell 1139 1139 1144 1133) (semXIR I Last.z30.ir s)
  have ht:rd q.M 1133=toWord (y+i):=(hf _ (by decide) (by decide) (by decide)).trans hp
  obtain ⟨hz,hg,hvg⟩:=store_sem I q hvi (v:=1139) (by decide) (by decide) ht
    (by unfold regs;lia) (by lia) (hu.trans_le hsi)
  have hsz:2^34≤(semXIR I (.store 1133 1139) q).M.size:=(size_sem ..).symm ▸ hsi
  rw [backProduct,Last.z141,Op.ir,semXIR_seq,semXIR_seq,scale_back,
    show Last.z142.ir = .store 1133 1139 by rfl]
  refine ⟨hvg,hsz,?_,?_,?_⟩
  · exact hz.trans (hg _ (by lia) (by decide)).symm
  · rw [hg _ (by lia) (by decide),he,hf₀ _ (by lia),hf₀ _ (by decide)]
  intro j hj h₁ h₂ h₃
  exact (hg j h₃ (by unfold cTmp;lia)).trans ((hf _ hj h₂ h₂).trans (hf₀ _ h₁))
theorem backStart (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord x) (hy:rd s.M 1131=toWord y)
    (ht:rd s.M 1128=toWord t) :
    let N:=(semXIR I Last.z143.ir s).M
    Inv N∧2^34≤N.size∧rd N 1135=toWord (x+t)∧rd N 1140=toWord (y+t) ∧
    ∀ j,j≠1135→j≠1140→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z143,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z143,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hy,ht,plusWord]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackProduct
section SourceFrontCheckBackRow
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
variable {y:Nat}
theorem backShape (I:Array Word) (s:St) :
    semXIR I Last.z146.ir s =
    semXIR I Last.z36.ir (semXIR I span31 (semXIR I Last.z143.ir (semXIR I backProduct s))):=by
  simp only [Last.z146,Last.z145,Last.z144,Last.z102,Op.ir,semXIR_seq,backProduct]
  rfl
theorem backRow (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord x) (hy:rd s.M 1131=toWord y)
    (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hc:rd s.M 1145=toWord (i-t)) (hw:rd s.M 1103=toWord w)
    (ht:rd s.M 1128=toWord t)
    (hn:i-t≤31) (hl:65536≤x) (hsep:x+w≤y) (hu:y+w≤2^34)
    (he:t≤ i) (he':i < w) :
    let N:=(semXIR I Last.z146.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (y+w) ∧
    scalar (rd N (y+i))=scalar (rd s.M (y+i)) * scalar (rd s.M 1144) ∧
    (∀ c,t≤c→c < i→scalar (rd N (y+c))=scalar (rd s.M (y+c)) -
      scalar (rd N (y+i)) * scalar (rd s.M (x+c))) ∧
    ∀ j,rowKeeper j→j≠1133→(j < y+t∨y+i < j)→ rd N j=rd s.M j:=by
  have yl:=hl.trans ((Nat.le_add_right _ _).trans hsep)
  have yhi:=yl.trans (Nat.le_add_right y i)
  have ylt: y+i<2^34:=(Nat.add_lt_add_left he' y).trans_le hu
  have yend:y+t+(i-t)=y+i:=by rw [Nat.add_assoc,Nat.add_sub_of_le he]
  have xend:x+t+(i-t)=x+i:=by rw [Nat.add_assoc,Nat.add_sub_of_le he]
  obtain ⟨hv₀,hs₀,hz,hea,hf⟩:=backProduct_run I hv hs hy hi yl ylt
  obtain ⟨hvi,hsi,hp,hq,hf'⟩:=backStart I hv₀ hs₀
    ((hf _ (by decide) (by decide) (by decide) (high_ne yhi |>.symm)).trans hx)
    ((hf _ (by decide) (by decide) (by decide) (high_ne yhi |>.symm)).trans hy)
    ((hf _ (by decide) (by decide) (by decide) (high_ne yhi |>.symm)).trans ht)
  have hold (j:Nat) (hj:rowKeeper j) (hj':j≠1133) (hp':j≠y+i) :
      rd (semXIR I Last.z143.ir (semXIR I backProduct s)).M j=rd s.M j:=by
    obtain ⟨h8,_,_,h35,h39,h40,_,_⟩:=hj
    exact (hf' _ h35 h40).trans (hf _ h8 hj' h39 hp')
  have low (j:Nat) (hj:rowKeeper j) (hj':j≠1133) (hl':j < 65536) :=
    hold j hj hj' (Nat.ne_of_lt (hl'.trans_le yhi))
  obtain ⟨hv',hs',hptr,hg,hg'⟩:=scale_next I hvi hsi hp hq
    ((low _ (by unfold rowKeeper;decide) (by decide) (by decide)).trans hc)
    ((low _ (by unfold rowKeeper;decide) (by decide) (by decide)).trans ho)
    ((hf' _ (by decide) (by decide)).trans
      ((hf _ (by decide) (by decide) (by decide) (high_ne yhi |>.symm)).trans hy))
    ((low _ (by unfold rowKeeper;decide) (by decide) (by decide)).trans hw)
    hn (hl.trans (Nat.le_add_right _ _))
    (by rw [xend];exact ((Nat.add_le_add_left he'.le _).trans hsep).trans (Nat.le_add_right _ _))
    (by rw [yend];exact ylt.le)
  rw [backShape]
  refine ⟨hv',hs',hptr,?_,?_,?_⟩
  · rw [hg' _ (high_row yhi) (Or.inr yend.le),hf' _ (high_ne yhi) (high_ne yhi),hz,hea]
  · intro c hc' hec
    have yc:=yl.trans (Nat.le_add_right y c)
    have xc:=hl.trans (Nat.le_add_right x c)
    have xy: x+c<y:=(Nat.add_lt_add_left (hec.trans he') x).trans_le hsep
    have h:=hg (c-t) (by clear * - hc' hec; omega)
    rw [show y+t+(c-t)=y+c by lia,show x+t+(c-t)=x+c by lia,
      hold _ (high_row yc) (high_ne yc) (Nat.ne_of_lt (Nat.add_lt_add_left hec y)),
      hold (x+c) (high_row xc) (high_ne xc) (Nat.ne_of_lt (xy.trans_le (Nat.le_add_right y i))),
      hf' 1139 (by decide) (by decide)] at h
    rw [hg' (y+i) (high_row yhi) (Or.inr yend.le),hf' _ (high_ne yhi) (high_ne yhi),hz]
    exact h
  intro j hj hj' hk
  have hle:y+t≤y+i:=Nat.add_le_add_left he y
  exact (hg' j hj (hk.imp id (fun h => yend.le.trans h.le))).trans
    (hold _ hj hj' (hk.elim (fun h => Nat.ne_of_lt (h.trans_le hle)) Nat.ne_of_gt))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackRow
section SourceFrontCheckBackSweep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
def ranges (w k n i t j:Nat) := ∀ p,k≤p→p < k+n →
  j < row w p+t∨row w p+i < j
def fixedReg (j:Nat):=rowKeeper j∧j≠1133∧j≠203
structure Back (M:Mem) (k i t:Nat) (n:Nat) (q:St):Prop where
  valid:Inv q.M
  size:2^34≤q.M.size
  ptr:rd q.M 1131=toWord (row (k+32) (k+n))
  action:Scale k n i t (buf M (k+32)) (buf q.M (k+32))
  frame : ∀ j,fixedReg j→ ranges (k+32) k n i t j→ rd q.M j=rd M j
abbrev backIR (r:Nat):=XIR.loopK 203 1100 (toWord r) Last.z146.ir
variable {q:St}
theorem Back.low (h:Back M k i t n q) (hj:fixedReg j) (hl:j < 65536) :
    rd q.M j=rd M j:=by
  apply h.frame _ hj
  intro l _ _
  have:=row_le (k+32) l
  lia
theorem Back.next (h:Back M k i t n q) (hi:i < k) :
    rd q.M (row (k+32) (k+n)+c)=rd M (row (k+32) (k+n)+c):=by
  have:=row_le (k+32) (k+n)
  have hc:65536≤row (k+32) (k+n)+c:=cell_lo (k+32) (k+n) c
  apply h.frame _ ⟨high_row hc,high_ne hc,high_ne hc⟩
  intro l _ hl
  have:=sep_row (k+32) hl
  lia
theorem backSweep (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hx:rd s.M 1122=toWord (row (k+32) i)) (hy:rd s.M 1131=toWord (row (k+32) k))
    (hi:rd s.M 1123=toWord i) (ho:rd s.M 1101=1)
    (hc:rd s.M 1145=toWord (i-t)) (hw:rd s.M 1103=toWord (k+32))
    (ht:rd s.M 1128=toWord t) (hmax:rd s.M 1100=0xffffffffffffffff)
    (hd:scalar (rd s.M 1144)=buf s.M (k+32) i i)
    (hn:i-t≤31) (hg:Geometry k (k+r))
    (he:t≤ i) (he':i < k) :
    Back s.M k i t r (semXIR I (backIR r) s):=by
  have hu:=hg.lim
  have hr:r≤(rd s.M 1100).toNat:=by
    rw [hmax,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide]
    omega
  refine run_full I Last.z146.ir (Back s.M k i t)
    hv (by decide) (by decide) (by decide) (by omega) hr ?_ ?_
  · refine ⟨inv_entryK hv (by decide),?_,?_,⟨?_,by intros;omega,by intros;omega⟩,?_⟩
    · rw [size_entryK];exact hs
    · rw [entryK_frame _ (by decide) (by decide)];exact hy
    · intro p hp c hc _
      have:=cell_lo (k+32) p c
      exact congrArg scalar (entryK_frame _ (by omega) (by unfold cTmp;omega))
    intro j hj _
    exact entryK_frame _ hj.2.2.symm (by unfold cTmp;have:=hj.1.1;omega)
  intro n q hn' h
  have hcap:=hg.cap;unfold row at hcap
  obtain ⟨hv',hs',hp',ha,hb,hf⟩:=backRow I h.valid h.size
    ((h.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans hx) h.ptr
    ((h.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans hi)
    ((h.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans ho)
    ((h.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans hc)
    ((h.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans hw)
    ((h.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans ht)
    hn (row_le ..) (sep_row _ (by omega)) (row_bound (by omega:work+(k+r)*(k+32)≤2^34)
      (by omega)) he (by omega)
  let res:=decS 203 (semXIR I Last.z146.ir q)
  have hold (p c:Nat) (hc':c < k+32)
      (ho:p≠k+n∨c < t∨i < c) :
      buf res.M (k+32) p c=buf q.M (k+32) p c:=by
    have:=row_le (k+32) p
    suffices hr:row (k+32) p+c < row (k+32) (k+n)+t ∨
        row (k+32) (k+n)+i < row (k+32) p+c by
      unfold buf cell res;rw [rd_decS (by omega),hf _
        (high_row (this.trans (Nat.le_add_right _ c))) (high_ne (this.trans (Nat.le_add_right _ c))) hr]
    by_cases hp:p=k+n
    · subst p;omega
    have:=sep_cell (w:=k+32) hp hc'
    unfold cell at this
    omega
  refine ⟨inv_decS hv' (by decide),?_,?_,⟨?_,?_,?_⟩,?_⟩
  · simp only [decS,size_set];exact hs'
  · rw [rd_decS (by decide),hp',show k+(n+1)=k+n+1 by omega,row_next]
  · intro p hp c hc' hcase
    rw [hold _ _ hc' (by omega)]
    by_cases h₀:p=k+n
    · subst p;exact congrArg scalar (h.next he')
    exact h.action.same _ (by omega) _ hc' hcase
  · intro p hp hp'
    by_cases h₀:p=k+n
    · subst p;have:=row_le (k+32) (k+n)
      unfold buf cell
      rw [rd_decS (by omega),ha,h.next he',
        h.low (by unfold fixedReg rowKeeper;decide) (by decide),hd]
      rfl
    rw [hold _ _ (by omega) (by omega)]
    exact h.action.diag _ hp (by omega)
  · intro p hp hp' c hc₀ hc₁
    by_cases h₀:p=k+n
    · subst p;have:=row_le (k+32) (k+n)
      have hpiv:=h.action.same i (by omega) c (by omega) (by omega)
      unfold buf cell at hpiv ⊢
      rw [rd_decS (by omega),rd_decS (by omega),hb _ hc₀ hc₁,h.next he',hpiv]
    rw [hold _ _ (by omega) (by omega),hold _ i (by omega) (by omega)]
    exact h.action.step p hp (by omega) c hc₀ hc₁
  intro j hj hr'
  rw [rd_decS hj.2.2.symm,hf _ hj.1 hj.2.1 (hr' _ (by omega) (by omega)),
    h.frame _ hj (fun l hl hl' => hr' l hl (by omega))]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackSweep
section SourceFrontCheckBackPivot
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
variable {e:Nat}
structure RConfig (k r i e:Nat) (M:Mem):Prop where
  valid:Inv M
  size:2^34≤M.size
  cs:Constants k (k+r) M
  one:rd M 1101=1
  ptr:rd M 1122=toWord (row (k+32) i)
  col:rd M 1123=toWord i
  two:rd M 1124=toWord 2
  rows:rd M 1125=toWord (r/16)
  cols:rd M 1126=toWord (e/16)
def scratch (j:Nat):=j < 1122∨1123 < j∧j≠1131∧j≠1135∧j≠1144∧j≠1145
def backPrep:=XIR.seq Last.z136.ir Last.z137.ir
theorem backPrep_run (I:Array Word) (h:RConfig k r (i+1) e s.M)
    (hg:Geometry k (k+r)) (hi:i < k) (ht:t≤ i) (he:rd s.M 1128=toWord t) :
    let N:=(semXIR I backPrep s).M
    Inv N∧2^34≤N.size∧rd N 1122=toWord (row (k+32) i) ∧
    rd N 1131=toWord (row (k+32) k)∧rd N 1123=toWord i ∧
    rd N 1145=toWord (i-t)∧rd N 1144=rd s.M (cell (k+32) i i) ∧
    ∀ j,scratch j→ rd N j=rd s.M j:=by
  have hs:=h.size
  have ho:rd s.M 1101=toWord 1:=h.one
  have hr (x:Word):XOp.or.eval x x=x:=BitVec.or_self
  have hm:=hg.lim
  have hcap:=hg.cap;unfold row at hcap
  have hl:=row_bound (by omega:work+(k+r)*(k+32)≤2^34) (by omega:i < k+r)
  have hlow:rd s.M 1109=toWord (row (k+32) k):=h.cs.low
  refine ⟨inv_sem I (by simp +decide [backPrep,Last.z136,Last.z134,Last.z135,Last.z137,Op.ir,WF])
    h.valid,(size_sem ..).symm ▸ hs,?_,?_,?_,?_,?_,?_⟩
  all_goals have hread:=row_le (k+32) i
  all_goals
    try intro j hj;unfold scratch at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [backPrep,Last.z136,Last.z134,Last.z135,Last.z137,Op.ir,semXIR,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_self,rd_set_ne,h.ptr,h.col,h.cs.width,ho,hlow,hr,he,row_next,
        sub_toWord,Nat.add_sub_cancel,plusWord,cell,toNat_toWord]
def backward (r:Nat):=XIR.seq Last.z136.ir (.seq Last.z137.ir (backIR r))
theorem last_backward:Last.z149.ir=backward 96:=rfl
theorem middle_backward:Middle.z203.ir=backward 1088:=rfl
def savedBack (j:Nat):=scratch j∧fixedReg j
theorem backAction (I:Array Word) (h:RConfig k r (i+1) e s.M)
    (hg:Geometry k (k+r)) (hi:i < k) (ht:t≤ i) (he:rd s.M 1128=toWord t)
    (hn:i-t≤31) :
    let N:=(semXIR I (backward r) s).M
    Inv N∧2^34≤N.size∧rd N 1122=toWord (row (k+32) i)∧rd N 1123=toWord i ∧
    Scale k r i t (buf s.M (k+32)) (buf N (k+32)) ∧
    ∀ j,savedBack j→(j < work∨work+(k+r)*(k+32)≤j)→ rd N j=rd s.M j:=by
  obtain ⟨hv,hs,hx,hy,hc,ht',hd,hf⟩:=backPrep_run I h hg hi ht he
  have hb:buf (semXIR I backPrep s).M (k+32)=buf s.M (k+32):=by
    funext p c;have:=cell_lo (k+32) p c
    exact congrArg scalar (hf _ (by unfold scratch;lia))
  have h₀:=backSweep I hv hs hx hy hc ((hf _ (by unfold scratch;decide)).trans h.one)
    ht' ((hf _ (by unfold scratch;decide)).trans h.cs.width)
    ((hf _ (by unfold scratch;decide)).trans he) ((hf _ (by unfold scratch;decide)).trans h.cs.max)
    (by rw [hd,hb];rfl) hn hg ht hi
  rw [show semXIR I (backward r) s=semXIR I (backIR r) (semXIR I backPrep s) by
    simp only [backward,backPrep,semXIR_seq]]
  refine ⟨h₀.valid,h₀.size,
    (h₀.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans hx,
    (h₀.low (by unfold fixedReg rowKeeper;decide) (by decide)).trans hc,?_,?_⟩
  · have:=h₀.action
    rw [hb] at this;exact this
  intro j hj hj'
  refine (h₀.frame _ hj.2 ?_).trans (hf _ hj.1)
  intro p _ hp
  have:=sep_row (k+32) hp
  unfold row at this ⊢;lia
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackPivot
section SourceFrontCheckBackApply
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
variable {e:Nat}
theorem RConfig.move (h:RConfig k r i e M)
    (hv:Inv N) (hs:2^34≤N.size)
    (hx:rd N 1122=toWord (row (k+32) j)) (hy:rd N 1123=toWord j)
    (hf:protectedBy M N (k+r) (k+32))
    (hr:rd N 1125=rd M 1125) (hc:rd N 1126=rd M 1126) :
    RConfig k r j e N :=
  ⟨hv,hs,const_transfer h.cs hf,(hf _ (lowPc _ (by decide) (by decide))).trans h.one,hx,hy,
    (hf _ (by unfold noTouch okCell;exact ⟨by decide,Or.inl (by decide)⟩)).trans h.two,
    hr.trans h.rows,hc.trans h.cols⟩
structure Moving (M:Mem) (P:Buf K) (k r i t e:Nat) (N:Mem):Prop where
  cfg:RConfig k r i e N
  saved:protectedBy M N (k+r) (k+32)
  start:rd N 1128=toWord t
  rev:Reverse k r i t e P (buf N (k+32))
theorem Moving.move (h:Moving M A k r i t e P)
    (hv:Inv N) (hs:2^34≤N.size)
    (hf : ∀ j,8 < j→j≠202→ rd N j=rd P j) :
    Moving M A k r i t e N:=by
  have fp:protectedBy P N (k+r) (k+32):=by
    intro j hj;have:=hj.1;unfold okCell at this
    exact hf _ (by lia) (by lia)
  refine ⟨h.cfg.move hv hs ((hf _ (by decide) (by decide)).trans h.cfg.ptr)
    ((hf _ (by decide) (by decide)).trans h.cfg.col) fp
    (hf _ (by decide) (by decide)) (hf _ (by decide) (by decide)),h.saved.trans fp,
    (hf _ (by decide) (by decide)).trans h.start,?_⟩
  rw [buf_congr _ hf];exact h.rev
theorem Moving.step (h:Moving M A k r (i+1) t (t+32) s.M)
    (I:Array Word) (hg:Geometry k (k+r)) (he:t+32≤k)
    (hi:i < t+32) (ht:t≤ i) :
    Moving M A k r i t (t+32) (semXIR I (backward r) s).M:=by
  obtain ⟨hv,hs,hx,hy,ha,hf⟩:=backAction I h.cfg hg (by lia) ht h.start (by lia)
  have fp:protectedBy s.M (semXIR I (backward r) s).M (k+r) (k+32):=by
    intro j hj;have:=hj.1;unfold okCell at this
    exact hf _ (by unfold savedBack scratch fixedReg rowKeeper;omega) hj.2
  exact ⟨h.cfg.move hv hs hx hy fp
    (hf _ (by unfold savedBack scratch fixedReg rowKeeper;decide) (Or.inl (by decide)))
    (hf _ (by unfold savedBack scratch fixedReg rowKeeper;decide) (Or.inl (by decide))),
    h.saved.trans fp,
    (hf _ (by unfold savedBack scratch fixedReg rowKeeper;decide) (Or.inl (by decide))).trans h.start,
    reverse_step h.rev ha ht hi he⟩
theorem at_start (h:RConfig k r (t+32) (t+32) s.M)
    (I:Array Word) (hg:Geometry k (k+r)) (he:t+32≤k)
    (hr:Reverse k r (t+32) t (t+32) A (buf s.M (k+32))) :
    Moving s.M A k r (t+32) t (t+32) (semXIR I Last.z133.ir s).M:=by
  have hm:=hg.lim
  have hs:=h.size
  have hb:rd s.M 1104=toWord 32:=h.cs.step
  have hf (j:Nat) (hj:j≠1128) :
      rd (semXIR I Last.z133.ir s).M j=rd s.M j:=by
    simp only [Last.z133,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne hj.symm]
  have hp:protectedBy s.M (semXIR I Last.z133.ir s).M (k+r) (k+32):=by
    intro j hj;have:=hj.1;unfold okCell at this;exact hf j (by lia)
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z133,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ((hf _ (by decide)).trans h.ptr)
    ((hf _ (by decide)).trans h.col) hp (hf _ (by decide)) (hf _ (by decide)),hp,?_,?_⟩
  · simp (disch:=omega) only [Last.z133,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self,h.col,hb,sub_toWord,Nat.add_sub_cancel]
  have heq:buf (semXIR I Last.z133.ir s).M (k+32)=buf s.M (k+32):=by
    funext p c
    exact congrArg scalar (hf _ (by have:=cell_lo (k+32) p c;lia))
  rw [heq];exact hr
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackApply
section SourceFrontCheckBackPass
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
def descendIR (r:Nat):=XIR.seq Last.z133.ir (.loopK 202 1100 32 (backward r))
def backPass (k r b:Nat):=XIR.seq (descendIR r) (productR (k+32) (r/16) b)
structure RGood (A:Buf K) (k r i:Nat) (M:Mem):Prop where
  cfg:RConfig k r i i M
  rev:Reverse k r i (i-32) i A (buf M (k+32))
theorem descend (I:Array Word) (hg:Geometry k (k+r)) (he:t+32≤k)
    (h:RGood A k r (t+32) s.M) :
    Moving s.M A k r t t (t+32) (semXIR I (descendIR r) s).M:=by
  have hi:=at_start h.cfg I hg he (A:=A) (by simpa only [Nat.add_sub_cancel] using h.rev)
  let q:=semXIR I Last.z133.ir s
  have hn:32≤(rd q.M 1100).toNat:=by
    rw [hi.cfg.cs.max];decide
  have hdr:32 < 2^64:=by decide
  rw [descendIR,semXIR_seq]
  suffices H:Moving s.M A k r (t+32-32) t (t+32)
      (semXIR I (.loopK 202 1100 (toWord 32) (backward r)) q).M by
    rw [Nat.add_sub_cancel] at H
    exact H
  refine run_full I (backward r)
    (fun j a => Moving s.M A k r (t+32-j) t (t+32) a.M)
    hi.cfg.valid (by decide) (by decide) (by decide) hdr hn ?_ ?_
  · exact hi.move (inv_entryK hi.cfg.valid (by decide)) ((size_entryK ..).symm ▸ hi.cfg.size)
      (fun j hj hj' => entryK_frame _ hj'.symm (by unfold cTmp;lia))
  intro n u hn' hu
  change Moving _ _ _ _ (t+32-n) _ _ _ at hu
  rw [show t+32-n=t+32-(n+1)+1 by lia] at hu
  have hp:=hu.step I hg he (by lia) (by lia)
  have hs:2^34≤(decS 202 (semXIR I (backward r) u)).M.size:=by
    simp only [decS,size_set];exact hp.cfg.size
  exact hp.move (inv_decS hp.cfg.valid (by decide)) hs (fun _ _ hj => rd_decS hj.symm _)
theorem backPass_run (I:Array Word) (hg:Geometry k (k+r)) (he:t+32≤k)
    (h:RGood A k r (t+32) s.M) (ht:16∣t)
    (hb:t≤b*16) (hb':b < 2^34) :
    let N:=(semXIR I (backPass k r b) s).M
    RGood A k r t N∧protectedBy s.M N (k+r) (k+32):=by
  have h₀:=descend I hg he h
  have hr:r/16*16=r:=by have:=hg.aligned;have:=hg.pads;lia
  have h₁:=runR I h₀.cfg.valid h₀.cfg.size (k:=k) h₀.cfg.cs.low h₀.start h₀.cfg.ptr
    h₀.cfg.cs.width h₀.cfg.rows (v:=t/16)
    (h₀.cfg.cols.trans (congrArg toWord (by lia))) h₀.cfg.two h₀.cfg.cs.half he
    (by lia) (a:=r/16) (b:=b) le_rfl (by lia) (by have:=hg.lim;lia) hb'
    (by rw [hr];exact hg.cap)
  obtain ⟨hp,ha⟩:=h₁
  have hframe:=hp.frame
  rw [hr] at hframe ha
  have hf:protectedBy (semXIR I (descendIR r) s).M
      (semXIR I (productR (k+32) (r/16) b) (semXIR I (descendIR r) s)).M (k+r) (k+32) :=
    fun j hj => hframe j (okHeld hj.1) hj.2
  rw [backPass,semXIR_seq]
  refine ⟨⟨⟨hp.valid,hp.size,const_transfer h₀.cfg.cs hf,
    (hf _ (lowPc _ (by decide) (by decide))).trans h₀.cfg.one,?_,?_,?_,hp.rows,hp.cols⟩,
    reverse_finish h₀.rev ha (by lia) he _⟩,h₀.saved.trans hf⟩
  · exact (hframe _ (by unfold held keeps preserved Desc.outside Rect.reset;decide)
      (Or.inl (by decide))).trans h₀.cfg.ptr
  · exact (hframe _ (by unfold held keeps preserved Desc.outside Rect.reset;decide)
      (Or.inl (by decide))).trans h₀.cfg.col
  · exact (hf _ (by unfold noTouch okCell;exact ⟨by decide,Or.inl (by decide)⟩)).trans h₀.cfg.two
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackPass
section SourceFrontCheckBackBand
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
theorem RGood.move (h:RGood A k r t M) (hv:Inv N) (hs:2^34≤N.size)
    (hf : ∀ j,8 < j→j≠201→ rd N j=rd M j) :
    RGood A k r t N∧protectedBy M N (k+r) (k+32):=by
  have fp:protectedBy M N (k+r) (k+32):=by
    intro j hj;have:=hj.1;unfold okCell at this
    exact hf _ (by lia) (by lia)
  refine ⟨⟨h.cfg.move hv hs ((hf _ (by decide) (by decide)).trans h.cfg.ptr)
    ((hf _ (by decide) (by decide)).trans h.cfg.col) fp
    (hf _ (by decide) (by decide)) (hf _ (by decide) (by decide)),?_⟩,fp⟩
  have heq:buf N (k+32)=buf M (k+32):=by
    funext p c;have:=cell_lo (k+32) p c
    exact congrArg scalar (hf _ (by lia) (by lia))
  rw [heq];exact h.rev
def backBand (k r b n:Nat):=XIR.loopK 201 1100 (toWord n) (backPass k r b)
structure Return (M:Mem) (A:Buf K) (k r t j:Nat) (s:St):Prop where
  ok:RGood A k r (t-j*32) s.M
  frame:protectedBy M s.M (k+r) (k+32)
theorem backBand_run (I:Array Word) (g:Geometry k (k+r)) (h:RGood A k r t s.M)
    (hn:n*32≤t) (ht:t≤k) (halign:16∣t)
    (hb:t≤32+b*16) (hb':b < 2^34) :
    Return s.M A k r t n (semXIR I (backBand k r b n) s):=by
  have hm:=g.lim
  have hn':n≤(rd s.M 1100).toNat:=by
    rw [h.cfg.cs.max,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide];lia
  refine run_full I (backPass k r b) (Return s.M A k r t) h.cfg.valid (by decide)
    (by decide) (by decide) (by lia) hn' ?_ ?_
  · have hx:=h.move (N:=entryK 201 1100 (toWord n) s.M)
      (inv_entryK h.cfg.valid (by decide)) ((size_entryK ..).symm ▸ h.cfg.size)
      (fun j hj hj' => entryK_frame _ hj'.symm (by unfold cTmp;lia))
    exact ⟨hx.1,hx.2⟩
  intro j q hj hq
  have hu:=hq.ok
  rw [show t-j*32=t-(j+1)*32+32 by lia] at hu
  obtain ⟨hp,hf⟩:=backPass_run I g (by lia) hu (by lia)
    (by lia:t-(j+1)*32≤b*16) hb'
  let y:=semXIR I (backPass k r b) q
  have hs:2^34≤(decS 201 y).M.size:=by
    simp only [decS,size_set];exact hp.cfg.size
  have hx:=hp.move (inv_decS hp.cfg.valid (by decide)) hs
    (fun j _ hj => rd_decS hj.symm _)
  exact ⟨hx.1,hq.frame.trans (hf.trans hx.2)⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackBand
section SourceFrontCheckBackComplete
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
open RecursionFast Lvm.X Pivot Rect Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8200
variable {s:St} {i j n m k x p w d r t c u v a b:Nat} {M N P:Mem} {A B:Buf K}
attribute [local irreducible] scalar semXIR
def backInit (k r:Nat):=XIR.blk [.op .or 1122 1109 1109,.const 1123 (toWord k),
  .const 1125 (toWord (r/16)),.const 1126 (toWord (k/16))]
theorem backInit_run (I:Array Word) (h:Board k (k+r) k s.M) :
    let N:=(semXIR I (backInit k r) s).M
    RGood (buf s.M (k+32)) k r k N∧protectedBy s.M N (k+r) (k+32):=by
  have hs:=h.size
  have hf (j:Nat) (hj:j < 1122∨1126 < j∨j=1124) :
      rd (semXIR I (backInit k r) s).M j=rd s.M j:=by
    simp (disch:=omega) only [backInit,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hp:protectedBy s.M (semXIR I (backInit k r) s).M (k+r) (k+32):=by
    intro j hj;have:=hj.1;unfold okCell at this;exact hf j (by lia)
  have hw:buf (semXIR I (backInit k r) s).M (k+32)=buf s.M (k+32):=by
    funext p c;exact congrArg scalar (hf _ (by have:=cell_lo (k+32) p c;lia))
  refine ⟨⟨⟨inv_sem I (by simp +decide [backInit,WF,Prim.dst]) h.valid,
    (size_sem ..).symm ▸ hs,const_transfer h.cs hp,(hf _ (by decide)).trans h.one,?_,?_,
    (hf _ (by decide)).trans h.two,?_,?_⟩,by rw [hw];exact reverse_start _⟩,hp⟩
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [backInit,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
        h.cs.low,XOp.eval,BitVec.or_self,row]
structure Factors (M N:Mem) (k r:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  frame:framed M N (k+r) (k+32)
  cs:Constants k (k+r) N
  one:rd N 1101=1
  algebra : ∃ B P,Reordered (k+r) (buf M (k+32)) B ∧
    Forward (k+r) (k+32) k k (k+32) B P ∧
    Reverse k r 0 0 0 P (buf N (k+32))
theorem solved (h:Fwd M P k (k+r)) (v:RGood (buf P (k+32)) k r 0 N)
    (hf:protectedBy P N (k+r) (k+32)):Factors M N k r:=by
  obtain ⟨B,hB,hF⟩:=h.result
  exact ⟨v.cfg.valid,v.cfg.size,h.frame.thenP hf,v.cfg.cs,v.cfg.one,
     B,buf P (k+32),hB,hF,v.rev⟩
theorem last_pass (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hc:Constants 256 352 s.M) (ho:rd s.M 1101=1)
    (hA:Full 256 352 (buf s.M (256+32))) :
    Factors s.M (semXIR I Last.z162.ir (semXIR I Last.z130.ir s)).M 256 96:=by
  have hf:=last_forward I h hs hc ho hA
  obtain ⟨hg,hfr⟩:=backInit_run I (k:=256) (r:=96) hf.board
  have hw:=backBand_run I (k:=256) (r:=96) last_geometry hg
    (n:=8) (b:=14) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show Last.z162.ir = .seq (backInit 256 96) (backBand 256 96 14 8) by rfl,semXIR_seq]
  exact solved hf hw.ok (hfr.trans hw.frame)
theorem middle_pass (I:Array Word) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hc:Constants 4096 5184 s.M) (ho:rd s.M 1101=1)
    (hA:Full 4096 5184 (buf s.M (4096+32))) :
    Factors s.M (semXIR I Middle.z222.ir (semXIR I Middle.z184.ir s)).M 4096 1088:=by
  have hf:=middle_forward I h hs hc ho hA
  obtain ⟨hg,hfr⟩:=backInit_run I (k:=4096) (r:=1088) hf.board
  have h₁:=backBand_run I (k:=4096) (r:=1088) middle_geometry hg
    (n:=64) (b:=254) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂:=backBand_run I (k:=4096) (r:=1088) middle_geometry h₁.ok
    (n:=64) (b:=126) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show Middle.z222.ir = .seq (backInit 4096 1088) (.seq
    (backBand 4096 1088 254 64) (backBand 4096 1088 126 64)) by rfl,semXIR_seq,semXIR_seq]
  exact solved hf h₂.ok ((hfr.trans h₁.frame).trans h₂.frame)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.LU
end SourceFrontCheckBackComplete
section SourceFrontCheckCorrectLive
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def locked (j:Nat):=8 < j∧(j < 201∨204 < j)∧(j < 1116∨1177 < j)
def fixed (j:Nat):=locked j∧(j < errors∨errors+32≤j)
structure Live (M:Mem) (k r:Nat) (N:Mem):Prop where
  valid:Inv N
  size:2^34≤N.size
  cs:Constants k (k+r) N
  one:rd N 1101=1
  frame : ∀ j,fixed j→ rd N j=rd M j
theorem Live.move (h:Live M k r N) (hv:Inv P) (hs:2^34≤P.size)
    (hf : ∀ j,fixed j→ rd P j=rd N j):Live M k r P:=by
  refine ⟨hv,hs,?_,(hf _ (by unfold fixed locked errors;decide)).trans h.one,
     fun j hj => (hf _ hj).trans (h.frame _ hj)⟩
  constructor
  all_goals rw [hf _ (by unfold fixed locked errors;decide)]
  exact h.cs.max
  exact h.cs.zero
  exact h.cs.width
  exact h.cs.step
  exact h.cs.half
  exact h.cs.dim
  exact h.cs.height
  exact h.cs.buf
  exact h.cs.low
  exact h.cs.src
  exact h.cs.dest
  exact h.cs.vals
  exact h.cs.err
theorem fixed_cell (w p c:Nat):fixed (cell w p c):=by
  have h:work≤cell w p c:=by unfold cell row;lia
  unfold fixed locked errors work at *;lia
theorem Live.cell (h:Live M k r N) (p c:Nat) :
    rd N (Pivot.cell (k+32) p c)=rd M (Pivot.cell (k+32) p c) :=
  h.frame _ (fixed_cell ..)
theorem Live.bound (h:Live M k r N) (hn:n < 2^64):n≤(rd N 1100).toNat:=by
  rw [h.cs.max,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide];lia
theorem Live.entry (h:Live M k r N) (hc:201≤c) (hc':c≤204) (n:Nat) :
    Live M k r (entryK c 1100 (toWord n) N):=by
  refine h.move (inv_entryK h.valid (by lia)) ((size_entryK ..).symm ▸ h.size) ?_
  intro j hj;unfold fixed locked at hj
  exact entryK_frame _ (by lia) (by unfold cTmp;lia)
theorem Live.after (h:Live M k r s.M) (hc:201≤c) (hc':c≤204) :
    Live M k r (decS c s).M:=by
  refine h.move (inv_decS h.valid (by lia)) ?_ ?_
  · simp only [decS,size_set];exact h.size
  intro j hj;unfold fixed locked at hj
  exact rd_decS (by lia) _
theorem cell_bound (g:Geometry k (k+r)) (hp:p < k+r) (hc:c < k+32) :
    cell (k+32) p c < 2^64:=by
  have h:=cell_end hp hc
  have h':=g.cap;unfold row at h'
  omega
theorem zero_iff (x:Word):x=0↔scalar x=0 :=
  ⟨fun h => h ▸ scalar_zero,fun h => scalar_inj (h.trans scalar_zero.symm)⟩
theorem eq_iff (x y:Word):x=y↔scalar x=scalar y :=
  ⟨congrArg scalar,fun h => scalar_inj h⟩
theorem dup (x:Word):XOp.or.eval x x=x:=BitVec.or_self
theorem mulWord (a b:Nat):XOp.mul.eval (toWord a) (toWord b)=toWord (a*b) :=
  (BitVec.ofNat_mul _ _).symm
theorem xorNull (x y:Word):(x ^^^ y)=0↔scalar x=scalar y:=by
  rw [← eq_iff];exact BitVec.xor_eq_zero_iff
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectLive
section SourceFrontCheckCorrectScan
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def Found (M:Mem) (k r i n:Nat) (N:Mem) :=
  ∃ d < r,∃ a < 32,rd N 1154=toWord d∧rd N 1155=toWord a ∧
    ∀ j < r,∀ l < 32,j < i∨(j=i∧l < n) →
      buf M (k+32) (k+j) (k+l)≠0→buf M (k+32) (k+d) (k+a)≠0
theorem Found.move (h:Found M k r i n N) (hx:rd P 1154=rd N 1154)
    (hy:rd P 1155=rd N 1155):Found M k r i n P:=by
  obtain ⟨d,hd,a,ha,hx',hy',hz⟩:=h
  exact ⟨d,hd,a,ha,hx.trans hx',hy.trans hy',hz⟩
structure Scan (M:Mem) (k r i n:Nat) (N:Mem):Prop where
  live:Live M k r N
  found:Found M k r i n N
  ptr:rd N 1140=toWord (row (k+32) (k+i))
  idx:rd N 1156=toWord i
  x:rd N 1133=toWord (cell (k+32) (k+i) (k+n))
  y:rd N 1157=toWord n
theorem Scan.shift (h:Scan M k r i n N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Scan M k r i n P :=
  ⟨hl,h.found.move (hf _ (by decide)) (hf _ (by decide)),
    (hf _ (by decide)).trans h.ptr,(hf _ (by decide)).trans h.idx,
    (hf _ (by decide)).trans h.x,(hf _ (by decide)).trans h.y⟩
theorem read_scan (I:Array Word) (g:Geometry k (k+r)) (hi:i < r) (hn:n < 32)
    (h:Scan M k r i n s.M) :
    rd (semXIR I Last.z165.ir s).M 1158=rd M (cell (k+32) (k+i) (k+n)):=by
  have hs:=h.live.size
  rw [show Last.z165.ir = .load 1158 1133 by rfl,semXIR,rd_set_self (by lia),
    h.x,toNat_toWord (cell_bound g (by lia) (by lia)),h.live.cell]
theorem scanCell (I:Array Word) (g:Geometry k (k+r)) (hi:i < r) (hn:n < 32)
    (h:Scan M k r i n s.M) :
    Scan M k r i (n+1) (semXIR I Last.z171.ir s).M:=by
  have hs:=h.live.size
  have hv:=inv_sem I (P:=Last.z171.ir)
    (by simp +decide [Last.z171,Last.z170,Last.z169,Last.z168,Last.z167,Last.z166,Last.z165,Op.ir,WF])
    h.live.valid
  have hs':2^34≤(semXIR I Last.z171.ir s).M.size:=(size_sem ..).symm ▸ hs
  have hz:=read_scan I g hi hn h
  have ho:rd s.M 1101=toWord 1:=h.live.one
  by_cases hzero:rd M (cell (k+32) (k+i) (k+n))=0
  · obtain ⟨d,hd,a,ha,hx,hy,hz'⟩:=h.found
    have hnz:buf M (k+32) (k+i) (k+n)=0:=(zero_iff _).mp hzero
    refine ⟨h.live.move hv hs' ?_,⟨d,hd,a,ha,?_,?_,?_⟩,?_,?_,?_,?_⟩
    case refine_4 =>
      intro j hj l hl hp hne
      by_cases he:j=i∧l=n
      · obtain ⟨rfl,rfl⟩:=he;contradiction
      exact hz' _ hj _ hl (by lia) hne
    all_goals
      try intro j hj;unfold fixed locked at hj
      simp only [Last.z171,Last.z170,Last.z168,Op.ir,semXIR_seq,semXIR_ite,hz,hzero,ite_true]
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [Last.z169,Last.z167,Last.z165,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
         rd_set_self,rd_set_ne,hx,hy,h.ptr,h.idx,h.x,h.y,ho,plusWord,cell,add_assoc]
  refine ⟨h.live.move hv hs' ?_,⟨i,hi,n,hn,?_,?_,
    fun _ _ _ _ _ _ => fun h => hzero ((zero_iff _).mpr h)⟩,?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    simp only [Last.z171,Last.z170,Last.z168,Op.ir,semXIR_seq,semXIR_ite,hz,hzero,ite_false]
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z169,Last.z166,Last.z165,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,h.ptr,h.idx,h.x,h.y,ho,dup,plusWord,cell,add_assoc]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectScan
section SourceFrontCheckCorrectLoop
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
theorem useLoop (I:Array Word) (z:XIR) (F:Nat→Mem→Prop)
    (h:F 0 s.M) (hlive : ∀ {j N},F j N→Live M k r N)
    (move : ∀ {j N P},F j N→Live M k r P→(∀ p,1100≤p→ rd P p=rd N p)→F j P)
    (hc:201≤c) (hc':c≤204) (hn:n < 2^64)
    (step : ∀ j q,j < n→F j q.M→F (j+1) (semXIR I z q).M) :
    F n (semXIR I (.loopK c 1100 (toWord n) z) s).M:=by
  have h₀:=hlive h
  refine run_full I z (fun j q => F j q.M) h₀.valid (by lia) (by lia) (by lia)
    hn (h₀.bound hn) ?_ ?_
  · exact move h (h₀.entry hc hc' n)
      (fun p hp => entryK_frame _ (by lia) (by unfold cTmp;lia))
  intro j q hj hq
  have h':=step j q hj hq
  exact move h' ((hlive h').after hc hc') (fun p hp => rd_decS (by lia) _)
structure Scanning (M:Mem) (k r i:Nat) (N:Mem):Prop where
  live:Live M k r N
  found:Found M k r i 0 N
  ptr:rd N 1140=toWord (row (k+32) (k+i))
  idx:rd N 1156=toWord i
theorem Scanning.shift (h:Scanning M k r i N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Scanning M k r i P :=
  ⟨hl,h.found.move (hf _ (by decide)) (hf _ (by decide)),
    (hf _ (by decide)).trans h.ptr,(hf _ (by decide)).trans h.idx⟩
theorem scanPre (I:Array Word) (h:Scanning M k r i s.M) :
    Scan M k r i 0 (semXIR I Last.z164.ir s).M:=by
  have hs:=h.live.size
  refine ⟨h.live.move (inv_sem I (by simp +decide [Last.z164,Op.ir,WF]) h.live.valid)
    ((size_sem ..).symm ▸ hs) ?_,h.found.move ?_ ?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z164,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,h.ptr,h.idx,h.live.cs.dim,cell,plusWord,Nat.add_zero]
  all_goals rfl
theorem scanPost (I:Array Word) (h:Scan M k r i 32 s.M) :
    Scanning M k r (i+1) (semXIR I Last.z173.ir s).M:=by
  have hs:=h.live.size
  have ho:rd s.M 1101=toWord 1:=h.live.one
  have concluded:Found M k r (i+1) 0 s.M:=by
    obtain ⟨d,hd,a,ha,hx,hy,hz⟩:=h.found
    exact ⟨d,hd,a,ha,hx,hy,fun j hj l hl hp => hz j hj l hl (by lia)⟩
  refine ⟨h.live.move (inv_sem I (by simp +decide [Last.z173,Op.ir,WF]) h.live.valid)
    ((size_sem ..).symm ▸ hs) ?_,concluded.move ?_ ?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z173,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,h.ptr,h.idx,h.live.cs.width,ho,plusWord,← add_assoc,row_next]
  all_goals rw [row_next]
theorem scanRow (I:Array Word) (g:Geometry k (k+r)) (hi:i < r)
    (h:Scanning M k r i s.M):Scanning M k r (i+1) (semXIR I Last.z175.ir s).M:=by
  have h₀:=scanPre I h
  have h₁:=useLoop I Last.z171.ir (Scan M k r i) h₀ (fun h => h.live) (fun h => h.shift)
    (c:=202) (n:=32) (by decide) (by decide) (by decide)
    (fun _ _ hn' => scanCell I g hi hn')
  rw [Last.z175,Last.z174,Op.ir,Op.ir,semXIR_seq,semXIR_seq]
  exact scanPost I h₁
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectLoop
section SourceFrontCheckCorrectFound
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def scanIR (r:Nat):=XIR.seq Last.z163.ir (.loopK 201 1100 (toWord r) Last.z175.ir)
theorem scanAll (I:Array Word) (g:Geometry k (k+r)) (hr:0 < r)
    (h:Live M k r s.M):Scanning M k r r (semXIR I (scanIR r) s).M:=by
  have hs:=h.size
  have h₀:Scanning M k r 0 (semXIR I Last.z163.ir s).M:=by
    refine ⟨h.move (inv_sem I (by simp +decide [Last.z163,Op.ir,WF]) h.valid)
      ((size_sem ..).symm ▸ hs) ?_,
      ⟨0,hr,0,by decide,?_,?_,fun j _ l _ hp => by lia⟩,?_,?_⟩
    all_goals
      try intro j hj;unfold fixed locked at hj
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [Last.z163,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
          rd_set_ne,h.cs.low,row,dup,Nat.add_zero]
    all_goals rfl
  rw [scanIR,semXIR_seq]
  exact useLoop I Last.z175.ir (Scanning M k r) h₀ (fun h => h.live)
    (fun h => h.shift) (by decide) (by decide) (by have:=g.lim;lia)
    (fun j _ hj => scanRow I g hj)
def probe (M:Mem) (k:Nat) (d a:Nat):=rd M (cell (k+32) (k+d) (k+a))
def tip (M:Mem) (k:Nat) (j p:Nat):=rd M (cell (k+32) (k+j) p)
def Used (M:Mem) (k r d a:Nat) :=
  d < r∧a < 32 ∧ ∀ l < 32,∀ j < r,scalar (probe M k j l)≠0→scalar (probe M k d a)≠0
structure Anchor (M:Mem) (k r d a:Nat) (N:Mem):Prop where
  live:Live M k r N
  row:rd N 1154=toWord d
  lane:rd N 1155=toWord a
  ptr:rd N 1131=toWord (Pivot.row (k+32) (k+d))
  target:rd N 1159=probe M k d a
theorem Anchor.move (h:Anchor M k r d a N) (hl:Live M k r P)
    (hf : ∀ j,j=1154∨j=1155∨j=1131∨j=1159→ rd P j=rd N j) :
    Anchor M k r d a P:=⟨hl,(hf _ (by decide)).trans h.row,
      (hf _ (by decide)).trans h.lane,(hf _ (by decide)).trans h.ptr,(hf _ (by decide)).trans h.target⟩
theorem victim (k d:Nat):d*(k+32)+row (k+32) k=row (k+32) (k+d):=by
  unfold row;rw [Nat.add_mul k d];lia
theorem locate (I:Array Word) (g:Geometry k (k+r)) (h:Live M k r s.M)
    (hx:rd s.M 1154=toWord d) (hy:rd s.M 1155=toWord a)
    (hd:d < r) (ha:a < 32) :
    Anchor M k r d a (semXIR I Last.z180.ir s).M:=by
  have hs:=h.size
  have hlu:rd s.M 1109=toWord (row (k+32) k):=h.cs.low
  have he:=cell_bound g (by lia:k+d < k+r) (by lia:k+a < k+32)
  have hl:=cell_lo (k+32) (k+d) (k+a)
  have hr:=h.cell (k+d) (k+a)
  have hq:row (k+32) (k+d)+k+a=cell (k+32) (k+d) (k+a):=by rw [cell,add_assoc]
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z180,Last.z178,Last.z179,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z180,Last.z178,Last.z179,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,hx,hy,hlu,h.cs.width,h.cs.dim,plusWord,mulWord,victim,hq,
       toNat_toWord,hr,probe]
def foundIR (r:Nat):=XIR.seq (scanIR r) Last.z180.ir
theorem found (I:Array Word) (g:Geometry k (k+r)) (hr:0 < r)
    (h:Live M k r s.M) :
    ∃ d a,Used M k r d a∧Anchor M k r d a (semXIR I (foundIR r) s).M:=by
  have hscan:=scanAll I g hr h
  obtain ⟨d,hd,a,ha,hx,hy,hz⟩:=hscan.found
  rw [foundIR,semXIR_seq]
  exact ⟨d,a,⟨hd,ha,fun l hl j hj => hz j hj l hl (Or.inl hj)⟩,locate I g hscan.live hx hy hd ha⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectFound
section SourceFrontCheckCorrectCompare
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def comparison:=XIR.blk ((mul 1166 1158 1159 ++ mul 1167 1165 1163)
  ++ [.op .xor 1168 1166 1167])
theorem xorNullEval (a b:Word) :
    XOp.xor.eval a b=0↔scalar a=scalar b:=xorNull a b
theorem comparison_shape:Last.z192.ir=comparison:=rfl
theorem compared (I:Array Word) (h:Live M k r s.M) :
    let N:=(semXIR I Last.z192.ir s).M
    Live M k r N ∧
    (rd N 1168=0↔scalar (rd s.M 1158) * scalar (rd s.M 1159) =
      scalar (rd s.M 1165) * scalar (rd s.M 1163)) ∧
    ∀ j,8 < j→(j < 1166∨1168 < j)→ rd N j=rd s.M j:=by
  have hs:=h.size
  have hv₁:Inv (runPrims (mul 1166 1158 1159) s.M) :=
    inv_runPrims (mul_wf (by decide:4≤1166)) h.valid
  rw [comparison_shape]
  have hf (j:Nat) (hj:8 < j) (hj':j < 1166∨1168 < j) :
      rd (semXIR I comparison s).M j=rd s.M j:=by
    simp only [comparison,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne (by lia:1168≠j),mul_keep (Or.inr hj) (by lia:1167≠j),
      mul_keep (Or.inr hj) (by lia:1166≠j)]
  refine ⟨h.move (inv_sem I (by simp +decide [comparison,mul,WF,Prim.dst]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,hf⟩
  · intro j hj;unfold fixed locked at hj;exact hf _ (by lia) (by lia)
  simp only [comparison,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run]
  rw [rd_set_self (by simp only [size_runPrims];lia)]
  refine (xorNullEval _ _).trans ?_
  have hu:1167 < (runPrims (mul 1166 1158 1159) s.M).size:=by rw [size_runPrims];lia
  have ha:=mul_spec hv₁ hu (by decide:1165≠5) (by decide:1163≠5)
  rw [mul_keep (Or.inr (by decide)) (by decide:1166≠1165),
      mul_keep (Or.inr (by decide)) (by decide:1166≠1163)] at ha
  have hb:=mul_spec h.valid (by lia:1166 < s.M.size)
    (by decide:1158≠5) (by decide:1159≠5)
  have he:scalar (rd (runPrims (mul 1167 1165 1163)
        (runPrims (mul 1166 1158 1159) s.M)) 1166)=_ :=
    (congrArg scalar (mul_keep (Or.inr (by decide)) (by decide:1167≠1166))).trans hb
  exact iff_of_eq (congrArg₂ Eq he ha)
def observed (M:Mem) (k d a p i:Nat) :=
   scalar (tip M k i p) * scalar (probe M k d a) =
     scalar (probe M k i a) * scalar (tip M k d p)
def dataIR:=XIR.seq Last.z190.ir Last.z191.ir
theorem data (I:Array Word) (h:Anchor M k r d a s.M) (g:Geometry k (k+r))
    (hp:p < k) (ha:a < 32) (hi:i < r)
    (hr:rd s.M 1140=toWord (row (k+32) (k+i))) (hj:rd s.M 1161=toWord p) :
    let N:=(semXIR I dataIR s).M
    Live M k r N∧rd N 1158=tip M k i p∧rd N 1165=probe M k i a ∧
    ∀ j,j≠1133→j≠1158→j≠1165→ rd N j=rd s.M j:=by
  have hs:=h.live.size
  have hu:=cell_bound g (by lia:k+i < k+r) (by lia:k+a < k+32)
  have hu':=cell_bound g (by lia:k+i < k+r) (by lia:p < k+32)
  have hl:=cell_lo (k+32) (k+i) (k+a)
  have hl':=cell_lo (k+32) (k+i) p
  have hq:row (k+32) (k+i)+k+a=cell (k+32) (k+i) (k+a):=by rw [cell,add_assoc]
  have hp':row (k+32) (k+i)+p=cell (k+32) (k+i) p:=rfl
  refine ⟨h.live.move (inv_sem I (by simp +decide [dataIR,Last.z190,Last.z191,Last.z187,
    Last.z188,Last.z189,Last.z165,Op.ir,WF]) h.live.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    try intro j hj hj' hj''
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [dataIR,Last.z190,Last.z191,Last.z187,Last.z188,Last.z189,Last.z165,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hr,h.lane,h.live.cs.dim,hj,
        plusWord,hq,hp',toNat_toWord,h.live.cell,tip,probe]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectCompare
section SourceFrontCheckCorrectTest
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def latch (d:Nat):=XIR.ite 1168 (.blk [.const d 0]) Last.z167.ir
theorem latched (I:Array Word) (h:Live M k r s.M)
    (hd:1154≤d) (hd':d < 1177) :
    let N:=(semXIR I (latch d) s).M
    Live M k r N∧(rd N d≠0↔rd s.M d≠0∧rd s.M 1168=0) ∧
    ∀ j,j≠1116→j≠d→ rd N j=rd s.M j:=by
  have hs:=h.size
  have hf (j:Nat) (hj:j≠1116) (hj':j≠d) :
      rd (semXIR I (latch d) s).M j=rd s.M j:=by
    rw [latch,semXIR_ite]
    split <;> simp only [Last.z167,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne hj.symm,rd_set_ne hj'.symm]
  refine ⟨h.move (inv_sem I (by simp +decide [latch,Last.z167,Op.ir,WF,Prim.dst];lia) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,hf⟩
  · intro j hj;unfold fixed locked at hj;exact hf _ (by lia) (by lia)
  rw [latch,semXIR_ite]
  split <;> simp_all only [Last.z167,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
     rd_set_ne (by lia:1116≠d),rd_set_self (show d < s.M.size by lia),
     and_true,ne_eq,not_true_eq_false,and_false]
def intact (j:Nat):=8 < j∧j≠1116∧j≠1133∧j≠1158∧j≠1164∧(j < 1165∨1168 < j)
def testIR:=XIR.seq dataIR (.seq Last.z192.ir (latch 1164))
theorem test_run (I:Array Word) (h:Anchor M k r d a s.M) (g:Geometry k (k+r))
    (hp:p < k) (ha:a < 32) (hi:i < r)
    (hr:rd s.M 1140=toWord (row (k+32) (k+i))) (hj:rd s.M 1161=toWord p)
    (he:rd s.M 1163=tip M k d p) :
    let N:=(semXIR I testIR s).M
    Live M k r N∧(rd N 1164≠0↔rd s.M 1164≠0∧observed M k d a p i) ∧
    ∀ j,intact j→ rd N j=rd s.M j:=by
  obtain ⟨hv,hx,hy,hf⟩:=data I h g hp ha hi hr hj
  obtain ⟨hl,hc,hg⟩:=compared I hv
  obtain ⟨hl',hz,hh⟩:=latched I hl (d:=1164) (by decide) (by decide)
  rw [testIR,semXIR_seq,semXIR_seq]
  refine ⟨hl',?_,?_⟩
  · rw [hz,hc,hx,hy,hf 1159 (by decide) (by decide) (by decide),
      hf 1163 (by decide) (by decide) (by decide),he,h.target,
      hg _ (by decide) (by decide),hf _ (by decide) (by decide) (by decide)]
    rfl
  intro j hj;unfold intact at hj
  exact (hh _ (by lia) (by lia)).trans ((hg _ (by lia) (by lia)).trans
    (hf _ (by lia) (by lia) (by lia)))
def consistent (M:Mem) (k d a p i:Nat) :=
  tip M k d p≠0 ∧ ∀ j < i,observed M k d a p j
structure Test (M:Mem) (k r d a p:Nat) (v w:Word) (i:Nat) (N:Mem):Prop where
  atD:Anchor M k r d a N
  ptr:rd N 1140=toWord (row (k+32) (k+i))
  idx:rd N 1161=toWord p
  ref:rd N 1163=tip M k d p
  flag:rd N 1160=v
  sel:rd N 1162=w
  soFar:rd N 1164≠0↔consistent M k d a p i
variable {v w:Word}
theorem Test.shift (h:Test M k r d a p v w i N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Test M k r d a p v w i P:=by
  refine ⟨h.atD.move hl (fun j hj => hf _ (by lia)),(hf _ (by decide)).trans h.ptr,
    (hf _ (by decide)).trans h.idx,(hf _ (by decide)).trans h.ref,(hf _ (by decide)).trans h.flag,
    (hf _ (by decide)).trans h.sel,?_⟩
  rw [hf _ (by decide),h.soFar]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectTest
section SourceFrontCheckCorrectCheck
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {v w:Word}
theorem inc (I:Array Word) (h:Live M k r s.M)
    (hr:rd s.M 1140=toWord (row (k+32) (k+i))) :
    let N:=(semXIR I Last.z196.ir s).M
    Live M k r N∧rd N 1140=toWord (row (k+32) (k+(i+1))) ∧
      ∀ j,j≠1140→ rd N j=rd s.M j:=by
  have hs:=h.size
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z196,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    try intro j hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z196,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
       rd_set_ne,hr,h.cs.width,plusWord,← add_assoc,row_next]
theorem Test.step (I:Array Word) (g:Geometry k (k+r)) (hp:p < k)
    (ha:a < 32) (hi:i < r) (h:Test M k r d a p v w i s.M) :
    Test M k r d a p v w (i+1) (semXIR I Last.z199.ir s).M:=by
  obtain ⟨h₁,ht,hf⟩:=test_run I h.atD g hp ha hi h.ptr h.idx h.ref
  obtain ⟨h₂,hr,hg⟩:=inc I h₁ ((hf _ (by unfold intact;decide)).trans h.ptr)
  have hh (j:Nat) (hj:intact j) (hx:j≠1140) :
      rd (semXIR I Last.z196.ir (semXIR I testIR s)).M j=rd s.M j :=
    (hg j hx).trans (hf j hj)
  rw [show semXIR I Last.z199.ir s=semXIR I Last.z196.ir (semXIR I testIR s) by
    simp only [Last.z199,Last.z198,Last.z197,Last.z193,Op.ir,semXIR_seq,testIR,dataIR];rfl]
  refine ⟨h.atD.move h₂ (fun j hj => hh _ (by unfold intact;lia) (by lia)),hr,
    (hh _ (by unfold intact;decide) (by decide)).trans h.idx,
    (hh _ (by unfold intact;decide) (by decide)).trans h.ref,
    (hh _ (by unfold intact;decide) (by decide)).trans h.flag,
    (hh _ (by unfold intact;decide) (by decide)).trans h.sel,?_⟩
  rw [hg _ (by decide),ht,h.soFar]
  exact ⟨fun ⟨⟨hx,h₀⟩,hy⟩ => ⟨hx,fun j hj => by
    by_cases he:j=i
    · subst j;exact hy
    exact h₀ _ (by lia)⟩,
    fun ⟨hx,hy⟩ => ⟨⟨hx,fun j hj => hy j (by lia)⟩,hy i (by lia)⟩⟩
theorem testPre (I:Array Word) (g:Geometry k (k+r)) (hd:d < r) (hp:p < k)
    (h:Anchor M k r d a s.M) (hj:rd s.M 1161=toWord p) :
    Test M k r d a p (rd s.M 1160) (rd s.M 1162) 0 (semXIR I Last.z186.ir s).M:=by
  have hs:=h.live.size
  have hf (j:Nat) (hj:j≠1133) (hj':j≠1163) (hj'':j≠1164) (hj₀:j≠1140) :
      rd (semXIR I Last.z186.ir s).M j=rd s.M j:=by
    simp (disch:=omega) only [Last.z186,Last.z185,Last.z184,Last.z183,Last.z182,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hl:=cell_lo (k+32) (k+d) p
  have hu:=cell_bound g (by lia:k+d < k+r) (by lia:p < k+32)
  have hq:row (k+32) (k+d)+p=cell (k+32) (k+d) p:=rfl
  have hlive:=h.live.move (inv_sem I (P:=Last.z186.ir)
      (by simp +decide [Last.z186,Last.z185,Last.z184,Last.z183,Last.z182,Op.ir,WF]) h.live.valid)
    ((size_sem ..).symm ▸ hs)
    (fun j hj => by unfold fixed locked at hj; exact hf _ (by lia) (by lia) (by lia) (by lia))
  have hlo:rd s.M 1109=toWord (row (k+32) k):=h.live.cs.low
  refine ⟨h.move hlive (fun j h' => hf _ (by lia) (by lia) (by lia) (by lia)),
    ?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z186,Last.z185,Last.z184,Last.z183,Last.z182,Op.ir,semXIR,
       runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.ptr,hj,hlo,dup,
       plusWord,hq,toNat_toWord,h.live.cell,tip,Nat.add_zero,consistent]
  all_goals simp
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectCheck
section SourceFrontCheckCorrectSeek
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def selection (M:Mem) (k r d a p:Nat) (v w:Word) :=
    (v=0∧w=toWord k ∧ ∀ j < p,¬consistent M k d a j r) ∨
     (v=1 ∧ ∃ j < p,w=toWord j∧consistent M k d a j r)
structure Seek (M:Mem) (k r d a p:Nat) (N:Mem):Prop where
  base:Anchor M k r d a N
  idx:rd N 1161=toWord p
  chosen:selection M k r d a p (rd N 1160) (rd N 1162)
theorem Seek.shift (h:Seek M k r d a p N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Seek M k r d a p P:=by
  refine ⟨h.base.move hl (fun j hj => hf _ (by lia)),(hf _ (by decide)).trans h.idx,?_⟩
  rw [hf _ (by decide),hf _ (by decide)];exact h.chosen
variable {v w:Word}
theorem testPost (I:Array Word) (h:Test M k r d a p v w r s.M)
    (hc:selection M k r d a p v w) :
    Seek M k r d a (p+1) (semXIR I Last.z205.ir s).M:=by
  have hs:=h.atD.live.size
  have ho:rd s.M 1101=toWord 1:=h.atD.live.one
  have hf (j:Nat) (hj:j≠1116) (hj':j≠1160) (hj'':j≠1161) (hj₀:j≠1162) :
      rd (semXIR I Last.z205.ir s).M j=rd s.M j:=by
    simp only [Last.z205,Last.z203,Op.ir,semXIR_seq,semXIR_ite]
    split <;> simp (disch:=omega) only [Last.z204,Last.z202,Last.z201,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hlive:=h.atD.live.move (inv_sem I (P:=Last.z205.ir)
      (by simp +decide [Last.z205,Last.z204,Last.z203,Last.z202,Last.z201,Op.ir,WF]) h.atD.live.valid)
    ((size_sem ..).symm ▸ hs)
    (fun j hj => by unfold fixed locked at hj; exact hf _ (by lia) (by lia) (by lia) (by lia))
  refine ⟨h.atD.move hlive (fun j h' => hf _ (by lia) (by lia) (by lia) (by lia)),?_,?_⟩
  · simp only [Last.z205,Last.z203,Op.ir,semXIR_seq,semXIR_ite]
    split <;> simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z204,Last.z202,Last.z201,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,
       rd_set_self,h.idx,ho,plusWord]
  simp only [Last.z205,Last.z203,Op.ir,semXIR_seq,semXIR_ite]
  split
  · next he =>
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [Last.z204,Last.z202,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,h.flag,h.sel]
      rcases hc with ⟨hv,hw,hc'⟩|⟨hv,j,hj,hw,hc'⟩
      · refine Or.inl ⟨hv,hw,?_⟩
        intro j hj
        by_cases he':j=p
        · subst j;exact fun hz => h.soFar.mpr hz he
        exact hc' j (by lia)
      · exact Or.inr ⟨hv,j,by lia,hw,hc'⟩
  · next he =>
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [Last.z204,Last.z201,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,
          rd_set_self,h.idx,dup]
      exact Or.inr ⟨rfl,p,by lia,rfl,h.soFar.mp he⟩
def testOne (r:Nat):=XIR.seq Last.z186.ir (.seq (.loopK 202 1100 (toWord r)
  Last.z199.ir) Last.z205.ir)
theorem seekStep (I:Array Word) (g:Geometry k (k+r)) (hd:d < r)
    (ha:a < 32) (hp:p < k) (h:Seek M k r d a p s.M) :
    Seek M k r d a (p+1) (semXIR I (testOne r) s).M:=by
  have h₀:=testPre I g hd hp h.base h.idx
  have h₁:=useLoop I Last.z199.ir
    (Test M k r d a p (rd s.M 1160) (rd s.M 1162)) h₀ (fun h => h.atD.live)
    (fun h => h.shift) (c:=202) (n:=r) (by decide) (by decide) (by have:=g.lim;lia)
    (fun _ _ hi => Test.step I g hp ha hi)
  rw [testOne,semXIR_seq,semXIR_seq]
  exact testPost I h₁ h.chosen
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectSeek
section SourceFrontCheckCorrectLocate
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
def seekInit (k:Nat):=XIR.blk [.const 1160 0,.const 1161 0,.const 1162 (toWord k)]
def seekIR (k r:Nat):=XIR.seq (seekInit k) (.loopK 201 1100 (toWord k) (testOne r))
def searchIR (k r:Nat):=XIR.seq (scanIR r) (.seq Last.z180.ir (seekIR k r))
theorem seekAll (I:Array Word) (g:Geometry k (k+r)) (hd:d < r)
    (ha:a < 32) (h:Anchor M k r d a s.M) :
    Seek M k r d a k (semXIR I (seekIR k r) s).M:=by
  have hs:=h.live.size
  have h₀:Seek M k r d a 0 (semXIR I (seekInit k) s).M:=by
    refine ⟨h.move (h.live.move (inv_sem I (by simp +decide [seekInit,WF,Prim.dst]) h.live.valid)
      ((size_sem ..).symm ▸ hs) ?_) ?_,?_,Or.inl ⟨?_,?_,by intros;lia⟩⟩
    all_goals
      try intro j hj;try unfold fixed locked at hj
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [seekInit,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
    all_goals rfl
  rw [seekIR,semXIR_seq]
  exact useLoop I (testOne r) (Seek M k r d a) h₀ (fun h => h.base.live)
    (fun h => h.shift) (by decide) (by decide) (by have:=g.lim;lia)
    (fun j _ hj => seekStep I g hd ha hj)
theorem last_search:Last.z211.ir=searchIR 256 96:=rfl
theorem middle_search:Middle.z271.ir=searchIR 4096 1088:=rfl
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem aligned (M:Mem) (k:Nat) (D:Fin r) (L:Fin 32) (j:Fin k) :
    consistent M k D.val L.val j.val r↔matching (buf M (k+32)) L D (.inl j):=by
  unfold consistent matching
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨fun he => hz ((zero_iff _).mpr he),fun i => ?_⟩
    have hc:=h _ i.isLt
    unfold observed at hc
    rw [mul_comm] at hc
    exact hc.symm
  · rintro ⟨hz,h⟩
    refine ⟨fun he => hz ((zero_iff _).mp he),fun i hi => ?_⟩
    have hc:=h ⟨i,hi⟩
    unfold observed
    rw [mul_comm]
    exact hc.symm
def flag (z:Fin k ⊕ Fin r):Word :=
  match z with
  | .inl _ => 1
  | .inr _ => 0
structure Pin (M:Mem) (D:Fin r) (z:Fin k ⊕ Fin r) (N:Mem):Prop where
  live:Live M k r N
  row:rd N 1154=toWord D.val
  ptr:rd N 1131=toWord (Pivot.row (k+32) (k+D.val))
  mode:rd N 1160=flag z
  index:rd N 1162=toWord (errorIndex z)
  fallback : ∀ j,z = .inr j→j=D
structure Selected (M:Mem) (D:Fin r) (L:Fin 32) (z:Fin k ⊕ Fin r):Prop where
  nz : ∀ l < 32,∀ j < r,buf M (k+32) (k+j) (k+l)≠0 →
    buf M (k+32) (k+D.val) (k+L.val)≠0
  result:matching (buf M (k+32)) L D z ∨
      (z = .inr D ∧ ∀ p:Fin k,¬matching (buf M (k+32)) L D (.inl p))
theorem searched (I:Array Word) (g:Geometry k (k+r)) (hr:0 < r)
    (h:Live M k r s.M) :
    ∃ (D:Fin r) (L:Fin 32) (z:Fin k ⊕ Fin r),Selected M D L z ∧
       Pin M D z (semXIR I (searchIR k r) s).M:=by
  obtain ⟨d,a,⟨hd,ha,hn⟩,hp⟩:=found I g hr h
  have hs:=seekAll I g hd ha hp
  rw [searchIR,semXIR_seq,semXIR_seq]
  unfold foundIR at hs
  rw [semXIR_seq] at hs
  let D:Fin r:=⟨d,hd⟩
  let L:Fin 32:=⟨a,ha⟩
  rcases hs.chosen with ⟨hv,hw,hn'⟩|⟨hv,j,hj,hw,hj'⟩
  · exact ⟨D,L,.inr D,⟨hn,Or.inr ⟨rfl,fun p hm => hn' p.val p.isLt ((aligned M k D L p).mpr hm)⟩⟩,
      ⟨hs.base.live,hs.base.row,hs.base.ptr,hv,hw,fun j hj => (Sum.inr.inj hj).symm⟩⟩
  · exact ⟨D,L,.inl ⟨j,hj⟩,⟨hn,Or.inl ((aligned M k D L ⟨j,hj⟩).mp hj')⟩,
      ⟨hs.base.live,hs.base.row,hs.base.ptr,hv,hw,fun j hj => nomatch hj⟩⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectLocate
section SourceFrontCheckCorrectInv
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem Pin.move (h:Pin M D z N) (hl:Live M k r P)
    (hf : ∀ j,j=1154∨j=1131∨j=1160∨j=1162→ rd P j=rd N j) :
    Pin M D z P:=⟨hl,(hf _ (by decide)).trans h.row,
      (hf _ (by decide)).trans h.ptr,(hf _ (by decide)).trans h.mode,
      (hf _ (by decide)).trans h.index,h.fallback⟩
theorem loadPivot (I:Array Word) (g:Geometry k (k+r)) (h:Pin M D z s.M) :
    let N:=(semXIR I Last.z216.ir s).M
    Pin M D z N∧scalar (rd N 1169)=col (buf M (k+32)) z D:=by
  have hs:=h.live.size
  have hf (j:Nat) (hj:j≠1135) (hj':j≠1169) :
      rd (semXIR I Last.z216.ir s).M j=rd s.M j:=by
    rw [Last.z216,Op.ir,semXIR_ite]
    split <;> simp (disch:=omega) only [Last.z214,Last.z212,Last.z213,Last.z215,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hlive:=h.live.move (inv_sem I (P:=Last.z216.ir)
      (by simp +decide [Last.z216,Last.z214,Last.z212,Last.z213,Last.z215,Op.ir,WF]) h.live.valid)
    ((size_sem ..).symm ▸ hs)
    (fun j hj => by unfold fixed locked at hj; exact hf _ (by lia) (by lia))
  refine ⟨h.move hlive (fun j h' => hf _ (by lia) (by lia)),?_⟩
  rw [Last.z216,Op.ir,semXIR_ite,h.mode]
  cases z with
  | inl j =>
    have hq:row (k+32) (k+D.val)+j.val=cell (k+32) (k+D.val) j.val:=rfl
    have he:=cell_bound g (by lia:k+D.val < k+r) (by lia:j.val < k+32)
    have hl:=cell_lo (k+32) (k+D.val) j.val
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z214,Last.z212,Last.z213,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,h.ptr,h.index,flag,(by decide:(1:Word)≠0),ite_false,errorIndex,
       plusWord,hq,toNat_toWord,h.live.cell,col,buf]
  | inr j =>
    obtain rfl:=h.fallback j rfl
    simp (disch:=omega) only [Last.z215,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self,flag,ite_true,col,scalar_one]
theorem inversion (I:Array Word) (g:Geometry k (k+r)) (h:Pin M D z s.M) :
    let N:=(semXIR I Last.z223.ir s).M
    Pin M D z N∧scalar (rd N 1170)=(col (buf M (k+32)) z D)⁻¹:=by
  obtain ⟨hp,hp'⟩:=loadPivot I g h
  obtain ⟨hv,hs,he,hf⟩:=invAt_run I hp.live.valid hp.live.size (c:=201) (a:=1169) (d:=1170)
    (by decide) (by decide) (by decide) (by decide) hp.live.cs.max (by decide) (by decide)
  rw [Last.z223,Op.ir,semXIR_seq,repair_inv]
  refine ⟨hp.move (hp.live.move hv hs ?_) ?_,he.trans (congrArg (fun x => x⁻¹) hp')⟩
  · intro j hj;unfold fixed locked at hj
    exact hf j (by lia) (by lia) (by lia) (by lia)
  intro j hj;exact hf j (by lia) (by lia) (by lia) (by lia)
noncomputable def magnitude (M:Mem) (D:Fin r) (z:Fin k ⊕ Fin r) (l:Nat) :=
  scalar (probe M k D.val l) * (col (buf M (k+32)) z D)⁻¹
structure Amps (M:Mem) (D:Fin r) (z:Fin k ⊕ Fin r) (n:Nat) (N:Mem):Prop where
  pin:Pin M D z N
  ptr:rd N 1133=toWord (cell (k+32) (k+D.val) (k+n))
  error:rd N 1171=toWord (errors+n)
  inv:scalar (rd N 1170)=(col (buf M (k+32)) z D)⁻¹
  entries : ∀ j < n,scalar (rd N (errors+j))=magnitude M D z j
theorem Amps.shift (h:Amps M D z i N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Amps M D z i P :=
  ⟨h.pin.move hl (fun j hj => hf _ (by lia)),(hf _ (by decide)).trans h.ptr,
   (hf _ (by decide)).trans h.error,(congrArg scalar (hf _ (by decide))).trans h.inv,
   fun j hj => (congrArg scalar (hf _ (by unfold errors;lia))).trans (h.entries _ hj)⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectInv
section SourceFrontCheckCorrectAmp
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem ampStart (I:Array Word) (g:Geometry k (k+r)) (h:Pin M D z s.M) :
    Amps M D z 0 (semXIR I Last.z224.ir (semXIR I Last.z223.ir s)).M:=by
  obtain ⟨hp,hi⟩:=inversion I g h
  have hs:=hp.live.size
  refine ⟨hp.move (hp.live.move (inv_sem I (by simp +decide [Last.z224,Op.ir,WF]) hp.live.valid)
    ((size_sem ..).symm ▸ hs) ?_) ?_,?_,?_,?_,by intros;lia⟩
  all_goals
    try intro j hj;try unfold fixed locked at hj
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z224,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hp.ptr,hp.live.cs.dim,hp.live.cs.err,dup,plusWord,cell,Nat.add_zero,hi]
theorem ampStore (I:Array Word) (g:Geometry k (k+r)) (hn:n < 32)
    (h:Amps M D z n s.M) :
    let N:=(semXIR I Last.z228.ir (semXIR I Last.z227.ir s)).M
    Live M k r N∧scalar (rd N (errors+n))=magnitude M D z n ∧
    ∀ j,8 < j→j≠1158→j≠errors+n→ rd N j=rd s.M j:=by
  have hu:cell (k+32) (k+D.val) (k+n) < 2^34:=by
    have hf:=g.cap;unfold row at hf
    have:=cell_end (by omega:k+D.val < k+r) (by omega:k+n < k+32);omega
  obtain ⟨hv,hs,he,hf⟩:=productCell_run I h.pin.live.valid h.pin.live.size (a:=1158)
    (b:=1170) (d:=1158) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hu h.ptr
  let q:=semXIR I (productCell 1158 1158 1170 1133) s
  have hz:rd q.M 1171=toWord (errors+n) :=
    (hf _ (by decide) (by decide) (by decide)).trans h.error
  obtain ⟨hx,hg,hv'⟩:=store_sem I q hv (v:=1158) (by decide) (by decide) hz
    (by unfold regs errors;omega) (by unfold errors;omega) ((by unfold errors;omega:errors+n < 2^34).trans_le hs)
  have hs':2^34≤(semXIR I (.store 1171 1158) q).M.size:=(size_sem ..).symm ▸ hs
  have hh (j:Nat) (hj:8 < j) (hj':j≠1158) (hj₀:j≠errors+n) :
      rd (semXIR I (.store 1171 1158) q).M j=rd s.M j :=
    (hg _ hj₀ (by unfold cTmp;omega)).trans (hf _ hj hj' hj')
  rw [show Last.z227.ir=productCell 1158 1158 1170 1133 by rfl,
      show Last.z228.ir = .store 1171 1158 by rfl]
  refine ⟨h.pin.live.move hv' hs' ?_,?_,hh⟩
  · intro j hj;unfold fixed locked at hj;exact hh _ (by omega) (by omega) (by omega)
  rw [hx,he,h.pin.live.cell,h.inv];rfl
theorem incPair (I:Array Word) (h:Live M k r s.M)
    (hx:rd s.M 1171=toWord x) (hy:rd s.M 1133=toWord y) :
    let N:=(semXIR I Last.z229.ir s).M
    Live M k r N∧rd N 1171=toWord (x+1)∧rd N 1133=toWord (y+1) ∧
    ∀ j,j≠1171→j≠1133→ rd N j=rd s.M j:=by
  have hs:=h.size
  have ho:rd s.M 1101=toWord 1:=h.one
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z229,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z229,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
       rd_set_ne,hx,hy,ho,plusWord]
theorem ampCell (I:Array Word) (g:Geometry k (k+r)) (hn:n < 32)
    (h:Amps M D z n s.M):Amps M D z (n+1) (semXIR I Last.z231.ir s).M:=by
  obtain ⟨hl,hw,hf⟩:=ampStore I g hn h
  obtain ⟨hl',hx,hy,hf'⟩:=incPair I hl
    ((hf _ (by decide) (by decide) (by unfold errors;lia)).trans h.error)
    ((hf _ (by decide) (by decide) (by unfold errors;lia)).trans h.ptr)
  have hh (j:Nat) (hj:8 < j) (h₁:j≠1158) (h₂:j≠errors+n)
      (h₃:j≠1171) (h₄:j≠1133):=(hf' _ h₃ h₄).trans (hf _ hj h₁ h₂)
  rw [Last.z231,Last.z230,Op.ir,Op.ir,semXIR_seq,semXIR_seq]
  refine ⟨h.pin.move hl' (fun j hj => hh _ (by lia) (by lia) (by unfold errors;lia)
    (by lia) (by lia)),?_,?_,?_,?_⟩
  · rw [hy,cell,cell];congr 1
  · rw [hx];congr 1
  · rw [hh _ (by decide) (by decide) (by unfold errors;lia) (by decide) (by decide),h.inv]
  intro j hj
  by_cases h₀:j=n
  · subst j;rw [hf' _ (by unfold errors;lia) (by unfold errors;lia),hw]
  rw [hh _ (by unfold errors;lia) (by unfold errors;lia) (by lia)
    (by unfold errors;lia) (by unfold errors;lia)]
  exact h.entries _ (by lia)
theorem amplitude (I:Array Word) (g:Geometry k (k+r)) (h:Pin M D z s.M) :
    Amps M D z 32 (semXIR I Last.z234.ir s).M:=by
  rw [Last.z234,Last.z233,Op.ir,Op.ir,semXIR_seq,semXIR_seq]
  exact useLoop I Last.z231.ir (Amps M D z) (ampStart I g h) (fun h => h.pin.live)
    (fun h => h.shift) (c:=201) (n:=32) (by decide) (by decide) (by decide)
    (fun _ _ hn => ampCell I g hn)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectAmp
section SourceFrontCheckCorrectVerify
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem wordEq (hi:i < 2^64) (hj:j < 2^64) :
    scalar (XOp.eq.eval (toWord i) (toWord j))=if i=j then 1 else 0:=by
  by_cases h:i=j
  · subst j;simp [XOp.eval];exact scalar_one
  have hne:toWord i≠toWord j:=fun e => h (by
    simpa [toNat_toWord hi,toNat_toWord hj] using congrArg BitVec.toNat e)
  simp [XOp.eval,hne,h];exact scalar_zero
theorem fetch (I:Array Word) (g:Geometry k (k+r)) (h:Pin M D z s.M)
    (j:Fin r) (hr:rd s.M 1140=toWord (row (k+32) (k+j.val)))
    (hi:rd s.M 1156=toWord j.val) :
    let N:=(semXIR I Last.z240.ir s).M
    Live M k r N∧scalar (rd N 1173)=col (buf M (k+32)) z j ∧
    ∀ l,l≠1133→l≠1173→ rd N l=rd s.M l:=by
  have hs:=h.live.size
  have hf (l:Nat) (hj:l≠1133) (hj':l≠1173) :
      rd (semXIR I Last.z240.ir s).M l=rd s.M l:=by
    rw [Last.z240,Op.ir,semXIR_ite]
    split <;> simp (disch:=omega) only [Last.z238,Last.z236,Last.z237,Last.z239,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  refine ⟨h.live.move (inv_sem I (P:=Last.z240.ir)
      (by simp +decide [Last.z240,Last.z238,Last.z236,Last.z237,Last.z239,Op.ir,WF]) h.live.valid)
    ((size_sem ..).symm ▸ hs) (fun j hj => by unfold fixed locked at hj; exact hf _ (by lia) (by lia)),
    ?_,hf⟩
  rw [Last.z240,Op.ir,semXIR_ite,h.mode]
  cases z with
  | inl p =>
    have hq:row (k+32) (k+j.val)+p.val=cell (k+32) (k+j.val) p.val:=rfl
    have he:=cell_bound g (by lia:k+j.val < k+r) (by lia:p.val < k+32)
    have hl:=cell_lo (k+32) (k+j.val) p.val
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z238,Last.z236,Last.z237,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,hr,h.index,flag,(by decide:(1:Word)≠0),ite_false,errorIndex,
       plusWord,hq,toNat_toWord,h.live.cell,col,buf]
  | inr p =>
    obtain rfl:=h.fallback p rfl
    have:=g.lim
    simp (disch:=omega) only [Last.z239,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self,flag,ite_true,col,hi,h.row,wordEq,Fin.ext_iff]
def checkMul:=XIR.blk (mul 1158 1158 1173 ++ [.op .xor 1168 1158 1165])
theorem checkEqual (I:Array Word) (h:Live M k r s.M) :
    let N:=(semXIR I Last.z245.ir s).M
    Live M k r N ∧
    (rd N 1168=0↔scalar (rd s.M 1165)=scalar (rd s.M 1158) * scalar (rd s.M 1173)) ∧
    ∀ j,8 < j→j≠1158→j≠1168→ rd N j=rd s.M j:=by
  have hs:=h.size
  rw [show Last.z245.ir=checkMul by rfl]
  have hf (j:Nat) (hj:8 < j) (hj':j≠1158) (hj₀:j≠1168) :
      rd (semXIR I checkMul s).M j=rd s.M j:=by
    simp only [checkMul,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne hj₀.symm,mul_keep (Or.inr hj) hj'.symm]
  refine ⟨h.move (inv_sem I (by simp +decide [checkMul,mul,WF,Prim.dst]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,hf⟩
  · intro j hj;unfold fixed locked at hj;exact hf _ (by lia) (by lia) (by lia)
  simp only [checkMul,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run]
  rw [rd_set_self (by simp only [size_runPrims];lia),xorNullEval,
    mul_keep (Or.inr (by decide)) (by decide:1158≠1165),
    mul_spec h.valid (by lia) (by decide) (by decide),eq_comm]
def checkIR:=XIR.seq Last.z244.ir (.seq checkMul (latch 1172))
theorem loadedPair (I:Array Word) (h:Live M k r s.M)
    (hx:rd s.M 1171=toWord x) (hy:rd s.M 1133=toWord y)
    (hl:65536≤y) (hx':x < 2^64) (hy':y < 2^64) :
    let N:=(semXIR I Last.z244.ir s).M
    Live M k r N∧rd N 1158=rd s.M x∧rd N 1165=rd s.M y ∧
    ∀ j,j≠1158→j≠1165→ rd N j=rd s.M j:=by
  have hs:=h.size
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z244,Last.z243,Last.z191,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_⟩
  all_goals
    try intro j hj;unfold fixed locked at hj
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z244,Last.z243,Last.z191,Op.ir,semXIR,rd_set_self,rd_set_ne,hx,hy,toNat_toWord]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectVerify
section SourceFrontCheckCorrectMatch
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def retained (j:Nat):=8 < j∧j≠1116∧j≠1133∧j≠1158∧j≠1165 ∧
  j≠1168∧j≠1171∧j≠1172
theorem compareLane (I:Array Word) (h:Live M k r s.M)
    (hx:rd s.M 1171=toWord x) (hy:rd s.M 1133=toWord y)
    (hl:65536≤y) (hx':x < 2^64) (hy':y < 2^64) :
    let N:=(semXIR I Last.z251.ir s).M
    Live M k r N∧rd N 1171=toWord (x+1)∧rd N 1133=toWord (y+1) ∧
    (rd N 1172≠0↔rd s.M 1172≠0 ∧
      scalar (rd s.M y)=scalar (rd s.M x) * scalar (rd s.M 1173)) ∧
    ∀ j,retained j→ rd N j=rd s.M j:=by
  obtain ⟨h₀,ha,hb,hf⟩:=loadedPair I h hx hy hl hx' hy'
  obtain ⟨h₁,he,hf'⟩:=checkEqual I h₀
  obtain ⟨h₂,he',hg⟩:=latched I h₁ (d:=1172) (by decide) (by decide)
  have hh (j:Nat) (hj:8 < j) (h₁:j≠1116) (h₂:j≠1172)
      (h₃:j≠1158) (h₄:j≠1168) (h₅:j≠1165) :=
    (hg _ h₁ h₂).trans ((hf' _ hj h₃ h₄).trans (hf _ h₃ h₅))
  obtain ⟨h₃,hx₁,hy₁,hf₁⟩:=incPair I h₂
    ((hh _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx)
    ((hh _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy)
  rw [show Last.z251.ir = .seq Last.z244.ir (.seq Last.z245.ir
    (.seq (latch 1172) Last.z229.ir)) by rfl,semXIR_seq,semXIR_seq,semXIR_seq]
  refine ⟨h₃,hx₁,hy₁,?_,?_⟩
  · rw [hf₁ _ (by decide) (by decide),he',he,ha,hb,
      hf' _ (by decide) (by decide) (by decide),hf _ (by decide) (by decide),
      hf _ (by decide) (by decide)]
  intro j hj;unfold retained at hj
  exact (hf₁ _ (by lia) (by lia)).trans (hh _ (by lia) (by lia)
    (by lia) (by lia) (by lia) (by lia))
def matched (M:Mem) (D:Fin r) (z:Fin k ⊕ Fin r) (i n:Nat) :=
  ∀ j:Fin r,∀ l < 32,j.val < i∨(j.val=i∧l < n) →
    scalar (probe M k j.val l)=magnitude M D z l * col (buf M (k+32)) z j
structure Check (M:Mem) (D:Fin r) (z:Fin k ⊕ Fin r) (i n:Nat) (N:Mem):Prop where
  pin:Pin M D z N
  amp : ∀ j < 32,scalar (rd N (errors+j))=magnitude M D z j
  ptr:rd N 1140=toWord (row (k+32) (k+i))
  idx:rd N 1156=toWord i
  valid:rd N 1172≠0↔matched M D z i n
theorem Check.shift (h:Check M D z i n N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Check M D z i n P:=by
  refine ⟨h.pin.move hl (fun j hj => hf _ (by lia)),
    fun j hj => (congrArg scalar (hf _ (by unfold errors;lia))).trans (h.amp _ hj),
    (hf _ (by decide)).trans h.ptr,(hf _ (by decide)).trans h.idx,?_⟩
  rw [hf _ (by decide),h.valid]
variable {J:Fin r}
structure Checking (M:Mem) (D:Fin r) (z:Fin k ⊕ Fin r) (J:Fin r) (n:Nat) (N:Mem):Prop where
  ok:Check M D z J.val n N
  x:rd N 1171=toWord (errors+n)
  y:rd N 1133=toWord (cell (k+32) (k+J.val) (k+n))
  c:scalar (rd N 1173)=col (buf M (k+32)) z J
theorem Checking.shift (h:Checking M D z J n N) (hl:Live M k r P)
    (hf : ∀ j,1100≤j→ rd P j=rd N j):Checking M D z J n P :=
  ⟨h.ok.shift hl hf,(hf _ (by decide)).trans h.x,(hf _ (by decide)).trans h.y,
    (congrArg scalar (hf _ (by decide))).trans h.c⟩
theorem matchStep (I:Array Word) (g:Geometry k (k+r)) (hn:n < 32)
    (h:Checking M D z J n s.M) :
    Checking M D z J (n+1) (semXIR I Last.z251.ir s).M:=by
  obtain ⟨hl,hx,hy,he,hf⟩:=compareLane I h.ok.pin.live h.x h.y (cell_lo ..)
    (by unfold errors;lia) (cell_bound g (by lia) (by lia))
  refine ⟨⟨h.ok.pin.move hl (fun j hj => hf _ (by unfold retained;omega)),
    fun j hj => (congrArg scalar (hf _ (by unfold retained errors;lia))).trans (h.ok.amp _ hj),
    (hf _ (by unfold retained;decide)).trans h.ok.ptr,(hf _ (by unfold retained;decide)).trans h.ok.idx,
    ?_⟩,?_,?_,(congrArg scalar (hf _ (by unfold retained;decide))).trans h.c⟩
  · rw [he,h.ok.valid,h.ok.amp n hn,h.c,h.ok.pin.live.cell]
    constructor
    · rintro ⟨hprev,hthis⟩ j l hl' hp
      by_cases hj:j=J∧l=n
      · obtain ⟨rfl,rfl⟩:=hj;exact hthis
      exact hprev j l hl' (by simp only [Fin.ext_iff] at hj;lia)
    exact fun hnext => ⟨fun j l hl hp => hnext j l hl (by lia),hnext J n hn (by lia)⟩
  · rw [hx];congr 1
  · rw [hy,cell,cell];congr 1
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectMatch
section SourceFrontCheckCorrectRows
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem matchPre (I:Array Word) (g:Geometry k (k+r)) (J:Fin r)
    (h:Check M D z J.val 0 s.M):Checking M D z J 0 (semXIR I Last.z242.ir s).M:=by
  obtain ⟨hl,hc,hf⟩:=fetch I g h.pin J h.ptr h.idx
  have hs:=hl.size
  have hf' (j:Nat) (hj:j≠1171) (hj':j≠1133) :
      rd (semXIR I Last.z242.ir s).M j=rd (semXIR I Last.z240.ir s).M j:=by
    simp (disch:=omega) only [Last.z242,Last.z241,Op.ir,semXIR,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_ne]
  have hh (j:Nat) (h₁:j≠1171) (h₂:j≠1133) (h₃:j≠1173) :=
    (hf' _ h₁ h₂).trans (hf _ h₂ h₃)
  have hv:Live M k r (semXIR I Last.z242.ir s).M:=by
    rw [Last.z242,Op.ir,semXIR_seq]
    exact hl.move (inv_sem I (by simp +decide [Last.z241,Op.ir,WF]) hl.valid)
      ((size_sem ..).symm ▸ hs) (fun j hj => by unfold fixed locked at hj;rw [Last.z242,Op.ir,semXIR_seq] at hf'; exact hf' j (by lia) (by lia))
  refine ⟨⟨h.pin.move hv (fun j hj => hh _ (by lia) (by lia) (by lia)),
    fun j hj => (congrArg scalar (hh _ (by unfold errors;lia)
      (by unfold errors;lia) (by unfold errors;lia))).trans (h.amp j hj),
    (hh _ (by decide) (by decide) (by decide)).trans h.ptr,
    (hh _ (by decide) (by decide) (by decide)).trans h.idx,?_⟩,?_,?_,
    (congrArg scalar (hf' _ (by decide) (by decide))).trans hc⟩
  · rw [hh _ (by decide) (by decide) (by decide),h.valid]
  all_goals
    rw [Last.z242,Op.ir,semXIR_seq]
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z241,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
       hl.cs.err,hl.cs.dim,hf 1140 (by decide) (by decide),h.ptr,dup,cell,plusWord,Nat.add_zero]
theorem matchPost (I:Array Word) (h:Check M D z i 32 s.M) :
    Check M D z (i+1) 0 (semXIR I Last.z173.ir s).M:=by
  have hs:=h.pin.live.size
  have ho:rd s.M 1101=toWord 1:=h.pin.live.one
  have he:matched M D z i 32↔matched M D z (i+1) 0 :=
    ⟨fun h j l hl hp => h j l hl (by lia),fun h j l hl hp => h j l hl (by lia)⟩
  have hf (j:Nat) (hj:j≠1140) (hj':j≠1156) :
      rd (semXIR I Last.z173.ir s).M j=rd s.M j:=by
    simp (disch:=omega) only [Last.z173,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  refine ⟨h.pin.move (h.pin.live.move (inv_sem I (by simp +decide [Last.z173,Op.ir,WF]) h.pin.live.valid)
    ((size_sem ..).symm ▸ hs) (fun j hj => by unfold fixed locked at hj;exact hf _ (by lia) (by lia)))
    (fun j hj => hf _ (by lia) (by lia)),
    fun j hj => (congrArg scalar (hf _ (by unfold errors;lia) (by unfold errors;lia))).trans
      (h.amp j hj),?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z173,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
       rd_set_ne,h.ptr,h.pin.live.cs.width,plusWord,← add_assoc,row_next]
  · simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z173,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.idx,ho,plusWord]
  rw [hf _ (by decide) (by decide),h.valid,he]
theorem matchRow (I:Array Word) (g:Geometry k (k+r)) (hi:i < r)
    (h:Check M D z i 0 s.M) :
    Check M D z (i+1) 0 (semXIR I Last.z254.ir s).M:=by
  have h₀:=matchPre I g ⟨i,hi⟩ h
  have h₁:=useLoop I Last.z251.ir (Checking M D z ⟨i,hi⟩) h₀ (fun h => h.ok.pin.live)
    (fun h => h.shift) (c:=202) (n:=32) (by decide) (by decide) (by decide)
    (fun _ _ hn => matchStep I g hn)
  rw [Last.z254,Last.z253,Op.ir,Op.ir,semXIR_seq,semXIR_seq]
  exact matchPost I h₁.ok
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectRows
section SourceFrontCheckCorrectDone
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
open RecursionFast Lvm.X Pivot LU Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 8200
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def verifyIR (r:Nat):=XIR.seq Last.z235.ir (.loopK 201 1100 (toWord r) Last.z254.ir)
def correctIR (k r:Nat):=XIR.seq (searchIR k r) (.seq Last.z234.ir (verifyIR r))
theorem last_correct:Last.z258.ir=correctIR 256 96:=rfl
theorem middle_correct:Middle.z318.ir=correctIR 4096 1088:=rfl
theorem matchAll (I:Array Word) (g:Geometry k (k+r)) (h:Amps M D z 32 s.M) :
    Check M D z r 0 (semXIR I (verifyIR r) s).M:=by
  have hs:=h.pin.live.size
  have hf (j:Nat) (hj:j≠1140) (hj':j≠1156) (hj'':j≠1172) :
      rd (semXIR I Last.z235.ir s).M j=rd s.M j:=by
    simp (disch:=omega) only [Last.z235,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have h₀:Check M D z 0 0 (semXIR I Last.z235.ir s).M:=by
    refine ⟨h.pin.move (h.pin.live.move
      (inv_sem I (by simp +decide [Last.z235,Op.ir,WF]) h.pin.live.valid)
      ((size_sem ..).symm ▸ hs)
      (fun j hj => by unfold fixed locked at hj;exact hf _ (by lia) (by lia) (by lia)))
      (fun j hj => hf _ (by lia) (by lia) (by lia)),
      fun j hj => (congrArg scalar (hf _ (by unfold errors;lia)
        (by unfold errors;lia) (by unfold errors;lia))).trans (h.entries j hj),?_,?_,?_⟩
    all_goals
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [Last.z235,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
          rd_set_ne,h.pin.live.cs.low,row,dup,Nat.add_zero]
    all_goals first | rfl | exact ⟨fun _ _ _ _ h => by lia,fun _ => by decide⟩
  rw [verifyIR,semXIR_seq]
  exact useLoop I Last.z254.ir (fun i N => Check M D z i 0 N) h₀ (fun h => h.pin.live)
    (fun h => h.shift) (by decide) (by decide) (by have:=g.lim;lia)
    (fun j _ hj => matchRow I g hj)
structure Verified (M:Mem) (D:Fin r) (L:Fin 32) (z:Fin k ⊕ Fin r) (N:Mem):Prop where
  pin:Pin M D z N
  amp : ∀ j < 32,scalar (rd N (errors+j))=magnitude M D z j
  choice:Choice (buf M (k+32)) L D z (magnitude M D z)
  accepted:rd N 1172≠0↔matchesAll (buf M (k+32)) z (magnitude M D z)
theorem certified (I:Array Word) (g:Geometry k (k+r)) (hr:0 < r)
    (h:Inv s.M) (hs:2^34≤s.M.size) (hc:Constants k (k+r) s.M)
    (ho:rd s.M 1101=1) :
    ∃ (D:Fin r) (L:Fin 32) (z:Fin k ⊕ Fin r),
      Verified s.M D L z (semXIR I (correctIR k r) s).M:=by
  obtain ⟨D,L,z,hsel,hp⟩:=searched I g hr (s:=s) (M:=s.M)
    ⟨h,hs,hc,ho,fun _ _ => rfl⟩
  have h':=matchAll I g (amplitude I g hp)
  rw [correctIR,semXIR_seq,semXIR_seq]
  refine ⟨D,L,z,h'.pin,h'.amp,⟨hsel.nz,hsel.result,fun _ _ => rfl⟩,?_⟩
  rw [h'.valid]
  exact ⟨fun h l hl j => h j l hl (Or.inl j.isLt),fun h j l hl _ => h l hl j⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Correct
end SourceFrontCheckCorrectDone
section SourceFrontCheckSolveContext
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
structure Config (k r:Nat) (M:Mem):Prop where
  valid:Inv M
  size:2^34≤M.size
  cs:Constants k (k+r) M
  one:rd M 1101=1
theorem Config.move (h:Config k r M) (hv:Inv N) (hs:2^34≤N.size)
    (hf : ∀ j,1100≤j→j≤1113→ rd N j=rd M j):Config k r N:=by
  refine ⟨hv,hs,?_,(hf _ (by decide) (by decide)).trans h.one⟩
  constructor
  all_goals rw [hf _ (by decide) (by decide)]
  exact h.cs.max
  exact h.cs.zero
  exact h.cs.width
  exact h.cs.step
  exact h.cs.half
  exact h.cs.dim
  exact h.cs.height
  exact h.cs.buf
  exact h.cs.low
  exact h.cs.src
  exact h.cs.dest
  exact h.cs.vals
  exact h.cs.err
theorem Config.start (h:Config k r M) (hc:201≤c) (hc':c≤204) (d n:Nat) :
    Config k r (entryK c d (toWord n) M) :=
  h.move (inv_entryK h.valid (by lia)) ((size_entryK ..).symm ▸ h.size)
    (fun j hj _ => entryK_frame _ (by lia) (by unfold cTmp;lia))
theorem Config.after (h:Config k r s.M) (hc:201≤c) (hc':c≤204) :
    Config k r (decS c s).M :=
  h.move (inv_decS h.valid (by lia)) (by simp only [decS,size_set];exact h.size)
    (fun j hj _ => rd_decS (by lia) _)
theorem Config.count (h:Config k r M) (hn:n < 2^64):n≤(rd M 1100).toNat:=by
  rw [h.cs.max,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide];lia
def held (j:Nat):=8 < j∧(j < 201∨204 < j)
theorem loop (I:Array Word) (b:XIR) (F:Nat→Mem→Prop)
    (h:F 0 s.M) (cfg : ∀ {j N},F j N→Config k r N)
    (move : ∀ {j N P},F j N→Config k r P→(∀ p,held p→ rd P p=rd N p)→F j P)
    (hc:201≤c) (hc':c≤204) (hn:n < 2^64)
    (step : ∀ j q,j < n→F j q.M→F (j+1) (semXIR I b q).M) :
    F n (semXIR I (.loopK c 1100 (toWord n) b) s).M:=by
  have h₀:=cfg h
  refine run_full I b (fun j q => F j q.M) h₀.valid (by lia) (by lia) (by lia)
    hn (h₀.count hn) ?_ ?_
  · exact move h (h₀.start hc hc' 1100 n)
      (fun p hp => by unfold held at hp;exact entryK_frame _ (by lia) (by unfold cTmp;lia))
  intro j q hj hq
  have h':=step j q hj hq
  exact move h' ((cfg h').after hc hc') (fun p hp => rd_decS (by unfold held at hp;lia) _)
theorem toPtr (I:Array Word) (g:Geometry k (k+r)) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1140=toWord (row (k+32) i))
    (hy:rd s.M 1156=toWord i) (hz:rd s.M 1162=toWord (errorIndex z)) :
    let N:=(semXIR I Last.z260.ir s).M
    Config k r N∧rd N 1131=toWord (row (k+32) i)∧rd N 1135=toWord corrections ∧
    scalar (rd N 1174)=(if i=errorIndex z then 1 else 0) ∧
    ∀ j,j≠1131→j≠1135→j≠1174→ rd N j=rd s.M j:=by
  have hs:=h.size
  have hm:=g.lim
  have he:errorIndex z≤k:=by cases z <;> simp only [errorIndex] <;> omega
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z260,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    try intro hj''
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z260,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hy,hz,h.cs.vals,wordEq,dup]
def sumTerm:=XIR.blk (mul 1175 1134 1136 ++ [.op .xor 1174 1174 1175,
  .op .add 1131 1131 1101,.op .add 1135 1135 1101])
def used (j:Nat):=8 < j∧j≠1131∧j≠1134∧j≠1135∧j≠1136∧j≠1174∧j≠1175
theorem term_eq:Last.z262.ir=sumTerm:=rfl
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveContext
section SourceFrontCheckSolveTerm
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem term (I:Array Word) (h:Config k r s.M)
    (hx:rd s.M 1131=toWord x) (hy:rd s.M 1135=toWord y) :
    let N:=(semXIR I Last.z262.ir s).M
    Config k r N∧rd N 1131=toWord (x+1)∧rd N 1135=toWord (y+1) ∧
    scalar (rd N 1174)=scalar (rd s.M 1174) - scalar (rd s.M 1134) * scalar (rd s.M 1136) ∧
    ∀ j,used j→ rd N j=rd s.M j:=by
  have hs:=h.size
  have ho:rd s.M 1101=toWord 1:=h.one
  rw [term_eq]
  have hf (j:Nat) (hj:used j):rd (semXIR I sumTerm s).M j=rd s.M j:=by
    unfold used at hj
    simp (disch:=omega) only [sumTerm,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne,mul_keep]
  refine ⟨h.move (inv_sem I (by simp +decide [sumTerm,WF,mul,Prim.dst]) h.valid)
    ((size_sem ..).symm ▸ hs) (fun j hj hj' => hf _ (by unfold used;lia)),?_,?_,?_,hf⟩
  · simp (disch:=first | decide | ((try simp only [size_set,size_runPrims]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [sumTerm,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,mul_keep,hx,ho,plusWord]
  · simp (disch:=first | decide | ((try simp only [size_set,size_runPrims]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [sumTerm,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,mul_keep,hy,ho,plusWord]
  simp only [sumTerm,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run]
  rw [rd_set_ne (by decide:1135≠1174),rd_set_ne (by decide:1131≠1174),
    rd_set_self (by rw [size_runPrims];lia),mul_keep (Or.inr (by decide)) (by decide:1175≠1174),
    mul_run h.valid (by lia) (by decide) (by decide)]
  change scalar (_ ^^^ _)=_
  rw [scalar_xor,scalar_product,sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (Quad.Tasks.OuterSetup.Geometry.EC.twice _)]
theorem termLoad (I:Array Word) (h:Config k r s.M)
    (hx:rd s.M 1131=toWord x) (hy:rd s.M 1135=toWord y)
    (hu:x < 2^64) (hl:65536≤y) (hw:y < 2^64) :
    let N:=(semXIR I Last.z261.ir (semXIR I Last.z75.ir s)).M
    Config k r N∧rd N 1134=rd s.M x∧rd N 1136=rd s.M y ∧
    ∀ j,j≠1134→j≠1136→ rd N j=rd s.M j:=by
  have hs:=h.size
  rw [← semXIR_seq]
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z261,Last.z75,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z261,Last.z75,Op.ir,semXIR,rd_set_self,rd_set_ne,hx,hy,toNat_toWord]
theorem termCell (I:Array Word) (h:Config k r s.M)
    (hx:rd s.M 1131=toWord x) (hy:rd s.M 1135=toWord y)
    (hu:x < 2^64) (hl:65536≤y) (hw:y < 2^64) :
    let N:=(semXIR I Last.z264.ir s).M
    Config k r N∧rd N 1131=toWord (x+1)∧rd N 1135=toWord (y+1) ∧
    scalar (rd N 1174)=scalar (rd s.M 1174) - scalar (rd s.M x) * scalar (rd s.M y) ∧
    ∀ j,used j→ rd N j=rd s.M j:=by
  obtain ⟨h₀,ha,hb,hf⟩:=termLoad I h hx hy hu hl hw
  obtain ⟨h₁,hx',hy',hv,hf'⟩:=term I h₀
    ((hf _ (by decide) (by decide)).trans hx) ((hf _ (by decide) (by decide)).trans hy)
  rw [Last.z264,Last.z263,Op.ir,Op.ir,semXIR_seq,semXIR_seq]
  refine ⟨h₁,hx',hy',?_,?_⟩
  · rw [hv,ha,hb,hf _ (by decide) (by decide)]
  intro j hj
  exact (hf' _ hj).trans (hf _ (by unfold used at hj;lia) (by unfold used at hj;lia))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveTerm
section SourceFrontCheckSolveTerms
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def kept (j:Nat):=used j∧j≠202
noncomputable def U (M:Mem) (j:Nat):=scalar (rd M (corrections+j))
noncomputable def delta (M:Mem) (z:Fin k ⊕ Fin r) (i n:Nat) :=
   (if i=errorIndex z then (1:K) else 0) -
     ∑ j∈range n,buf M (k+32) i j * U M j
structure Sum (M:Mem) (z:Fin k ⊕ Fin r) (i n:Nat) (N:Mem):Prop where
  cfg:Config k r N
  p:rd N 1131=toWord (cell (k+32) i n)
  q:rd N 1135=toWord (corrections+n)
  total:scalar (rd N 1174)=delta M z i n
  frame : ∀ j,kept j→ rd N j=rd M j
def sumIR (k:Nat):=XIR.seq Last.z260.ir (.loopK 202 1156 (toWord (k-1)) Last.z264.ir)
def scaleIR (k:Nat):=XIR.seq (sumIR k) Last.z269.ir
theorem sum_run (I:Array Word) (g:Geometry k (k+r)) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1140=toWord (row (k+32) i))
    (hy:rd s.M 1156=toWord i) (hz:rd s.M 1162=toWord (errorIndex z)) :
    Sum s.M z i i (semXIR I (sumIR k) s).M:=by
  have hm:=g.lim
  obtain ⟨h₀,hx₀,hy₀,hz₀,hf⟩:=toPtr I g h hi hx hy hz
  rw [sumIR,semXIR_seq]
  refine run_prefix I Last.z264.ir (fun j q => Sum s.M z i j q.M)
    h₀.valid (by decide) (by decide) (by decide) (by lia) (by decide)
    ((hf _ (by decide) (by decide) (by decide)).trans hy) (by lia) ?_ ?_
  · refine ⟨h₀.start (by decide) (by decide) _ _,?_,?_,?_,?_⟩
    · rw [entryK_frame _ (by decide) (by decide)];exact hx₀
    · rw [entryK_frame _ (by decide) (by decide)];exact hy₀
    · rw [entryK_frame _ (by decide) (by decide),hz₀,delta,range_zero,sum_empty,sub_zero]
    intro j hj;unfold kept used at hj
    exact (entryK_frame _ (by lia) (by unfold cTmp;lia)).trans
      (hf _ (by lia) (by lia) (by lia))
  intro j q hj hh
  obtain ⟨h₁,hp,hq,he,hf₁⟩:=termCell I hh.cfg hh.p hh.q
    (cell_bound g (by lia) (by lia)) (by unfold corrections;lia) (by unfold corrections;lia)
  refine ⟨h₁.after (by decide) (by decide),?_,?_,?_,?_⟩
  · rw [rd_decS (by decide),hp,cell,cell];congr 1
  · rw [rd_decS (by decide),hq];congr 1
  · have hl:=cell_lo (k+32) i j
    rw [rd_decS (by decide),he,hh.total,hh.frame _ (by unfold kept used;lia),
        hh.frame _ (by unfold kept used corrections;lia),delta,delta,sum_range_succ,sub_add_eq_sub_sub]
    rfl
  intro l hl
  exact (rd_decS hl.2.symm _).trans ((hf₁ _ hl.1).trans (hh.frame _ hl))
noncomputable def update (M:Mem) (z:Fin k ⊕ Fin r) (i:Nat) :=
  delta M z i i * buf M (k+32) i i
theorem scale_run (I:Array Word) (g:Geometry k (k+r)) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1140=toWord (row (k+32) i))
    (hy:rd s.M 1156=toWord i) (hz:rd s.M 1162=toWord (errorIndex z)) :
    let N:=(semXIR I (scaleIR k) s).M
    Config k r N∧rd N 1135=toWord (corrections+i)∧scalar (rd N 1139)=update s.M z i ∧
     ∀ j,kept j→j≠1144→j≠1139→ rd N j=rd s.M j:=by
  have hh:=sum_run I g h hi hx hy hz
  have hu:cell (k+32) i i < 2^34:=by
    have:=cell_end (by omega:i < k+r) (by omega:i < k+32)
    have:=g.cap;unfold row at this;omega
  obtain ⟨hv,hs,he,hf⟩:=productCell_run I hh.cfg.valid hh.cfg.size
    (a:=1144) (b:=1174) (d:=1139) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hu hh.p
  rw [scaleIR,semXIR_seq,repair_cell]
  refine ⟨hh.cfg.move hv hs (fun j hj hj' => hf _ (by omega) (by omega) (by omega)),
    (hf _ (by decide) (by decide) (by decide)).trans hh.q,?_,
    fun j hj hj' hj₀ => (hf _ hj.1.1 hj' hj₀).trans (hh.frame j hj)⟩
  have:=cell_lo (k+32) i i
  rw [he,hh.total,hh.frame _ (by unfold kept used;omega),mul_comm];rfl
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveTerms
section SourceFrontCheckSolveValve
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
structure Small (k r:Nat):Prop extends Geometry k (k+r) where
  short:k≤4096
def changeIR (k:Nat):=XIR.seq (scaleIR k) Last.z273.ir
def clean (j:Nat):=kept j∧j≠1144∧j≠1139
theorem prep_run (I:Array Word) (h:Config k r s.M)
    (hx:rd s.M 1140=toWord (row (k+32) i)) :
    let N:=(semXIR I Last.z272.ir s).M
    Config k r N∧rd N 1131=toWord (cell (k+32) i k)∧rd N 1135=toWord errors ∧
     ∀ j,j≠1131→j≠1135→ rd N j=rd s.M j:=by
  have hs:=h.size
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z272,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z272,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,h.cs.err,h.cs.dim,cell,plusWord,dup]
theorem change_run (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1140=toWord (row (k+32) i))
    (hy:rd s.M 1156=toWord i) (hz:rd s.M 1162=toWord (errorIndex z)) :
    let N:=(semXIR I (changeIR k) s).M
    Config k r N∧rd N 1131=toWord (cell (k+32) i k)∧rd N 1135=toWord errors ∧
    scalar (rd N 1139)=update s.M z i∧U N i=update s.M z i ∧
    ∀ j,clean j→j≠corrections+i→ rd N j=rd s.M j:=by
  have hm:=g.short
  obtain ⟨hc,hp,he,hf⟩:=scale_run I g.toGeometry h hi hx hy hz
  obtain ⟨hx',hg,hv⟩:=store_sem I _ hc.valid (v:=1139) (by decide) (by decide) hp
    (by unfold regs corrections;lia) (by unfold corrections;lia)
    (by have:=hc.size;unfold corrections;lia)
  let q:=semXIR I (.store 1135 1139) (semXIR I (scaleIR k) s)
  have hs:2^34≤q.M.size:=(size_sem ..).symm ▸ hc.size
  have h':=hc.move hv hs (fun j hj hj' => hg _ (by unfold corrections;lia) (by unfold cTmp;lia))
  have hf' (j:Nat) (hj:clean j) (hj':j≠corrections+i):rd q.M j=rd s.M j :=
    (hg _ hj' (by have:=hj.1.1.1;unfold cTmp;lia)).trans (hf _ hj.1 hj.2.1 hj.2.2)
  obtain ⟨hv',hp',hq',hw⟩:=prep_run I h'
    ((hf' _ (by unfold clean kept used;decide) (by unfold corrections;lia)).trans hx)
  rw [changeIR,Last.z273,Op.ir,semXIR_seq,semXIR_seq,show Last.z271.ir = .store 1135 1139 by rfl]
  refine ⟨hv',hp',hq',?_,?_,?_⟩
  · rw [hw _ (by decide) (by decide),hg _ (by unfold corrections;lia) (by decide),he]
  · rw [U,hw _ (by unfold corrections;lia) (by unfold corrections;lia),hx',he]
  intro j hj hj'
  unfold clean kept used at hj
  exact (hw _ (by lia) (by lia)).trans (hf' _ hj hj')
theorem incRow (I:Array Word) (h:Config k r s.M)
    (hx:rd s.M 1140=toWord (row (k+32) i)) (hy:rd s.M 1156=toWord i) :
    let N:=(semXIR I Last.z284.ir s).M
    Config k r N∧rd N 1140=toWord (row (k+32) (i+1))∧rd N 1156=toWord (i+1) ∧
    ∀ j,j≠1140→j≠1156→ rd N j=rd s.M j:=by
  have hs:=h.size
  have ho:rd s.M 1101=toWord 1:=h.one
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z284,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [Last.z284,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hy,ho,h.cs.width,plusWord,row_next]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveValve
