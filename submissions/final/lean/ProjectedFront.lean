import ProjectedReplay
import CombinedWire
import HPQ2VS
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
def items:List Item :=
  [.E 1] ++ commitPartB P17B ++ spongePartB P17B ++
    P17B.subT.typed ++ P17B.subT.bus ++ ringPartB P17B
theorem items_eq:items ++ openPartB P17B=sched6B P17B:=rfl
structure Step where
  count:ℕ
  fire:NS→Bound NS count
def read (p:Proof) (w:ℕ):Step :=
  ⟨0,fun s => if p.size - s.off < w then .reject else
    .ok {s with off:=s.off+w,buf:=s.buf ++ p.extract s.off (s.off+w),acc := .rd s.off w :: s.acc,nr:=s.nr+1}⟩
def cap (p:Proof) (L:List Lev) (ht w:ℕ):Step :=
  ⟨0,fun s => if p.size < s.off + 32*2^capOfL L ht w then .reject else
    .ok {s with off:=s.off+32*2^capOfL L ht w,buf:=s.buf ++ p.extract s.off (s.off+32*2^capOfL L ht w),caps:=s.caps ++ [(s.off,ht,w)],acc := .cap ht w :: s.acc}⟩
def draw (chk:ℕ→Bool) (upd:List ℕ→ℕ→List ℕ):Step :=
  ⟨1,fun s => if 32+s.buf.size≤queryCap∧select (digestBytes s.st ++ s.buf) = .chain then
    (Bound.ask (digestBytes s.st ++ s.buf)).applyOpt fun d =>
      if chk (answerBits d) then some {s with st:=d,buf:=ByteArray.empty,ps:=upd s.ps (answerBits d),acc := .draw d :: s.acc}
      else none
    else .reject⟩
def steps (p:Proof) (L:List Lev):Prims Step where
  skip:=⟨0,fun s => .ok s⟩
  seq a b:=⟨a.count+b.count,fun s => (a.fire s).next b.fire⟩
  rd:=read p
  draw:=draw
  cap:=cap p L
  reset:=⟨0,fun s => .ok {s with ps:=[]}⟩
  opn _:=⟨0,fun _ => .reject⟩
def Sim (a:Step) (b:NStep):Prop :=
  ∀ {L:Log} {s t:NS},success L (a.fire s) t →
    Extends L s.st t.st a.count ∧
    ∀ k,(b s k).runLog L=(k t).runLog L
variable (p:Proof) (ls:List Lev)
theorem sim_skip:Sim (steps p ls).skip (PN p ls).skip:=by
  intro L s t h
  have he:s=t:=Option.some.inj (Option.some.inj h)
  subst t
  exact ⟨Extends.start _ _,fun _ => rfl⟩
theorem sim_seq {a b:Step} {f g:NStep} (ha:Sim a f) (hb:Sim b g) :
    Sim ((steps p ls).seq a b) ((PN p ls).seq f g):=by
  intro L s t h
  obtain ⟨u,hu,hv⟩:=Bound.success_next (p:=a.fire s) (k:=b.fire) h
  obtain ⟨h₁,hf⟩:=ha hu
  obtain ⟨h₂,hg⟩:=hb hv
  exact ⟨h₁.trans h₂,fun k => (hf (fun v => g v k)).trans (hg k)⟩
theorem sim_read (w:ℕ):Sim ((steps p ls).rd w) ((PN p ls).rd w):=by
  intro L s t h
  simp only [steps,read] at h
  split at h
  · exact (Bound.reject_false h).elim
  · rename_i hn
    have ht:=Option.some.inj (Option.some.inj h)
    subst t
    exact ⟨Extends.start _ _,fun k => by simp only [PN,ite_eq_right hn]⟩
theorem sim_cap (ht w:ℕ):Sim ((steps p ls).cap ht w) ((PN p ls).cap ht w):=by
  intro L s t h
  simp only [steps,cap] at h
  split at h
  · exact (Bound.reject_false h).elim
  · rename_i hn
    have ht':=Option.some.inj (Option.some.inj h)
    subst t
    exact ⟨Extends.start _ _,fun k => by simp only [PN,ite_eq_right hn]⟩
theorem request_eq (d:Digest) (b:Proof) :
    digestBytes d ++ b=rustKey d (bl b) :=
  ba_ext (by rw [bl_append,bl_digestBytes,rustKey,bl_toQ])
theorem sim_draw (chk:ℕ→Bool) (upd:List ℕ→ℕ→List ℕ) :
    Sim ((steps p ls).draw chk upd) ((PN p ls).draw chk upd):=by
  intro L s t h
  simp only [steps,draw] at h
  split at h
  · rename_i hs
    obtain ⟨d,hd,he⟩:=Bound.success_applyOpt h
    split at he
    · rename_i hg
      have ht:=Option.some.inj he
      subst t
      refine ⟨Extends.step (Bound.success_ask hd) ?_,?_⟩
      · rw [request_eq]
        exact previous_rust s.st (by rw [← request_eq]; exact hs.2)
      · intro k
        simp only [PN,ite_eq_left hs.1,OProg.runLog]
        simp only [success,Bound.ask,OProg.runLog] at hd
        cases hh:L.find? (fun e => decide (e.1=digestBytes s.st ++ s.buf)) with
        | none => simp [hh] at hd
        | some e =>
          have hδ:e.2=d:=by simpa [hh] using hd
          simp [hδ,hg]
    · contradiction
  · exact (Bound.reject_false h).elim
theorem sim_rep {a:Step} {f:NStep} (ha:Sim a f) (n:ℕ) :
    Sim ((steps p ls).rep a n) ((PN p ls).rep f n):=by
  induction n with
  | zero => exact sim_skip p ls
  | succ _ ih => exact sim_seq p ls ha ih
theorem sim_pos (ht:ℕ) (ns:List ℕ) :
    Sim ((steps p ls).posRest ht ns) ((PN p ls).posRest ht ns):=by
  induction ns with
  | nil => exact sim_skip p ls
  | cons _ _ ih => exact sim_seq p ls (sim_draw p ls _ _) ih
theorem sim_item (i:Item) :
    Sim ((steps p ls).item ls i) ((PN p ls).item ls i):=by
  cases i with
  | E _ | K _ => exact sim_rep p ls (sim_read p ls _) _
  | cap _ => exact sim_cap p ls _ _
  | G _ => exact sim_seq p ls (sim_read p ls _) (sim_draw p ls _ _)
  | D _ => exact sim_rep p ls (sim_draw p ls _ _) _
  | B => exact sim_draw p ls _ _
  | pos _ _ =>
    refine sim_seq p ls ?_ (sim_seq p ls (sim_read p ls _) (sim_seq p ls (sim_draw p ls _ _) (sim_pos p ls _ _)))
    intro L s t h
    have ht:{s with ps:=[]}=t:=Option.some.inj (Option.some.inj h)
    subst t
    exact ⟨Extends.start _ _,fun _ => rfl⟩
  | «open» _ =>
    intro L s t h
    exact (Bound.reject_false h).elim
theorem sim_walk (is:List Item) :
    Sim ((steps p ls).walk ls is) (driveN p ls is):=by
  induction is with
  | nil => exact sim_skip p ls
  | cons i _ ih => exact sim_seq p ls (sim_item p ls i) ih
def walk (p:Proof):Step:=(steps p (levsB P17B)).walk (levsB P17B) items
def itemCost (ls:List Lev):Item→ℕ
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1+(ls.getD i default).cnts.tail.length
  | _ => 0
theorem count_rep (a:Step) (n:ℕ):((steps p ls).rep a n).count=n*a.count:=by
  induction n with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    change a.count+((steps p ls).rep a n).count=_
    rw [ih,Nat.succ_mul,Nat.add_comm]
theorem count_pos (ht:ℕ) (ns:List ℕ) :
    ((steps p ls).posRest ht ns).count=ns.length:=by
  induction ns with
  | nil => rfl
  | cons _ ns ih =>
    change 1+((steps p ls).posRest ht ns).count=_
    rw [ih,List.length_cons,Nat.add_comm]
theorem count_item (i:Item):((steps p ls).item ls i).count=itemCost ls i:=by
  cases i with
  | E _ | K _ | D _ =>
    rw [Prims.item,count_rep]
    simp [itemCost,steps,read,draw]
  | cap _ | G _ | B | «open» _ => rfl
  | pos i g =>
    let l:=ls.getD i default
    change 0+(0+(1+((steps p ls).posRest l.ht l.cnts.tail).count))=_
    rw [count_pos,zero_add,zero_add]
    rfl
theorem count_walk (is:List Item) :
    ((steps p ls).walk ls is).count=(is.map (itemCost ls)).sum:=by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change ((steps p ls).item ls i).count + ((steps p ls).walk ls is).count=_
    rw [count_item,ih,List.map_cons,List.sum_cons]
theorem count (p:Proof):(walk p).count=220:=by
  rw [walk,count_walk]
  decide +kernel
def initial (d:Digest):NS:=⟨824,ByteArray.empty,d,[],[],[],0⟩
def drive (p:Proof) (d:Digest):Bound NS 220 :=
  ((walk p).fire (initial d)).weaken (count p).le
theorem drive_logged {L:Log} {d:Digest} {s:NS}
    (h:success L (drive p d) s) :
    Extends L d s.st 220 ∧
    ∀ k,(driveN p (levsB P17B) items (initial d) k).runLog L=(k s).runLog L:=by
  have h':success L ((walk p).fire (initial d)) s:=Bound.success_weaken h
  have ht:Sim (walk p) (driveN p (levsB P17B) items):=sim_walk p _ _
  obtain ⟨he,hk⟩:=ht h'
  rw [count] at he
  exact ⟨he,hk⟩
open KBB.Four KBB.Four.Fast
def fast (x:Hdr):VF FClaim :=
  VF.bind fReadF fun y => VF.bind fCommitB fun c =>
  VF.bind (fastPhase x y) fun o => fRingPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
noncomputable def spec (x:Hdr):VerifierProgram StackClaim6 :=
  e2Read >>= fun y => ProgB.commitB >>= fun c =>
  openingPhase base6.Ti x y >>= fun o => ProgB.ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
theorem twin (hg:guard6=true) (hc:regChkB base6.Ti=true) (x:Hdr) :
    TwinF FClaim.dec (spec x) (fast x):=by
  unfold spec fast
  refine tw_bind tw_e2Read fun y => tw_bind tw_commitB fun c => ?_
  refine tw_bind (phaseTwin hg hc x y) fun o => ?_
  exact tw_ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
theorem spec_ma (x:Hdr):RetAll (fun c:StackClaim6 => c.Multiaffine 22) (spec x):=by
  unfold spec
  refine RetAll.bind (RetAll.of_forall (fun y => ?_) _)
  refine RetAll.bind (commitB_ma.mono fun c hp => ?_)
  refine RetAll.bind ((phaseMA base6.Ti x y).mono fun o ho => ?_)
  exact ringPhaseB_ma P17B _ _ ho.1 (batch_ma (o:=o) ho hp.1 hp.2)
section
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.SPB Lvm.Typed Lvm.Loop Lvm.M3
private theorem fk_add_self' (a:FK):a + a=0:=by
  cases a with
  | mk v => show FK.mk (v ^^^ v)=FK.mk 0; rw [UInt64.xor_self]
private theorem fe2_add_self' (a:FE2):a + a=0:=by
  cases a with
  | mk re im => show FE2.mk (re + re) (im + im)=FE2.mk 0 0; rw [fk_add_self',fk_add_self']
private theorem eqAtF_eq_eqPtFB_bitsF' : ∀ (xs:List FE2) (n:ℕ),
    E2V.eqAtF xs n=eqPtFB (bitsF n xs.length) xs
  | [],_ => rfl
  | x :: xs,n => by
    rw [List.length_cons,eqAtF_succ,bitsF,eqPtFB,m2B_mul,eqAtF_eq_eqPtFB_bitsF' xs (n / 2)]
    congr 1
    by_cases h:n % 2=1
    · simp only [h,↓reduceIte]; rw [fe2_add_self',zero_add]
    · simp only [h,↓reduceIte]; ring

-- A Boolean coordinate moves the current table into one half of the
-- next table. Only the other half needs to be filled with zeros.
private def splitTable (out:Array FE2) (r:FE2) : Array FE2 :=
  if r=0 then out ++ Array.replicate out.size 0
  else if r=1 then Array.replicate out.size 0 ++ out
  else eqKernelStepB out r

private theorem splitTable_eq (out:Array FE2) (r:FE2) :
    splitTable out r=eqKernelStepB out r:=by
  by_cases h:r=0
  · subst r
    simp [splitTable,eqKernelStepB,kerStep_eq,Array.map_const']
  by_cases h':r=1
  · subst r
    simp [splitTable,eqKernelStepB,kerStep_eq,fe2_add_self',Array.map_const']
  simp [splitTable,h,h']

private def selector (v:List FE2) : Array FE2 := v.foldl splitTable #[1]
private theorem selector_eq (v:List FE2) : selector v=eqKernelAFB v:=by
  simp only [selector,eqKernelAFB,show splitTable=eqKernelStepB from funext fun a => funext (splitTable_eq a)]

private def middleWeights (X:List FE2):List FE2:=(eqKernelAFB ((X.drop 8).take 8)).toList
private theorem middleWeights_eq (X:List FE2) (h:X.length=22):middleWeights X=sMid X:=by
  let p:=(X.drop 8).take 8
  have hp:p.length=8:=by simp [p,h]
  unfold middleWeights sMid
  rw [eqKernelAFB_eq,eqKernelAF_toList]
  change eqKernelF p=(List.range 256).map (fun j => eqPtFB (cubePtF 8 j) p)
  apply List.ext_getElem
  · simp [eqKernelF_length,hp]
  intro j hl hr
  have hj:j<256:=by simpa using hr
  have ht:=eqKernelF_getD p j
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some,hp,ite_eq_left (by exact hj)] at ht
  rw [ht,List.getElem_map,List.getElem_range,cubePtF_eq_bitsF,eqAtF_eq_eqPtFB_bitsF',hp]
-- All high coordinates with zero weight can be skipped. Each segment occupies
-- no more than four consecutive groups of eight entries.
private def blank (high:Array FE2) (a:Nat) : Bool :=
  high.getD (a/8) 0 == 0 && high.getD (a/8+1) 0 == 0 &&
  high.getD (a/8+2) 0 == 0 && high.getD (a/8+3) 0 == 0
private theorem blank_state (h:Array FE2) (a l:Nat) (hl:l<25) (e:blank h a)
    (rows:StateRows) (part:StatePart) : stateDot rows h part (a+l)=0:=by
  simp only [blank,Bool.and_eq_true,beq_iff_eq] at e
  rcases e with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
  have eq:(a+l)/8=a/8 ∨ (a+l)/8=a/8+1 ∨ (a+l)/8=a/8+2 ∨ (a+l)/8=a/8+3:=by lia
  unfold stateDot
  rcases eq with u|u|u|u <;> simp only [u,h0,h1,h2,h3,m2B_mul,zero_mul]
private def shortSegment (idx:Nat) (r hi:List FE2) (high:Array FE2) (rows:StateRows)
    (w:Nat→FE2) (msg:FE2) : FE2 :=
  if idx=4 then
    (if blank high 200 && blank high 0 then 0 else
      sumRangeFE2 25 fun l => m2B (w l)
        (stateDot rows high .output (200+l) + stateDot rows high .shifted l)) +
      m2B (halfSelHi r hi) msg
  else if blank high (25*idx) then 0 else
    sumRangeFE2 25 fun l => m2B (w l) (stateDot rows high .checkpoint (25*idx+l))
private theorem shortSegment_eq (i:Nat) (r lo hi:List FE2) (a h:Array FE2)
    (rows:StateRows) (w:Nat→FE2) (v:FE2) (hv:i=4→v=messageDot (r.take 12) lo a w) :
    shortSegment i r hi h rows w v=segmentDot i r lo hi a h rows w:=by
  unfold shortSegment segmentDot
  by_cases hi4:i=4
  · rw [ite_eq_left hi4,ite_eq_left hi4,hv hi4]
    congr 1
    split
    · next e =>
      obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp e
      rw [sumRangeFE2_eq]
      symm
      apply sum_eq_zero
      intro l hl
      have clear:=blank_state h 0 l (mem_range.mp hl) h2 rows .shifted
      rw [Nat.zero_add] at clear
      rw [blank_state h 200 l (mem_range.mp hl) h1,clear,zero_add,m2B_mul,mul_zero]
    · rfl
  · rw [ite_eq_right hi4,ite_eq_right hi4]
    split
    · next e =>
      rw [sumRangeFE2_eq]
      symm
      apply sum_eq_zero
      intro l hl
      rw [blank_state h _ l (mem_range.mp hl) e,m2B_mul,mul_zero]
    · rfl
private def rowEval (off:Nat) (r e hi:List FE2) (h:Array FE2) (rows:StateRows)
    (U:Array (Array FE2)) (k:Nat) (msg:FE2) : FE2 :=
  sumRangeFE2 4 fun m => m2B (e.getD m 0) (shortSegment (m+off) r hi h rows (coeff U k) msg)
private theorem rowEval_eq (off:Nat) (r e lo hi:List FE2) (a h:Array FE2)
    (rows:StateRows) (U:Array (Array FE2)) (k:Nat) (v:FE2)
    (hv:off≠0→v=messageDot (r.take 12) lo a (coeff U k)) :
    rowEval off r e hi h rows U k v=sideDot off r e lo hi a h rows U k:=by
  simp only [rowEval,sideDot,sumRangeFE2_eq]
  refine sum_congr rfl fun m hm => ?_
  rw [shortSegment_eq (lo:=lo) (a:=a) (hv:=fun _ => hv (by have:=mem_range.mp hm; omega))]
-- The five segment tests and the two high-coordinate selectors depend
-- only on hi. All 64 rows use the same results.
private structure SegmentMask where
  skip : Array Bool
  left : FE2
  right : FE2

private def skipState (h:Array FE2) (i:Nat) : Bool :=
  if i=4 then blank h 200 && blank h 0 else blank h (25*i)

@[noinline] private def maskOf (hi:List FE2) (h:Array FE2) : SegmentMask :=
  ⟨Array.ofFn (n:=5) fun i => skipState h i.val,
    eqAtFB hi (SPB.streamSlotB 0),eqAtFB hi (SPB.streamSlotB 1)⟩

private def skipOf (m:SegmentMask) (h:Array FE2) (i:Nat) : Bool :=
  if i<5 then m.skip.getD i false else skipState h i
private theorem skipOf_eq (hi:List FE2) (h:Array FE2) (i:Nat) :
    skipOf (maskOf hi h) h i=skipState h i:=by
  by_cases hi5:i<5 <;> simp [skipOf,hi5,maskOf,Array.getD_eq_getD_getElem?]

-- Accumulate the unreduced products using the nine-product word kernel.
@[inline] private def preparedProduct (x y:GatherFactor):U6 :=
  ⟨Nine.fast x.re y.re,Nine.fast x.im y.im,Nine.fast x.mix y.mix,
   Nine.fast x.reversedRe y.reversedRe,Nine.fast x.reversedIm y.reversedIm,
   Nine.fast x.reversedMix y.reversedMix⟩

@[inline] private def fastProduct (a b:FE2):U6 :=
  preparedProduct (prepareGatherFactor a) (prepareGatherFactor b)

private theorem fastProduct_eq (a b:FE2) : fastProduct a b=m2U a b:=by
  rfl

private theorem preparedProduct_eq (a b:FE2) :
    preparedProduct (prepareGatherFactor a) (prepareGatherFactor b) = m2U a b :=
  fastProduct_eq a b

private def segmentSum (w:Nat→FE2) (data:Array FE2) (base g:Nat) : FE2 :=
  sumU (fun j =>
    let x:=8*g+j
    if base%8 ≤ x ∧ x < base%8+25 then
      fastProduct (w (x-base%8)) (data.getD j 0)
    else U6.zero) 0 8

private theorem segmentSum_eq (w:Nat→FE2) (data:Array FE2) (base g:Nat) :
    segmentSum w data base g=sumRangeFE2 8 fun j =>
      let x:=8*g+j
      if base%8 ≤ x ∧ x < base%8+25 then
        m2B (w (x-base%8)) (data.getD j 0)
      else 0 := by
  simp only [segmentSum,sumU_eq,Nat.sub_zero,←List.range_eq_range',←E2V.sumF_eq_sum,
    E2V.sumF_map_range,sumRangeFE2_eq]
  apply sum_congr rfl
  intro j _
  split
  · rw [fastProduct_eq,fin_m2U]
  · rw [fin_zero]

-- A segment of 25 slots touches at most four groups of eight. For each
-- group, move its common high-coordinate weight outside the inner sum.
private def groupDot (rows:StateRows) (h:Array FE2) (w:Nat→FE2)
    (part:StatePart) (base:Nat) : FE2 :=
  let data:=rows.read part
  sumRangeFE2 4 fun g =>
    let v:=h.getD (base/8+g) 0
    if v=0 then 0 else
      m2B v (segmentSum w data base g)

private theorem groupDot_eq (rows:StateRows) (h:Array FE2) (w:Nat→FE2)
    (part:StatePart) (base:Nat) :
    groupDot rows h w part base =
      sumRangeFE2 25 fun l => m2B (w l) (stateDot rows h part (base+l)):=by
  simp only [groupDot,segmentSum_eq,stateDot,sumRangeFE2_eq,m2B_mul]
  let f (x:Nat) :=
    if base%8 ≤ x ∧ x < base%8+25 then
      h.getD (base/8+x/8) 0 * (w (x-base%8) * (rows.read part).getD (x%8) 0)
    else 0
  trans ∑ x ∈ range 32, f x
  · rw [show 32=4*8 from rfl, sum_range_mulK 4 8]
    refine sum_congr rfl fun g _ => ?_
    split
    · next hv =>
      symm
      refine sum_eq_zero fun j hj => ?_
      have hj':=mem_range.mp hj
      simp only [f,show (8*g+j)/8=g by lia,hv,zero_mul,ite_self]
    · rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj':=mem_range.mp hj
      simp only [f,show (8*g+j)/8=g by lia,show (8*g+j)%8=j by lia,mul_ite,mul_zero]
  · rw [show 32=base%8+25+(7-base%8) by lia,sum_range_add,sum_range_add]
    rw [sum_eq_zero (s:=range (base%8)) (f:=f) (fun x hx => ite_eq_right (by have:=mem_range.mp hx; lia))]
    rw [sum_eq_zero (s:=range (7-base%8)) (fun x _ => ite_eq_right (by lia))]
    rw [zero_add,add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl':=mem_range.mp hl
    dsimp only [f]
    rw [ite_eq_left (by lia : base%8 ≤ base%8+l ∧ base%8+l < base%8+25)]
    rw [show (base%8+l)-base%8=l by lia, show base/8+(base%8+l)/8=(base+l)/8 by lia,
        show (base%8+l)%8=(base+l)%8 by lia]
    ring

private theorem groupLast_eq (rows:StateRows) (h:Array FE2) (w:Nat→FE2) :
    groupDot rows h w .output 200 + groupDot rows h w .shifted 0 =
      sumRangeFE2 25 fun l => m2B (w l) (stateDot rows h .output (200+l) + stateDot rows h .shifted l):=by
  simp only [groupDot_eq,sumRangeFE2_eq,m2B_mul,mul_add,sum_add_distrib,zero_add]

@[inline] private def productUnlessZero (e:List FE2) (i:Nat) (a:FE2) : FE2 :=
  if a=0 then 0 else m2B (e.getD i 0) a

private theorem productUnlessZero_eq (e:List FE2) (i:Nat) (a:FE2) :
    productUnlessZero e i a=m2B (e.getD i 0) a:=by
  unfold productUnlessZero
  split
  · next ha => rw [ha,m2B_mul,mul_zero]
  · rfl

private def segmentMessage (b u v msg:FE2) : FE2 :=
  if u=0 ∧ v=0 then 0 else m2B (m2B (1+b) u + m2B b v) msg
private theorem segmentMessage_eq (b u v msg:FE2) :
    segmentMessage b u v msg=((1+b)*u+b*v)*msg:=by
  unfold segmentMessage
  split
  · next he => simp [he.1,he.2]
  · simp [m2B_mul]

private def cachedSegment (m:SegmentMask) (idx:Nat) (r:List FE2) (h:Array FE2)
    (rows:StateRows) (w:Nat→FE2) (msg:FE2) : FE2 :=
  let skip:=skipOf m h idx
  if idx=4 then
    (if skip then 0 else
      groupDot rows h w .output 200 + groupDot rows h w .shifted 0) +
    segmentMessage (r.getD 12 0) m.left m.right msg
  else if skip then 0 else
    groupDot rows h w .checkpoint (25*idx)

private theorem cachedSegment_eq (idx:Nat) (r hi:List FE2) (h:Array FE2)
    (rows:StateRows) (w:Nat→FE2) (msg:FE2) :
    cachedSegment (maskOf hi h) idx r h rows w msg=shortSegment idx r hi h rows w msg:=by
  simp only [cachedSegment,skipOf_eq,skipState,shortSegment,segmentMessage]
  rw [groupLast_eq,groupDot_eq]
  by_cases he:idx=4
  · simp only [he,↓reduceIte,maskOf,halfSelHi,eqAtFB,m2B_mul,mul_one]
    by_cases hz:eqAtFB hi (SPB.streamSlotB 0)=0 ∧ eqAtFB hi (SPB.streamSlotB 1)=0
    · simp only [hz.1,hz.2,mul_zero,zero_mul,zero_add,and_self,↓reduceIte]
    · rw [ite_eq_right hz]; rfl
  · simp only [he,↓reduceIte]

private def rowMasked (m:SegmentMask) (off:Nat) (r e:List FE2) (h:Array FE2) (rows:StateRows)
    (U:Array (Array FE2)) (k:Nat) (msg:FE2) : FE2 :=
  sumRangeFE2 4 fun i => productUnlessZero e i (cachedSegment m (i+off) r h rows (coeff U k) msg)
private theorem rowMasked_eq (off:Nat) (r e hi:List FE2) (h:Array FE2) (rows:StateRows)
    (U:Array (Array FE2)) (k:Nat) (msg:FE2) :
    rowMasked (maskOf hi h) off r e h rows U k msg=rowEval off r e hi h rows U k msg:=by
  simp only [rowMasked,productUnlessZero_eq,rowEval,cachedSegment_eq]

-- The same 25 coefficients are used in every segment. The state has
-- eight entries. For each group, take the two matching slices directly.
private def packBand (n:Nat) (w:Nat→FE2) : Array GatherFactor :=
  Array.ofFn (n:=n) fun i => prepareGatherFactor (w i.val)

private theorem band_at (n:Nat) (w:Nat→FE2) (i:Nat) (hi:i<n) :
    (packBand n w).getD i gf0 = prepareGatherFactor (w i) := by
  simp [packBand,Array.getD_eq_getD_getElem?,hi]

private def sliceSum (w data:Array GatherFactor) (base g:Nat) : FE2 :=
  let x:=8*g
  let s:=base%8
  let a:=x-s
  let b:=s-x
  dotGFArr w data a b (min (8-b) (25-a))

private theorem sliceSum_eq (w:Nat→FE2) (data:Array FE2) (base g:Nat) (hg:g<4) :
    sliceSum (packBand 25 w) (packBand 8 (data.getD · 0)) base g = segmentSum w data base g := by
  let x:=8*g
  let s:=base%8
  let a:=x-s
  let b:=s-x
  let n:=min (8-b) (25-a)
  let f (j:Nat) := if s ≤ x+j ∧ x+j < s+25 then m2B (w (x+j-s)) (data.getD j 0) else 0
  have h1:b+n≤8:=by unfold n b s x; omega
  have h2:a+n≤25:=by unfold n a s x; omega
  have h3:x+b=s+a:=by unfold a b; omega
  have h4:8=b+n+(8-(b+n)):=by omega
  rw [segmentSum_eq,sumRangeFE2_eq]
  change dotGFArr (packBand 25 w) (packBand 8 (data.getD · 0)) a b n = ∑ j∈range 8,f j
  rw [dotGFArr_eq,sumU_eq,Nat.sub_zero,←List.range_eq_range',←E2V.sumF_eq_sum,E2V.sumF_map_range,
    h4,sum_range_add,sum_range_add]
  rw [sum_eq_zero (s:=range b) (f:=f) (fun j hj => by
    have:=mem_range.mp hj
    simp only [f,ite_eq_right (by unfold b at *; omega : ¬ (s≤x+j ∧ x+j<s+25))])]
  rw [sum_eq_zero (s:=range (8-(b+n))) (fun j hj => by
    have hj':=mem_range.mp hj
    simp only [f,ite_eq_right (by unfold n a b at *; omega : ¬ (s≤x+(b+n+j) ∧ x+(b+n+j)<s+25))])]
  rw [zero_add,add_zero]
  refine sum_congr rfl fun j hj => ?_
  have h:=mem_range.mp hj
  rw [band_at _ _ _ (by omega),band_at _ _ _ (by omega),multiplyGatherFactors_eq,fin_m2U]
  simp only [f,ite_eq_left (by omega : s≤x+(b+j) ∧ x+(b+j)<s+25),show x+(b+j)-s=a+j by omega]

private def fastGroup (h:Array FE2) (w data:Array GatherFactor) (base:Nat) : FE2 :=
  sumRangeFE2 4 fun g =>
    let v:=h.getD (base/8+g) 0
    if v=0 then 0 else m2B v (sliceSum w data base g)

private theorem fastGroup_eq (h:Array FE2) (w:Nat→FE2) (rows:StateRows) (part:StatePart) (base:Nat) :
    fastGroup h (packBand 25 w) (packBand 8 ((rows.read part).getD · 0)) base =
      groupDot rows h w part base := by
  simp only [fastGroup,groupDot,sumRangeFE2_eq]
  exact sum_congr rfl fun g hg => by rw [sliceSum_eq _ _ _ _ (mem_range.mp hg)]

private def fastSegment (m:SegmentMask) (idx:Nat) (r:List FE2) (h:Array FE2)
    (rows:StateRows) (state w:Array GatherFactor) (msg:FE2) : FE2 :=
  let skip:=skipOf m h idx
  if idx=4 then
    (if skip then 0 else
      fastGroup h w (packBand 8 ((rows.read .output).getD · 0)) 200 +
      fastGroup h w (packBand 8 ((rows.read .shifted).getD · 0)) 0) +
    segmentMessage (r.getD 12 0) m.left m.right msg
  else if skip then 0 else fastGroup h w state (25*idx)

private theorem fastSegment_eq (m:SegmentMask) (idx:Nat) (r:List FE2) (h:Array FE2)
    (rows:StateRows) (w:Nat→FE2) (msg:FE2) :
    fastSegment m idx r h rows (packBand 8 ((rows.read .checkpoint).getD · 0)) (packBand 25 w) msg = cachedSegment m idx r h rows w msg := by
  simp only [fastSegment,cachedSegment,fastGroup_eq]

-- Build the coefficient table before entering the row loop.
private structure PackedRows where
  source : Array (Array FE2)
  bands : Array (Array GatherFactor)

@[noinline] private def packRows (A:Array (Array FE2)) : PackedRows :=
  ⟨A,Array.ofFn (n:=64) fun i => packBand 25 (coeff A i.val)⟩

@[inline] private def PackedRows.at (A:PackedRows) (k:Nat) : Array GatherFactor :=
  if h:k<A.bands.size then A.bands[k] else packBand 25 (coeff A.source k)

private theorem packRows_eq (A:Array (Array FE2)) (k:Nat) :
    (packRows A).at k = packBand 25 (coeff A k) := by
  simp [PackedRows.at,packRows]

-- Both sides have the same four segment coefficients. Add the two
-- evaluations before multiplying by the corresponding coefficient.
private def pairedRow (m:SegmentMask) (r e:List FE2) (h:Array FE2) (rows:StateRows)
    (A B:PackedRows) (k:Nat) (msg:FE2) : FE2 :=
  let state:=packBand 8 ((rows.read .checkpoint).getD · 0)
  let aW:=A.at k
  let bW:=B.at k
  sumRangeFE2 4 fun i =>
    let a:=fastSegment m i r h rows state aW 0
    let b:=fastSegment m (i+1) r h rows state bW msg
    productUnlessZero e i (a+b)

private theorem pairedRow_eq (m:SegmentMask) (r e:List FE2) (h:Array FE2) (rows:StateRows)
    (A B:Array (Array FE2)) (k:Nat) (msg:FE2) :
    pairedRow m r e h rows (packRows A) (packRows B) k msg =
      rowMasked m 0 r e h rows A k 0 + rowMasked m 1 r e h rows B k msg := by
  simp only [pairedRow,packRows_eq,fastSegment_eq,rowMasked,sumRangeFE2_eq,productUnlessZero_eq,Nat.add_zero,m2B_mul,
    mul_add,sum_add_distrib]

-- The same linear functional on the last six coordinates is used for
-- every low choice. Its table contains the weighted equality selectors.
abbrev Nodes := List (FE2 × List FE2)

def applyNodes (ps:Nodes) (f:List FE2→FE2) :=
  (ps.map fun p => m2B p.1 (f p.2)).sum

private theorem nodes_add (ps:Nodes) (f g:List FE2→FE2) :
    applyNodes ps (fun x => f x + g x) = applyNodes ps f + applyNodes ps g := by
  induction ps with
  | nil => simp [applyNodes]
  | cons p ps ih =>
    simp only [applyNodes,List.map_cons,List.sum_cons,m2B_mul] at ih ⊢
    rw [ih,mul_add]
    ac_rfl

private theorem nodes_scale (ps:Nodes) (a:FE2) (f:List FE2→FE2) :
    applyNodes ps (fun x => a * f x) = a * applyNodes ps f := by
  induction ps with
  | nil => simp [applyNodes]
  | cons p ps ih =>
    simp only [applyNodes,List.map_cons,List.sum_cons,m2B_mul] at ih ⊢
    rw [ih,mul_add,mul_left_comm p.1]

private theorem nodes_sum (ps:Nodes) (n:Nat) (f:Nat→List FE2→FE2) :
    applyNodes ps (fun x => sumRangeFE2 n fun j => f j x) =
      sumRangeFE2 n fun j => applyNodes ps (f j) := by
  simp only [sumRangeFE2_eq]
  induction n with
  | zero => simp [applyNodes,m2B_mul]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [nodes_add,ih]

private theorem nodes_congr (ps:Nodes) {f g:List FE2→FE2} (h:∀ x, f x = g x) :
    applyNodes ps f=applyNodes ps g:=congrArg (applyNodes ps) (funext h)

-- Reuse the prepared node weight across all 64 coordinates. Fold
-- directly into the accumulator instead of allocating a list per entry.
private def combineSelectors (i:Nat) : List (PreparedField × Array FE2) → FE2
  | [] => 0
  | p::ps => m2PreparedAddLeft (combineSelectors i ps) p.1 (p.2.getD i 0)

private theorem combineSelectors_eq (i:Nat) (ps:Nodes) :
    combineSelectors i (ps.map fun p => (prepareField p.1,selector p.2)) =
      applyNodes ps fun x => (selector x).getD i 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,combineSelectors,ih,m2PreparedAddLeft_eq,m2Prepared_eq,
      applyNodes,List.sum_cons,m2B_mul,add_comm]
    rfl

private def combinedTable (ps:Nodes) : Array FE2 :=
  let tab:=ps.map fun p => (prepareField p.1,selector p.2)
  Array.ofFn (n:=64) fun i => combineSelectors i.val tab

private theorem combinedTable_eq (ps:Nodes) (i:Nat) (hi:i<64) :
    (combinedTable ps).getD i 0=applyNodes ps (fun x => (selector x).getD i 0) := by
  simp [combinedTable,Array.getD_eq_getD_getElem?,hi,combineSelectors_eq]

private def combineMask (h:Array FE2) : SegmentMask :=
  ⟨Array.ofFn (n:=5) fun i => skipState h i.val,h.getD 30 0,h.getD 31 0⟩

private theorem combineMask_eq (h:Array FE2) (i:Nat) :
    skipOf (combineMask h) h i=skipState h i := by
  by_cases hi:i<5 <;> simp [skipOf,hi,combineMask,Array.getD_eq_getD_getElem?]

private theorem weightedState (ps:Nodes) (rows:StateRows) (part:StatePart) (i:Nat)
    (hi:i/8<64) :
    applyNodes ps (fun x => stateDot rows (selector x) part i) =
      stateDot rows (combinedTable ps) part i := by
  simp only [stateDot,m2B_mul,combinedTable_eq _ _ hi]
  simp only [mul_comm _ ((rows.read part).getD (i%8) 0)]
  rw [nodes_scale]

private theorem combinedSegment (ps:Nodes) (r:List FE2) (rows:StateRows)
    (w:Nat→FE2) (msg:FE2) (j:Nat) (hj:j≤4)
    (len:∀ p∈ps, p.2.length=6) :
    applyNodes ps (fun x => cachedSegment (maskOf x (selector x)) j r (selector x) rows w msg) =
      cachedSegment (combineMask (combinedTable ps)) j r (combinedTable ps) rows w msg := by
  let h:=combinedTable ps
  have hw (i:Nat) (hi:i<64) :
      applyNodes ps (fun x => eqAtFB x i)=h.getD i 0 := by
    rw [show h=combinedTable ps from rfl,combinedTable_eq _ _ hi]
    unfold applyNodes
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hn:=len p hp
    dsimp only
    rw [selector_eq,eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (by rw [hn]; exact hi),eqAtFB_eq]
  have direct (base:Nat) (hb:base≤200) (part:StatePart) :
      applyNodes ps (fun x => groupDot rows (selector x) w part base) =
        groupDot rows h w part base := by
    simp only [groupDot_eq,m2B_mul]
    rw [nodes_sum]
    simp only [sumRangeFE2_eq]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [nodes_scale,weightedState _ _ _ _ (by lia)]
  have group (a:Nat) (hb:a≤200) (part:StatePart) (t:Array FE2) :
      (if blank t a then 0 else groupDot rows t w part a)=groupDot rows t w part a:=by
    split
    · next hz =>
      rw [groupDot_eq,sumRangeFE2_eq]
      symm
      exact sum_eq_zero fun i hi => by rw [blank_state t a i (mem_range.mp hi) hz,m2B_mul,mul_zero]
    · rfl
  have last (t:Array FE2) :
      (if blank t 200 && blank t 0 then 0 else groupDot rows t w .output 200 +
         groupDot rows t w .shifted 0)=groupDot rows t w .output 200+groupDot rows t w .shifted 0:=by
    split
    · next hz =>
      obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hz
      rw [←group 200 (by decide) _ t,←group 0 (by decide) _ t,ha,hb]
      simp
    · rfl
  simp only [cachedSegment,skipOf_eq,combineMask_eq,skipState]
  by_cases he:j=4
  · simp only [he,↓reduceIte,last,maskOf,combineMask,SPB.streamSlotB,Nat.one_ne_zero,↓reduceIte]
    simp only [segmentMessage_eq]
    simp only [nodes_add]
    apply congrArg₂ (· + ·)
    · exact congrArg₂ (· + ·) (direct 200 (by decide) .output) (direct 0 (by decide) .shifted)
    · simp only [mul_comm _ msg,nodes_scale,nodes_add,hw 30 (by decide),hw 31 (by decide)]
      rw [mul_comm msg]
  · simp only [he,↓reduceIte,group (25*j) (by lia)]
    exact direct _ (by lia) _



structure RowData where
  states:StateRows
  message:FE2

private def rowData (r lo:List FE2) (s p:Array FE2) (B:Array (Array FE2)) (k:Nat):RowData :=
  ⟨pointRows r lo p,messageDot (r.take 12) lo s (coeff B k)⟩

-- The last sumcheck point fixes coordinates 4 through 15. Only the first four
-- coordinates vary as we combine the eight pairs of low indices.
private structure Groups where
  before : FE2
  edge : FE2
  after : FE2
  carry : FE2

-- Accumulate the unreduced products in a single field dot product.
@[inline] private def rowSum (n:Nat) (left right:Nat→GatherFactor) : FE2 :=
  sumU (fun t => preparedProduct (left t) (right t)) 0 n

private theorem rowSum_eq (n:Nat) (left right:Nat→FE2) :
    rowSum n (fun t => prepareGatherFactor (left t)) (fun t => prepareGatherFactor (right t)) =
      sumRangeFE2 n (fun t => m2B (left t) (right t)) := by
  simp only [rowSum,preparedProduct_eq,sumU_eq,Nat.sub_zero,←List.range_eq_range',fin_m2U,
    ←E2V.sumF_eq_sum,E2V.sumF_map_range,sumRangeFE2_eq]

open Lvm6.Subfield32.Fast.Batched (Pairs pairSum packPairs)
private theorem pairSum_eq (n:Nat) (f g:Nat→GatherFactor) :
    pairSum (packPairs n f) (packPairs n g) = rowSum (2*n) f g :=
  Lvm6.Subfield32.Fast.Batched.pairSum_eq n f g

-- Use a fixed schedule of columns for each of the four sums. The
-- innermost loop only has to accumulate the six unreduced limbs.
private def beforeCols : Array Nat :=
  #[0,1,2,3,4,5,6,7,8,9,10,16,17,18,19,20,21,22,23,24,25,26]
private def edgeCols : Array Nat := #[11,27]
private def afterCols : Array Nat := #[12,13,14,15,28,29,30,31]

@[inline] private def colSum (cols:Array Nat) (h s:Nat→GatherFactor) (base:Nat) : FE2 :=
  sumArrU cols fun i => preparedProduct (h i) (s (base+i))

private theorem colSum_eq (cols:Array Nat) (h s:Nat→FE2) (base shift:Nat)
    (keep:Nat→Prop) [DecidablePred keep] (nd:cols.toList.Nodup)
    (indices:cols.toList.toFinset=(range 32).filter keep) :
    colSum cols (fun i => prepareGatherFactor (h i)) (fun i => prepareGatherFactor (s i))
      (base+shift) =
      sumRangeFE2 32 (fun i => if keep i then m2B (h i) (s (base+i+shift)) else 0) := by
  simp only [colSum,sumArrU_eq,preparedProduct_eq,fin_m2U,sumRangeFE2_eq]
  rw [←List.sum_toFinset _ nd,indices,Finset.sum_filter]
  simp only [Nat.add_right_comm base shift]

private structure StateCols where
  before:Pairs
  edge:Pairs
  after:Pairs
  next:Pairs

private def pairsAt (cols:Array Nat) (f:Nat→GatherFactor) (base n:Nat) : Pairs :=
  packPairs n fun i => f (base + cols.getD i 0)

private theorem pairsAt_eq (cols:Array Nat) (h s:Nat→GatherFactor) (base n:Nat) (hn:cols.size=2*n) :
    pairSum (pairsAt cols h 0 n) (pairsAt cols s base n) = colSum cols h s base := by
  unfold pairsAt
  rw [pairSum_eq]
  simp only [rowSum,colSum,sumU_eq,sumArrU_eq,Nat.sub_zero,←List.range_eq_range',Nat.zero_add,←hn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h':i<cols.size:=by simpa using hi
    simp [Array.getD_eq_getD_getElem?,h']

private def inputCols (s:Nat→GatherFactor) (c:Nat) : StateCols :=
  let base:=32*c
  ⟨pairsAt beforeCols s base 11,pairsAt edgeCols s base 1,
   pairsAt afterCols s base 4,pairsAt beforeCols s (base+1) 11⟩

private def rowCols (h:Nat→GatherFactor) : StateCols :=
  let b:=pairsAt beforeCols h 0 11
  ⟨b,pairsAt edgeCols h 0 1,pairsAt afterCols h 0 4,b⟩

private def blocks (h s:StateCols) : Groups :=
  ⟨pairSum h.before s.before,pairSum h.edge s.edge,pairSum h.after s.after,pairSum h.next s.next⟩

private def collect (h s:Nat→GatherFactor) (c:ℕ) : Groups :=
  blocks (rowCols h) (inputCols s c)

private theorem collect_eq (h s:Nat→FE2) (c:ℕ) :
    collect (fun i => prepareGatherFactor (h i)) (fun i => prepareGatherFactor (s i)) c =
    ⟨sumRangeFE2 32 (fun i => if i%16 < 11 then m2B (h i) (s (32*c+i+0)) else 0),
     sumRangeFE2 32 (fun i => if i%16=11 then m2B (h i) (s (32*c+i+0)) else 0),
     sumRangeFE2 32 (fun i => if 11 < i%16 then m2B (h i) (s (32*c+i+0)) else 0),
     sumRangeFE2 32 (fun i => if i%16 < 11 then m2B (h i) (s (32*c+i+1)) else 0)⟩ := by
  have a:=colSum_eq beforeCols h s (32*c) 0 (fun i => i%16 < 11)
    (by decide +kernel) (by decide +kernel)
  have b:=colSum_eq edgeCols h s (32*c) 0 (fun i => i%16=11)
    (by decide +kernel) (by decide +kernel)
  have d:=colSum_eq afterCols h s (32*c) 0 (fun i => 11 < i%16)
    (by decide +kernel) (by decide +kernel)
  have e:=colSum_eq beforeCols h s (32*c) 1 (fun i => i%16 < 11)
    (by decide +kernel) (by decide +kernel)
  simp only [Nat.add_zero] at a b d
  simp only [collect,blocks,rowCols,inputCols,pairsAt_eq beforeCols _ _ _ 11 (by decide),
    pairsAt_eq edgeCols _ _ _ 1 (by decide),pairsAt_eq afterCols _ _ _ 4 (by decide),
    a,b,d,e,Nat.add_zero]

private def reweight (low:LowRow) (g:Groups) : FE2 × FE2 × FE2 :=
  (m2B low.same ((g.before+g.edge)+g.after),m2B low.storedEdge g.edge + m2B low.same g.after,
   (m2B low.next g.before + m2B low.carry g.carry) + m2B low.nextEdge g.edge)

-- Each low coefficient is shared by all eight groups of a row.
-- Accumulate the two or three products before reducing their limbs.
@[inline] private def scaleGroups (low:LowRow) : Groups → FE2 × FE2 × FE2 :=
  let a:=prepareField low.same
  let b:=prepareField low.storedEdge
  let c:=prepareField low.next
  let d:=prepareField low.carry
  let e:=prepareField low.nextEdge
  fun g => (m2Prepared a ((g.before+g.edge)+g.after),
    m2PreparedAdd2 g.edge b g.after a,
    m2PreparedAdd3 g.before c g.carry d g.edge e)

private theorem scaleGroups_eq (low:LowRow) : scaleGroups low = reweight low := by
  funext g
  simp only [scaleGroups,reweight,m2PreparedAdd2_eq,m2PreparedAdd3_eq,
    m2Prepared_eq,m2PreparedRight,m2B_mul,add_assoc]
  rfl

private def matrixFactors (a:Array (Array FE2)) : Array (Array GatherFactor) :=
  a.map fun row => row.map prepareGatherFactor

@[inline] private def factorAt (a:Array (Array GatherFactor)) (i j:Nat) : GatherFactor :=
  (a.getD i #[]).getD j (prepareGatherFactor 0)

private theorem factorAt_eq (a:Array (Array FE2)) (i j:Nat) :
    factorAt (matrixFactors a) i j = prepareGatherFactor ((a.getD i #[]).getD j 0) := by
  simp only [factorAt,matrixFactors,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases a[i]? <;> simp

-- For a column j, the same eleven entries of the middle tensor are
-- used in every row. Materialize the columns before contracting the rows.
private def highColumns (sp:Nat→GatherFactor) : Array Pairs :=
  Array.ofFn (n:=18) fun c => packPairs 6 fun j => if j<11 then sp (17*j+c.val) else gf0

private theorem dotPrepared (a b:Nat→GatherFactor) (n:Nat) :
    dotGFArr (Array.ofFn (n:=n) fun j => a j.val) (Array.ofFn (n:=n) fun j => b j.val) 0 0 n =
      rowSum n a b := by
  rw [dotGFArr_eq,rowSum,sumU_eq,sumU_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have h:j<n:=by simpa [List.mem_range'] using hj
  simp [Array.getD_eq_getD_getElem?,h]
  rfl

private def highRow (d:Nat→FE2) (columns:Array Pairs) : Array FE2 :=
  let v:=packPairs 6 fun j => prepareGatherFactor (d j)
  Array.ofFn (n:=18) fun c => pairSum v (columns.getD c.val ⟨#[],0⟩)

private theorem highRow_eq (d:Nat→FE2) (sp:Nat→GatherFactor) :
    highRow d (highColumns sp) =
      Array.ofFn (n:=18) fun c => rowSum 11 (fun j => prepareGatherFactor (d j))
        (fun j => sp (17*j+c.val)) := by
  apply Array.ext
  · simp [highRow]
  · intro i hi _
    have h:i<18:=by simpa [highRow] using hi
    simp only [highRow,Array.getElem_ofFn,Array.getD_eq_getD_getElem?,highColumns,Array.getElem?_ofFn,h,↓reduceDIte,
      Option.getD_some,pairSum_eq,rowSum,sumU_eq,Nat.sub_zero,←List.range_eq_range',
      ←E2V.sumF_eq_sum,E2V.sumF_map_range]
    change ∑ j∈range (11+1), (preparedProduct (prepareGatherFactor (d j))
      (if j < 11 then sp (17*j+i) else gf0)).fin = _
    rw [sum_range_succ]
    have hz:preparedProduct (prepareGatherFactor (d 11)) gf0 = U6.zero := by
      simp [preparedProduct,gf0,U6.zero,Nine.fast_eq,bmul64]
    rw [ite_eq_right (by decide : ¬11<11),hz,fin_zero,add_zero]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.mp hj)]

-- For a pair on a diagonal, the two entries either come from the
-- same column or straddle the boundary. Cache the pair contributions
-- for both cases. A change of offset only moves the boundary.
private structure Diagonal where
  values : Array (GatherFactor × GatherFactor)
  sums : Array FE2

-- The sixteen rotations share the same factors. Only their pair
-- boundaries change. Prepare each coefficient once.
private def diagonalWeights (v:Nat→GatherFactor) : Array Pairs :=
  let table:=Array.ofFn (n:=16) fun j => v j.val
  Array.ofFn (n:=16) fun c => packPairs 8 fun j =>
    table.getD ((j+c.val)%16) gf0

private theorem diagonalWeights_eq (v:Nat→GatherFactor) :
    diagonalWeights v=Array.ofFn (n:=16) fun c => packPairs 8 fun j => v ((j+c.val)%16) := by
  unfold diagonalWeights
  dsimp only
  apply congrArg (Array.ofFn (n:=16))
  funext c
  apply congrArg (packPairs 8)
  funext j
  have hj:(j+c.val)%16<16:=Nat.mod_lt _ (by decide)
  simp [Array.getD_eq_getD_getElem?,hj]

private def columnMajor (m:Array (Array GatherFactor)) : Array Diagonal :=
  Array.ofFn (n:=3) fun q =>
    let col:=Array.ofFn (n:=8) fun i => (factorAt m (2*i.val) q.val,
      factorAt m (2*i.val+1) q.val)
    let pre:=col.foldl (fun a z => a.push (a.getD (a.size-1) 0 + (preparedProduct z.1 z.2).fin)) #[0]
    ⟨col,pre⟩

private def columnPair (m:Array Diagonal) (q j:Nat) : GatherFactor × GatherFactor :=
  ((m.getD q ⟨#[],#[]⟩).values.getD j (gf0,gf0))

private def partialBias (m:Array Diagonal) (q j:Nat) : FE2 :=
  (m.getD q ⟨#[],#[]⟩).sums.getD j 0

private def diagonalPair (m:Array Diagonal) (q cut gap j:Nat) : GatherFactor × GatherFactor :=
  if j<cut then columnPair m q j
  else if cut<j ∨ gap=0 then columnPair m (q+1) j
  else ((columnPair m q j).1,(columnPair m (q+1) j).2)

private def diagBias (m:Array Diagonal) (q cut gap:Nat) : FE2 :=
  let tail:=partialBias m (q+1) 8 - partialBias m (q+1) (cut+gap)
  let bridge:=if gap=0 then 0 else
    (preparedProduct (columnPair m q cut).1 (columnPair m (q+1) cut).2).fin
  partialBias m q cut + bridge + tail

-- Read each pair directly from the two columns. The words on a
-- diagonal do not need their own array.
@[inline] private def sumDiagonal (p:Pairs) (m:Array Diagonal) (q cut gap:Nat) (bias:FE2) : FE2 :=
  let left:=(m.getD q ⟨#[],#[]⟩).values
  let right:=(m.getD (q+1) ⟨#[],#[]⟩).values
  let v:=sumU (fun i =>
    if h:i<p.words.size ∧ i<8 then
      let a:=p.words[i]'h.1
      let b:=if i<cut then left.getD i (gf0,gf0)
        else if cut < i ∨ gap=0 then right.getD i (gf0,gf0)
        else ((left.getD i (gf0,gf0)).1,(right.getD i (gf0,gf0)).2)
      preparedProduct
        ⟨a.1.re ^^^ b.2.re,a.1.im ^^^ b.2.im,a.1.mix ^^^ b.2.mix,
         a.1.reversedRe ^^^ b.2.reversedRe,a.1.reversedIm ^^^ b.2.reversedIm,a.1.reversedMix ^^^ b.2.reversedMix⟩
        ⟨a.2.re ^^^ b.1.re,a.2.im ^^^ b.1.im,a.2.mix ^^^ b.1.mix,
         a.2.reversedRe ^^^ b.1.reversedRe,a.2.reversedIm ^^^ b.1.reversedIm,a.2.reversedMix ^^^ b.1.reversedMix⟩
      else U6.zero) 0 p.words.size
  v + p.bias + bias

private theorem sumDiagonal_eq (p:Pairs) (m:Array Diagonal) (q cut gap:Nat) (bias:FE2) :
    sumDiagonal p m q cut gap bias=pairSum p ⟨Array.ofFn (n:=8) fun i =>
      diagonalPair m q cut gap i.val,bias⟩ := by
  unfold sumDiagonal pairSum
  simp only [Array.size_ofFn]
  congr 3
  funext i
  split <;> simp only [*,Array.getElem_ofFn]
  rfl

private def rotatedDot (m:Array Diagonal) (u:Array Pairs) (c:Nat) : FE2 :=
  let n:=16-c%16
  let q:=c/16
  let p:=u.getD (c%16) ⟨#[],0⟩
  sumDiagonal p m q (n/2) (n%2) (diagBias m q (n/2) (n%2))

private theorem columnPair_eq (m:Array (Array GatherFactor)) (q i:Nat) (hq:q<3) (hi:i<8) :
    columnPair (columnMajor m) q i = (factorAt m (2*i) q,factorAt m (2*i+1) q) := by
  simp [columnPair,columnMajor,Array.getD_eq_getD_getElem?,hq,hi]

private theorem partialBias_eq (m:Array (Array GatherFactor)) (q i:Nat) (hq:q<3) (hi:i≤8) :
    partialBias (columnMajor m) q i =
      ∑ j∈range i,(preparedProduct (factorAt m (2*j) q) (factorAt m (2*j+1) q)).fin := by
  let col:=Array.ofFn (n:=8) fun j => (factorAt m (2*j.val) q,factorAt m (2*j.val+1) q)
  let step:=fun (a:Array FE2) (z:GatherFactor × GatherFactor) =>
    a.push (a.getD (a.size-1) 0 + (preparedProduct z.1 z.2).fin)
  let a:=col.foldl step #[0]
  have h : a.size = 9 ∧ ∀ t<9, a.getD t 0 =
      ∑ j∈range t,(preparedProduct (factorAt m (2*j) q) (factorAt m (2*j+1) q)).fin := by
    let f:=fun j => (preparedProduct (factorAt m (2*j) q) (factorAt m (2*j+1) q)).fin
    have aux (n:Nat) (hn:n≤8) :
        let a:=(col.toList.take n).foldl step #[0]
        a.size=n+1 ∧ ∀ t<n+1,a.getD t 0=∑ j∈range t,f j := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h:=ih (by lia)
        have he:n<col.toList.length:=by simp [col]; lia
        rw [List.take_succ_eq_append_getElem he,List.foldl_append,List.foldl_cons,List.foldl_nil]
        let b:=(col.toList.take n).foldl step #[0]
        have hb:b.size=n+1:=h.1
        have hc:col.toList[n]=(factorAt m (2*n) q,factorAt m (2*n+1) q):=by simp only [Array.getElem_toList,col,Array.getElem_ofFn]
        rw [hc]
        refine ⟨by simp only [step,Array.size_push,hb,b],?_⟩
        intro t ht
        by_cases ht':t<n+1
        · change (b.push (b.getD (b.size-1) 0+f n)).getD t 0 = _
          simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push_lt (show t<b.size from hb.symm ▸ ht')]
          have hh : b.getD t 0 = ∑ j ∈ range t, f j := h.2 t ht'
          simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (show t<b.size from hb.symm ▸ ht')] using hh
        · have ht'':t=n+1:=by lia
          subst t
          have hb':b.getD (b.size-1) 0 = b.getD n 0:=by
            simp [hb]
          rw [sum_range_succ]
          change (b.push (b.getD (b.size-1) 0+f n)).getD (n+1) 0 = _
          rw [hb',h.2 n (by lia)]
          simp only [Array.getD_eq_getD_getElem?,←hb,Array.getElem?_push_size,Option.getD_some]
    have t:=aux 8 le_rfl
    simpa only [a,←Array.foldl_toList,show col.toList.take 8=col.toList by simp [col]] using t
  simp only [partialBias,columnMajor,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,hq,↓reduceDIte,
    Option.getD_some]
  simpa only [a,col,step,Array.getD_eq_getD_getElem?] using h.2 i (by lia)

private theorem rotatedDot_eq (m:Array (Array GatherFactor)) (v:Nat→GatherFactor)
    (c:Nat) (hc:c<32) :
    rotatedDot (columnMajor m) (diagonalWeights v) c =
      rowSum 16 (fun j => v ((j+c)%16)) (fun j => factorAt m j ((j+c)/16)) := by
  let n:=16-c%16
  let q:=c/16
  let w:=fun i => factorAt m i ((i+c)/16)
  have hq:q<3:=by unfold q; lia
  have hq':q+1<3:=by unfold q; lia
  have hn:n≤16:=by unfold n; lia
  have hc' : n/2+n%2≤8:=by lia
  have hx : ∀ j<8, diagonalPair (columnMajor m) q (n/2) (n%2) j = (w (2*j),w (2*j+1)) := by
    intro j hj
    simp only [diagonalPair,columnPair_eq _ _ _ hq hj,columnPair_eq _ _ _ hq' hj,w]
    unfold n q
    split
    · rw [show (2*j+c)/16=c/16 by lia,show (2*j+1+c)/16=c/16 by lia]
    · split
      · rw [show (2*j+c)/16=c/16+1 by lia,show (2*j+1+c)/16=c/16+1 by lia]
      · rw [show (2*j+c)/16=c/16 by lia,show (2*j+1+c)/16=c/16+1 by lia]
  have hy : diagBias (columnMajor m) q (n/2) (n%2) = (packPairs 8 w).bias := by
    let h:=fun j => (preparedProduct (w (2*j)) (w (2*j+1))).fin
    have h0: (packPairs 8 w).bias = ∑ j∈range 8,h j:=by
      simp only [packPairs,sumArrU_eq,Array.toList_ofFn,List.ofFn_eq_map,List.map_map]
      have hh:(List.finRange 8).toFinset=Finset.univ:=by ext; simp
      rw [← List.sum_toFinset _ (List.nodup_finRange 8),hh]
      exact Fin.sum_univ_eq_sum_range h 8
    rw [h0]
    have head : partialBias (columnMajor m) q (n/2) = ∑ j∈range (n/2),h j := by
      rw [partialBias_eq _ _ _ hq (by lia)]
      apply sum_congr rfl
      intro j hj
      have hj':j<n/2:=mem_range.mp hj
      unfold h w q
      unfold n at hj'
      rw [show (2*j+c)/16=c/16 by lia,show (2*j+1+c)/16=c/16 by lia]
    let t:=fun j => (preparedProduct (factorAt m (2*j) (q+1)) (factorAt m (2*j+1) (q+1))).fin
    have tail : partialBias (columnMajor m) (q+1) 8 - partialBias (columnMajor m) (q+1) (n/2+n%2) =
        (∑ j∈range 8,h j) - ∑ j∈range (n/2+n%2),h j := by
      rw [partialBias_eq _ _ _ hq' (by lia),partialBias_eq _ _ _ hq' hc']
      change (∑ j∈range 8,t j) - ∑ j∈range (n/2+n%2),t j = _
      have sub (a:Nat→FE2) (b:Nat) (hb:b≤8) :
          (∑ j∈range 8,a j) - ∑ j∈range b,a j = ∑ j∈range (8-b),a (b+j) := by
        conv_lhs =>
          arg 1
          arg 1
          rw [show 8=b+(8-b) by lia]
        rw [sum_range_add,add_sub_cancel_left]
      rw [sub _ _ hc',sub _ _ hc']
      apply sum_congr rfl
      intro j hj
      have hj':j<8-(n/2+n%2):=mem_range.mp hj
      unfold n at hj'
      unfold h t w n q
      rw [show (2*((16-c%16)/2+(16-c%16)%2+j)+c)/16=c/16+1 by lia,
        show (2*((16-c%16)/2+(16-c%16)%2+j)+1+c)/16=c/16+1 by lia]
    unfold diagBias
    dsimp only
    rw [head,tail]
    split
    · rename_i hgap
      rw [hgap,Nat.add_zero]
      abel
    · rename_i hgap
      have hg:n%2=1:=by lia
      have hi:n/2<8:=by lia
      rw [columnPair_eq _ _ _ hq hi,columnPair_eq _ _ _ hq' hi,hg,sum_range_succ h (n/2)]
      have he:h (n/2)=(preparedProduct (factorAt m (2*(n/2)) q)
          (factorAt m (2*(n/2)+1) (q+1))).fin:=by
        unfold h w n q
        rw [show (2*((16-c%16)/2)+c)/16=c/16 by lia,
          show (2*((16-c%16)/2)+1+c)/16=c/16+1 by lia]
      rw [he]
      abel
  have hp: (diagonalWeights v).getD (c%16) ⟨#[],0⟩ = packPairs 8 (fun j => v ((j+c)%16)) := by
    simp [diagonalWeights_eq,Array.getD_eq_getD_getElem?,Nat.mod_lt _ (by decide : 0<16)]
  have hw: (Array.ofFn (n:=8) fun i => diagonalPair (columnMajor m) q (n/2) (n%2) i.val) =
      (packPairs 8 w).words := by
    simp only [packPairs]
    apply Array.ext
    · simp
    · intro i hi _
      simp only [Array.getElem_ofFn]
      exact hx i (by simpa using hi)
  unfold rotatedDot
  dsimp only
  rw [sumDiagonal_eq]
  change pairSum ((diagonalWeights v).getD (c%16) ⟨#[],0⟩)
    ⟨Array.ofFn (n:=8) fun i => diagonalPair (columnMajor m) q (n/2) (n%2) i.val,
     diagBias (columnMajor m) q (n/2) (n%2)⟩ = _
  rw [hp,hw,hy]
  exact pairSum_eq 8 _ w

-- Sliding correlations against a four-bit multilinear weight.
-- Each level reduces all adjacent halves at the same time.
private def slide (w:Array FE2) : List FE2 → Array FE2
  | [] => w
  | r :: rs =>
    let d := 2^rs.length
    let p := prepareField r
    let next := Array.ofFn (n:=w.size-d) fun i =>
      let a := w.getD i.val 0
      let b := w.getD (i.val+d) 0
      b + m2Prepared p (a+b)
    slide next rs

private theorem slide_eq (w:Array FE2) (rs:List FE2) (j:Nat)
    (hj:j+2^rs.length ≤ w.size) :
    (slide w rs).getD j 0 =
      ∑ i∈range (2^rs.length), E2V.eqAtF rs.reverse i * w.getD (j + (2^rs.length-1-i)) 0 := by
  induction rs generalizing w j with
  | nil => simp [slide]
  | cons r rs ih =>
    let d := 2^rs.length
    let a := Array.ofFn (n:=w.size-d) fun i =>
      let x := w.getD i.val 0
      let y := w.getD (i.val+d) 0
      y + m2Prepared (prepareField r) (x+y)
    have hd : 0 < d := Nat.two_pow_pos _
    have h : j+2^rs.length ≤ a.size := by
      rw [List.length_cons,pow_succ,mul_two] at hj
      simp only [a,Array.size_ofFn,d]
      lia
    rw [slide,ih a j h,List.length_cons,pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    have hx : j+(2^rs.length-1-i) < w.size - d := by
      rw [List.length_cons,pow_succ,mul_two] at hj
      unfold d
      lia
    have e : (d+i)%d = i := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt hlt]
    have e' : (d+i)/d = 1 := by rw [Nat.add_comm,Nat.add_div_right _ hd,Nat.div_eq_of_lt hlt]
    have hv (k:Nat) : E2V.eqAtF rs.reverse k = E2V.eqAtF rs.reverse (k%d) := by
      rw [E2V.eqAtF_mod rs.reverse k,List.length_reverse]
    have hi0 : i/d=0 := Nat.div_eq_of_lt hlt
    simp only [a,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,hx,↓reduceDIte,Option.getD_some,
      m2Prepared_eq,m2B_mul,List.reverse_cons,E2V.eqAtF_append,List.length_reverse]
    rw [hv (d+i),e,e',hi0]
    simp only [E2V.eqAtF_succ,E2V.eqAtF_nil,mul_one]
    simp only [show j+(2^rs.length-1-i)+d = j+(2^rs.length*2-1-i) by unfold d; lia,
      show j+(2^rs.length*2-1-(i+2^rs.length)) = j+(2^rs.length-1-i) by lia]
    simp only [show (0:Nat)%2 ≠ 1 by decide,↓reduceIte,ite_true,mul_two]
    rw [show j+(2^rs.length+2^rs.length-1-(2^rs.length+i)) = j+(2^rs.length-1-i) by lia]
    ring

private theorem slide_size (w:Array FE2) (rs:List FE2) :
    (slide w rs).size = w.size - (2^rs.length - 1) := by
  induction rs generalizing w with
  | nil => simp [slide]
  | cons r rs ih =>
    rw [slide,ih,Array.size_ofFn,List.length_cons,pow_succ,mul_two]
    have h := Nat.two_pow_pos rs.length
    lia

private def diagonalWindow (m:Array (Array FE2)) (v:List FE2) :=
  let src := Array.ofFn (n:=34) fun i => (m.getD (15-i.val%16) #[]).getD (i.val/16) 0
  slide src v.reverse

private theorem diagonalWindow_eq (m:Array (Array FE2)) (v:List FE2) (hv:v.length=4)
    (c:Nat) (hc:c<19) :
    (diagonalWindow m v).getD c 0 =
      sumRangeFE2 16 (fun j =>
        m2B ((eqKernelAFB v).getD ((j+c)%16) 0) ((m.getD j #[]).getD ((j+c)/16) 0)) := by
  unfold diagonalWindow
  rw [slide_eq _ _ _ (by simp [hv]; omega),List.reverse_reverse,List.length_reverse,hv,
    sumRangeFE2_eq]
  have hi (j:Nat) (hj:j<16) : (eqKernelAFB v).getD j 0 = E2V.eqAtF v j := by
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (by rw [hv]; exact hj)]
  let p (i:Nat) := 15-(c+(15-i))%16
  let q (j:Nat) := (j+c)%16
  have inv (i:Nat) (h:i<16) : q (p i) = i := by unfold p q; omega
  have inv' (i:Nat) (h:i<16) : p (q i) = i := by unfold p q; omega
  apply Finset.sum_nbij' p q
    (by intro i h;exact mem_range.mpr (by unfold p; omega))
    (by intro i h;exact mem_range.mpr (by unfold q; omega))
    (fun i h => inv i (mem_range.mp h)) (fun i h => inv' i (mem_range.mp h))
  intro i h
  have hlt := mem_range.mp h
  rw [m2B_mul,hi _ (by omega),show (p i+c)%16 = i from inv i hlt,show (p i+c)/16 = (c+(15-i))/16 by unfold p; omega]
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,show c + (2^4-1-i) < 34 by omega,
    ↓reduceDIte,Option.getD_some]
  rfl

private def midRow (m:Array (Array GatherFactor)) (weights:Array Pairs) : Array FE2 :=
  let columnsB:=columnMajor m
  Array.ofFn (n:=19) fun c => rotatedDot columnsB weights c.val

private theorem rotatedMid (m:Array (Array GatherFactor)) (v:Nat→GatherFactor) :
    midRow m (diagonalWeights v) =
    Array.ofFn (n:=19) fun c => rowSum 16 (fun j => v ((j+c.val)%16))
      (fun j => factorAt m j ((j+c.val)/16)) := by
  unfold midRow
  dsimp only
  apply Array.ext
  · simp
  · intro i hi _
    simp only [Array.getElem_ofFn]
    exact rotatedDot_eq m v i (by simp at hi; lia)

-- Each row of the carry matrix uses one coefficient three times.
-- Cache its reversed words and prepare the products as they are formed.
@[inline] private def preparedCarry (f:Nat→FE2) (x:Nat→Nat→FE2) : Array (Array GatherFactor) :=
  Array.ofFn (n:=16) fun j =>
    let a:=prepareField (f j.val)
    Array.ofFn (n:=3) fun k => prepareGatherFactor (m2Prepared a (x j.val k.val))

private theorem preparedCarry_eq (f:Nat→FE2) (x:Nat→Nat→FE2) :
    preparedCarry f x = matrixFactors (carryProducts f x) := by
  simp only [preparedCarry,matrixFactors,carryProducts,Array.map_ofFn,Function.comp_def,m2Prepared_eq]

@[specialize] private def prepareMessage (a b d s:ℕ→FE2) (vt:Array Pairs) (columns:Array Pairs) : Array (Array GatherFactor) :=
  let high:=highRow d columns
  let last:=prepareField (d 11)
  let edge:=Array.ofFn (n:=18) fun c => high.getD c.val 0 + m2Prepared last (s (187+c.val))
  let bs:=preparedCarry b fun j q => (if j<12 then edge else high).getD (j+q) 0
  let mid:=midRow bs vt
  preparedCarry a fun i q => mid.getD (i+1+q) 0

-- The columns and their prefix sums are shared across low choices.
-- The message contraction uses the first seventeen packed coefficients.
@[specialize] private def finishMessage (columnsA:Array Diagonal) (ut:Array Pairs) (w:Array GatherFactor) : FE2 :=
  rowSum 17 (fun l => w.getD l gf0) fun l =>
    prepareGatherFactor (rotatedDot columnsA ut (1+l))

private theorem rotatedFinish (m:Array (Array GatherFactor)) (v w:Nat→GatherFactor) :
    rowSum 17 w (fun l => prepareGatherFactor (rotatedDot (columnMajor m)
      (diagonalWeights v) (1+l))) =
    rowSum 17 w (fun l => prepareGatherFactor (rowSum 16 (fun i => v ((i+1+l)%16))
      (fun i => factorAt m i ((i+1+l)/16)))) := by
  simp only [rowSum,sumU_eq,Nat.sub_zero,←List.range_eq_range',←E2V.sumF_eq_sum,E2V.sumF_map_range]
  refine sum_congr rfl fun l hl => ?_
  have h:=mem_range.mp hl
  rw [rotatedDot_eq m v (1+l) (by omega)]
  simp only [rowSum,sumU_eq,Nat.sub_zero,←List.range_eq_range',←E2V.sumF_eq_sum,E2V.sumF_map_range,Nat.add_assoc]

private theorem finishMessage_eq (m:Array (Array GatherFactor)) (u w:Nat→FE2) :
    finishMessage (columnMajor m) (diagonalWeights (fun i => prepareGatherFactor (u i))) (packBand 25 w) = rowSum 17 (fun l => prepareGatherFactor (w l))
      (fun l => prepareGatherFactor (rowSum 16 (fun i => prepareGatherFactor (u ((i+1+l)%16)))
        (fun i => factorAt m i ((i+1+l)/16)))) :=
  by
    rw [← rotatedFinish m (fun i => prepareGatherFactor (u i)) (fun l => prepareGatherFactor (w l))]
    simp only [finishMessage,rowSum,sumU_eq,Nat.sub_zero,←List.range_eq_range']
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [band_at _ _ _ (by have := List.mem_range.mp hj; lia)]

-- The paired-product implementation remains the general fallback.
private def messageRows (a b d s:Nat→FE2) (v:List FE2) (columns:Array Pairs) :=
  let high := highRow d columns
  let last := prepareField (d 11)
  let edge := Array.ofFn (n:=18) fun c => high.getD c.val 0 + m2Prepared last (s (187+c.val))
  let bs := carryProducts b fun j q => (if j<12 then edge else high).getD (j+q) 0
  let mid := diagonalWindow bs v
  carryProducts a fun i q => mid.getD (i+1+q) 0

private def finalRows (a:Array (Array FE2)) (u:List FE2) (w:Nat→FE2) :=
  let t := diagonalWindow a u
  sumRangeFE2 17 fun j => m2B (w j) (t.getD (1+j) 0)

private theorem fastMessage_eq (a b d s w:Nat→FE2) (v u:List FE2)
    (hv:v.length=4) (hu:u.length=4) :
    finalRows (messageRows a b d s v (highColumns (fun i => prepareGatherFactor (s i)))) u w =
    carriedRows a b d (fun i => (eqKernelAFB u).getD i 0)
      (fun i => (eqKernelAFB v).getD i 0) s w := by
  unfold finalRows messageRows carriedRows
  simp only [highRow_eq,rowSum_eq,m2Prepared_eq]
  simp only [sumRangeFE2_eq]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [diagonalWindow_eq _ _ hu _ (by lia)]
  simp only [sumRangeFE2_eq]
  apply congrArg (m2B (w j))
  apply sum_congr rfl
  intro i hi
  have he : i+1+j=i+(1+j) := by lia
  rw [he]
  have hmid (x:Array (Array FE2)) :
      diagonalWindow x v =
        Array.ofFn (n:=19) fun c => sumRangeFE2 16 fun k =>
          m2B ((eqKernelAFB v).getD ((k+c.val)%16) 0) ((x.getD k #[]).getD ((k+c.val)/16) 0) := by
    apply Array.ext
    · simp [diagonalWindow,slide_size,hv]
    · intro c hc h'
      have hlt:c<19:=by simpa using h'
      have h := diagonalWindow_eq x v hv c hlt
      simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hc,Option.getD_some,Array.getElem_ofFn] using h
  rw [hmid]
  simp only [sumRangeFE2_eq]

private def makeMessage (a b d s:Nat→FE2) (v:List FE2) (columns:Array Pairs) :
    List FE2 → Array Pairs → PackedRows → Nat → FE2 :=
  if v.length=4 then
    let tab := messageRows a b d s v columns
    fun u _ w k => if u.length=4 then finalRows tab u (coeff w.source k)
      else carriedRows a b d (fun i => (eqKernelAFB u).getD i 0)
        (fun i => (eqKernelAFB v).getD i 0) s (coeff w.source k)
  else
    let vt := diagonalWeights (fun i => prepareGatherFactor ((selector v).getD i 0))
    let tab := columnMajor (prepareMessage a b d s vt columns)
    fun _ ut w k => finishMessage tab ut (w.at k)

private theorem makeMessage_eq (a b d s:Nat→FE2) (v u:List FE2)
    (B:Array (Array FE2)) (k:Nat) :
    makeMessage a b d s v (highColumns (fun i => prepareGatherFactor (s i))) u
      (diagonalWeights (fun i => prepareGatherFactor ((selector u).getD i 0))) (packRows B) k =
    carriedRows a b d (fun i => (eqKernelAFB u).getD i 0)
      (fun i => (eqKernelAFB v).getD i 0) s (coeff B k) := by
  unfold makeMessage
  split
  · rename_i hv
    dsimp only
    split
    · rename_i hu
      exact fastMessage_eq a b d s _ v u hv hu
    · rfl
  · simp only [packRows_eq,selector_eq,prepareMessage,preparedCarry_eq,m2Prepared_eq,
      highRow_eq,rotatedMid,finishMessage_eq,factorAt_eq,rowSum_eq]
    rfl

private structure SharedRow where
  groups : LowRow → Array (FE2 × FE2 × FE2)
  sums : List FE2 → Array Pairs → PackedRows → Nat → FE2

private def stateTable (pp:Nat→GatherFactor) : Array StateCols :=
  Array.ofFn (n:=8) fun c => inputCols pp c.val

private theorem stateTable_eq (h pp:Nat→GatherFactor) :
    (stateTable pp).map (blocks (rowCols h)) =
      Array.ofFn (n:=8) fun c => collect h pp c.val := by
  simp only [stateTable,Array.map_ofFn,Function.comp_def,collect]

-- The two evaluations use different middle coordinates but the
-- same row coordinates. Prepare the row selectors once for both.
private structure RowSelector where
  a : Array FE2
  b : Array FE2
  d : Array FE2
  columns : StateCols

private def rowSelector (r:List FE2) : RowSelector :=
  let z:=r.take 12
  let d:=selector (z.drop 8)
  let h:=(r.drop 12).foldl splitTable d
  let ht:=prepareGather 32 (h.getD · 0)
  ⟨selector (z.take 4),selector ((z.drop 4).take 4),d,
    rowCols (gatherFactorAt (h.getD · 0) ht)⟩

@[specialize] private def selectRow (t:RowSelector) (s:Array FE2)
    (v:List FE2) (columns:Array Pairs) (pp:Array StateCols) : SharedRow :=
  ⟨fun low => (pp.map (blocks t.columns)).map (scaleGroups low),
    makeMessage (t.a.getD · 0) (t.b.getD · 0) (t.d.getD · 0) (s.getD · 0) v columns⟩

private def shareRow (r:List FE2) (s:Array FE2) (v:List FE2) (columns:Array Pairs)
    (pp:Array StateCols) : SharedRow :=
  selectRow (rowSelector r) s v columns pp

-- Both correlations start with the first bit. At every subsequent
-- bit the first correlation has no carry. The second uses both states.
private def corrStep (r u:List FE2) (a:FE2 × FE2 × FE2) (i:Nat) : FE2 × FE2 × FE2 :=
  let q := r.getD i 0
  let p := u.getD i 0
  let v := m2B q p
  let d := 1 + q + p
  if i=0 then (d,p+v,q+v)
  else (m2B a.1 d,m2B a.2.1 d + m2B a.2.2 (p+v),m2B a.2.2 (q+v))

private def corrPair (r u:List FE2) :=
  (List.range 6).foldl (corrStep r u) (1,1,0)

private def originalStep (t:Array (FE2 × FE2 × FE2)) (n:Nat) (a:FE2 × FE2) (i:Nat) :=
  let (x,y,d) := t.getD i (0,0,0)
  if (n >>> i)%2 == 0 then (m2B a.1 d + m2B a.2 x, m2B a.2 y)
  else (m2B a.1 x,m2B a.1 y + m2B a.2 d)

private theorem yieldIf {β:Type} (c:Prop) [Decidable c] (a b:β) :
    (if c then (pure (ForInStep.yield a):Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by split <;> rfl

private theorem corrOriginal (t:Array (FE2 × FE2 × FE2)) (n:Nat) :
    corrAFB t n =
    let a := (List.range 6).foldl (originalStep t n) (1,0)
    a.1 + a.2 := by
  simp only [corrAFB,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    yieldIf,List.forIn_pure_yield_eq_foldl]
  rfl

private theorem corrPair_eq (r u:List FE2) (n:Nat) (hn:n ≤ 6) :
    let a := (List.range n).foldl (corrStep r u) (1,1,0)
    ((List.range n).foldl (originalStep (corrTabF r u) 0) (1,0)) = (a.1,0) ∧
      ((List.range n).foldl (originalStep (corrTabF r u) 1) (1,0)) = a.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have hi : i<6 := by lia
    dsimp only at ih ⊢
    rw [List.range_succ,List.foldl_append,List.foldl_append,List.foldl_append,
      (ih (by lia)).1,(ih (by lia)).2]
    simp only [List.foldl_cons,List.foldl_nil,corrStep,originalStep,corrTabF,
      Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,List.getElem?_range,
      hi,↓reduceIte,Option.map_some,Option.getD_some,m2B_mul]
    have h1 : ((1 >>> i)%2 == 0) = decide (i ≠ 0) := by interval_cases i <;> rfl
    rw [h1]
    simp only [show ((0 >>> i)%2 == 0) = true by simp,↓reduceIte]
    by_cases h : i=0
    · subst i
      simp only [List.range_zero,List.foldl_nil,↓reduceIte,decide_false,zero_mul,one_mul,add_zero]
      constructor <;> apply Prod.ext <;> dsimp only <;> ring_nf <;> simp [CharTwo.two_eq_zero]
    · simp only [h,ne_eq,not_false_eq_true,decide_true,↓reduceIte,zero_mul,add_zero]
      constructor <;> apply Prod.ext <;> dsimp only <;> ring_nf <;> simp [CharTwo.two_eq_zero]

private def lowPairFast (r u R U:List FE2) : LowRow :=
  let vals := corrPair r u
  let wrap := m2B (eqAtFB r 63) (eqAtFB u 0)
  let a := eqArrB 2 R
  let b := eqArrB 2 U
  finishLow vals.1 ((vals.2.1 + vals.2.2) + wrap) wrap (a.getD · 0) (b.getD · 0)

private theorem lowPairFast_eq (r u R U:List FE2) :
    lowPairFast r u R U = correlatedLow r u R U := by
  have h := corrPair_eq r u 6 le_rfl
  dsimp only at h
  simp only [lowPairFast,correlatedLow,corrOriginal,h.1,h.2,corrPair,add_zero]

private def useRow (shared:SharedRow) (r lo:List FE2) (B:PackedRows) (k:Nat) (ut:Array Pairs):RowData :=
  let low:=lowPairFast ((r.take 8).take 6) (lo.take 6) ((r.take 8).drop 6) (lo.drop 6)
  let rows:=shared.groups low
  ⟨⟨rows.map Prod.fst,rows.map (·.2.1),rows.map (·.2.2)⟩,
    shared.sums (lo.take 4) ut B k⟩
private theorem gathered (n:Nat) (f:Nat→FE2) :
    gatherFactorAt f (prepareGather n f) = (fun i => prepareGatherFactor (f i)) :=
  funext (gatherFactorAt_eq n f)

private theorem extendedSelector (r:List FE2) :
    (r.drop 12).foldl splitTable (selector ((r.take 12).drop 8)) = selector (r.drop 8) := by
  unfold selector
  rw [← List.foldl_append]
  congr 1
  rw [List.drop_take,show 12-8=4 from rfl]
  simpa only [List.drop_drop,show 8+4=12 from rfl] using (List.take_append_drop 4 (r.drop 8))

private theorem useRow_eq (r lo:List FE2) (s p:Array FE2) (B:Array (Array FE2)) (k:Nat) :
    useRow (shareRow r s (lo.drop 4) (highColumns (fun i => prepareGatherFactor (s.getD i 0))) (stateTable (fun i => prepareGatherFactor (p.getD i 0)))) r lo (packRows B) k (diagonalWeights (fun i => prepareGatherFactor ((selector (lo.take 4)).getD i 0)))=rowData r lo s p B k:=by
  simp only [useRow,lowPairFast_eq,scaleGroups_eq,shareRow,selectRow,rowSelector,extendedSelector,makeMessage_eq]
  simp only [selector_eq]
  simp only [stateTable_eq,gathered,collect_eq,rowData,pointRows,byteLow,stateWithLow,Array.map_ofFn,Function.comp_def]
  rfl

private def selectors (r:Array (List FE2)) : Array RowSelector :=
  Array.ofFn (n:=64) fun k => rowSelector (r.getD k.val [])

@[noinline] private def sharedTable (rows:Array RowSelector) (v:List FE2) (s:Array FE2) : Array SharedRow :=
  let p:=pushSA s
  let sp:=highColumns (fun i => prepareGatherFactor (s.getD i 0))
  let pp:=stateTable (fun i => prepareGatherFactor (p.getD i 0))
  Array.ofFn (n:=64) fun k => selectRow (rows.getD k.val (rowSelector [])) s v sp pp

-- The middle equality table splits into factors for its low five and
-- high three bits. The two replaced entries stay within the same row.
private def lowState (m : List FE2) :=
  pushSA (eqKernelAFB (m.take 5))

private theorem stateSplit (m : List FE2) (hm : m.length = 8)
    (c j : Nat) (hc : c < 8) (hj : j < 32) :
    (pushSA (eqKernelAFB m)).getD (32*c+j) 0 =
      (eqKernelAFB (m.drop 5)).getD c 0 * (lowState m).getD j 0 := by
  have splitAt (i : Nat) (hi : i < 32) :
      (eqKernelAFB m).getD (32*c+i) 0 =
        (eqKernelAFB (m.drop 5)).getD c 0 * (eqKernelAFB (m.take 5)).getD i 0 := by
    simp only [eqKernelAFB_eq,eqKernelAF_getD,List.length_take,List.length_drop,hm,
      show 32*c+i < 2^8 by lia,show c < 2^(8-5) by lia,
      show i < 2^(min 5 8) from hi,↓reduceIte,eqAtFB_eq]
    rw [show 32*c+i = i+2^5*c by lia,eq_split m 5 i c (by lia) (by lia),mul_comm]
  simp only [lowState,pushSA,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    show 32*c+j < 256 by lia,show j < 256 by lia,↓reduceDIte,Option.getD_some,
    show (32*c+j)%32 = j by lia,Nat.mod_eq_of_lt hj]
  split
  · rw [show 32*c+j-16 = 32*c+(j-16) by lia]
    simpa only [Array.getD_eq_getD_getElem?] using splitAt (j-16) (by lia)
  · simpa only [Array.getD_eq_getD_getElem?] using splitAt j hj

private def scaleState (v : FE2) (g : Groups) : Groups :=
  let p := prepareField v
  ⟨m2Prepared p g.before,m2Prepared p g.edge,m2Prepared p g.after,m2Prepared p g.carry⟩

private theorem collectSplit (h : Nat → FE2) (m : List FE2) (hm : m.length = 8)
    (c : Nat) (hc : c < 8) :
    collect (fun i => prepareGatherFactor (h i))
      (fun i => prepareGatherFactor ((pushSA (eqKernelAFB m)).getD i 0)) c =
    scaleState ((eqKernelAFB (m.drop 5)).getD c 0)
      (collect (fun i => prepareGatherFactor (h i))
        (fun i => prepareGatherFactor ((lowState m).getD i 0)) 0) := by
  simp only [collect_eq,scaleState,m2Prepared_eq,m2B_mul,sumRangeFE2_eq,mul_sum,
    Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  have one (i : Nat) (hi : i < 32) :
      h i * (pushSA (eqKernelAFB m)).getD (32*c+i) 0 =
        (eqKernelAFB (m.drop 5)).getD c 0 * (h i * (lowState m).getD i 0) := by
    rw [stateSplit m hm c i hc hi,mul_left_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    have hlt := mem_range.mp hi <;> split <;> simp only [mul_zero]
  · rw [Nat.zero_add,one i hlt]
  · rw [Nat.zero_add,one i hlt]
  · rw [Nat.zero_add,one i hlt]
  · rw [Nat.zero_add,Nat.add_assoc,stateSplit m hm c (i+1) hc (by lia),mul_left_comm]

-- Only one state contraction is needed for each row. The remaining
-- eight groups use the corresponding high-bit equality weights.
private def scaleTriple (v:FE2) (q:FE2 × FE2 × FE2) : FE2 × FE2 × FE2 :=
  let a := prepareField v
  ⟨m2Prepared a q.1,m2Prepared a q.2.1,m2Prepared a q.2.2⟩

private theorem scaleTriple_eq (v:FE2) (g:Groups) (lo:LowRow) :
    scaleTriple v (scaleGroups lo g) = scaleGroups lo (scaleState v g) := by
  simp only [scaleGroups_eq,scaleTriple,scaleState,reweight,m2Prepared_eq,m2B_mul]
  apply Prod.ext
  · dsimp only
    ring
  · apply Prod.ext <;> dsimp only <;> ring

private def factoredShared (rows:Array RowSelector) (v m:List FE2) (s:Array FE2) :=
  if m.length = 8 then
    let l := lowState m
    let h := eqKernelAFB (m.drop 5)
    let sp := highColumns (fun i => prepareGatherFactor (s.getD i 0))
    let cols := inputCols (fun i => prepareGatherFactor (l.getD i 0)) 0
    Array.ofFn (n:=64) fun k =>
      let r := rows.getD k.val (rowSelector [])
      let g := blocks r.columns cols
      ⟨fun low =>
        let t := scaleGroups low g
        Array.ofFn (n:=8) fun c => scaleTriple (h.getD c.val 0) t,
        makeMessage (r.a.getD · 0) (r.b.getD · 0) (r.d.getD · 0)
          (s.getD · 0) v sp⟩
  else sharedTable rows v s

private theorem factoredShared_eq (r:Array (List FE2)) (v m:List FE2) :
    factoredShared (selectors r) v m (eqKernelAFB m) =
      sharedTable (selectors r) v (eqKernelAFB m) := by
  unfold factoredShared
  split
  · rename_i hm
    unfold sharedTable
    dsimp only
    apply congrArg (Array.ofFn (n:=64))
    funext k
    let t := (selectors r).getD k.val (rowSelector [])
    let h := fun i => (selector ((r.getD k.val []).drop 8)).getD i 0
    have sel : t.columns = rowCols (fun i => prepareGatherFactor (h i)) := by
      have hs : t = rowSelector (r.getD k.val []) := by
        simp [t,selectors,Array.getD_eq_getD_getElem?]
      rw [hs]
      simp only [rowSelector,extendedSelector,gathered,h]
    have hs : Array.ofFn (n:=8) (fun c =>
        scaleState ((eqKernelAFB (m.drop 5)).getD c.val 0)
          (blocks t.columns (inputCols (fun i => prepareGatherFactor ((lowState m).getD i 0)) 0))) =
        (stateTable (fun i => prepareGatherFactor ((pushSA (eqKernelAFB m)).getD i 0))).map
          (blocks t.columns) := by
      rw [sel,stateTable_eq]
      apply congrArg (Array.ofFn (n:=8))
      funext c
      exact (collectSplit h m hm c.val c.isLt).symm
    unfold selectRow
    apply congrArg (fun g => SharedRow.mk g _)
    funext low
    rw [← hs,Array.map_ofFn]
    simp only [Function.comp_def,scaleTriple_eq]
    rfl
  · rfl

private def tableOf (r:Array (List FE2)) (v:List FE2) (s:Array FE2) : Array SharedRow :=
  sharedTable (selectors r) v s

private theorem sharedTable_eq (r:Array (List FE2)) (v:List FE2) (s:Array FE2) :
    sharedTable (selectors r) v s=tableOf r v s := rfl

private def lookupRow (cache:Array SharedRow) (r lo:List FE2) (s p:Array FE2)
    (B:PackedRows) (k:Nat) (ut:Array Pairs) : RowData :=
  if hk:k<cache.size then useRow cache[k] r lo B k ut else rowData r lo s p B.source k
private theorem lookupRow_eq (r:Array (List FE2)) (lo:List FE2) (s:Array FE2)
    (B:Array (Array FE2)) (k:Nat) (hk:k<64) :
    lookupRow (tableOf r (lo.drop 4) s) (r.getD k []) lo s (pushSA s) (packRows B) k (diagonalWeights (fun i => prepareGatherFactor ((selector (lo.take 4)).getD i 0))) =
      rowData (r.getD k []) lo s (pushSA s) B k:=by
  simp only [lookupRow,tableOf,sharedTable,Array.size_ofFn,hk,↓reduceDIte,Array.getElem_ofFn]
  rw [show (selectors r).getD k (rowSelector [])=rowSelector (r.getD k []) by
    simp [selectors,Array.getD_eq_getD_getElem?,hk]]
  exact useRow_eq _ _ _ _ _ _

-- Combine the payload of all low choices before the expensive endpoint
-- dot product. Each part of a row has only eight field elements.
private def mergeColumn (g:RowData→FE2) : List (PreparedField × RowData) → FE2
  | [] => 0
  | p::ps => m2PreparedAddLeft (mergeColumn g ps) p.1 (g p.2)

private theorem mergeColumn_eq (g:RowData→FE2) (rs:List (FE2 × RowData)) :
    mergeColumn g (rs.map fun p => (prepareField p.1,p.2)) =
      (rs.map fun p => m2B p.1 (g p.2)).sum := by
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,mergeColumn,ih,m2PreparedAddLeft_eq,
      m2Prepared_eq,m2B_mul]
    rw [add_comm]
    rfl

private def mergeEntries (rs:List (FE2 × RowData)) : RowData :=
  let factors:=rs.map fun p => (prepareField p.1,p.2)
  let project:=fun (g:RowData→FE2) => mergeColumn g factors
  let band:=fun part => Array.ofFn (n:=8) fun i =>
    project (fun z => (z.states.read part).getD i.val 0)
  ⟨⟨band .checkpoint,band .output,band .shifted⟩,project RowData.message⟩

private theorem merged_eq (ps:Nodes) (f:List FE2→RowData) (g:RowData→FE2) :
    mergeColumn g (ps.map fun p => (prepareField p.1,f p.2)) =
      (ps.map fun p => m2B p.1 (g (f p.2))).sum := by
  simpa only [List.map_map,Function.comp_def] using
    mergeColumn_eq g (ps.map fun p => (p.1,f p.2))

private def mergeRows (ps:Nodes) (f:List FE2→RowData) : RowData :=
  mergeEntries (ps.map fun p => (p.1,f p.2))

private theorem rowBand (ps:Nodes) (f:List FE2→RowData) (part:StatePart) (j:Nat) (hj:j<8) :
    ((mergeRows ps f).states.read part).getD j 0=
      applyNodes ps (fun l => ((f l).states.read part).getD j 0) :=by
  cases part <;> simp [mergeRows,mergeEntries,StateRows.read,Array.getD_eq_getD_getElem?,hj,applyNodes,Function.comp_def] <;> exact merged_eq ps f _

private theorem rowMessage (ps:Nodes) (f:List FE2→RowData) :
    (mergeRows ps f).message=applyNodes ps (fun l => (f l).message) :=by
  simp only [mergeRows,mergeEntries,applyNodes,List.map_map,Function.comp_def]
  exact merged_eq ps f _

private theorem mergeGroup (ps:Nodes) (f:List FE2→RowData) (h:Array FE2) (w:Nat→FE2)
    (part:StatePart) (base:Nat) :
    applyNodes ps (fun l => groupDot (f l).states h w part base) =
      groupDot (mergeRows ps f).states h w part base :=by
  simp only [groupDot_eq,m2B_mul,stateDot]
  rw [nodes_sum]
  simp only [sumRangeFE2_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [nodes_scale,nodes_scale,rowBand ps f part _ (by omega)]

private theorem mergeSegment (ps:Nodes) (f:List FE2→RowData) (m:SegmentMask) (i:Nat)
    (r:List FE2) (h:Array FE2) (w:Nat→FE2) (v:List FE2→FE2) :
    applyNodes ps (fun l => cachedSegment m i r h (f l).states w (v l)) =
      cachedSegment m i r h (mergeRows ps f).states w (applyNodes ps v) :=by
  simp only [cachedSegment,segmentMessage_eq]
  by_cases hi:i=4
  · simp only [hi,↓reduceIte,nodes_add,nodes_scale]
    congr 1
    split
    · simp [applyNodes,m2B_mul]
    · rw [nodes_add,mergeGroup,mergeGroup]
  · simp only [hi,↓reduceIte]
    split
    · simp [applyNodes,m2B_mul]
    · exact mergeGroup ps f h w _ _

private theorem mergePaired (ps:Nodes) (f:List FE2→RowData) (m:SegmentMask)
    (r e:List FE2) (h:Array FE2) (A B:Array (Array FE2)) (k:Nat) :
    applyNodes ps (fun l => pairedRow m r e h (f l).states (packRows A) (packRows B) k (f l).message) =
      pairedRow m r e h (mergeRows ps f).states (packRows A) (packRows B) k (mergeRows ps f).message := by
  have hz:applyNodes ps (fun _ => 0)=0:=by simp [applyNodes,m2B_mul]
  simp only [pairedRow,packRows_eq,fastSegment_eq,productUnlessZero_eq,m2B_mul]
  rw [nodes_sum]
  apply congrArg (sumRangeFE2 4)
  funext i
  simp only [nodes_scale,nodes_add,mergeSegment,hz,rowMessage]

private def endpointRow (r seg:Array (List FE2)) (cf:List FE2)
    (A B:PackedRows) (h:Array FE2) (mask:SegmentMask) (k:Nat) (z:RowData) :=
  m2B (cf.getD k 0) (pairedRow mask (r.getD k []) (seg.getD k []) h z.states A B k z.message)

structure High where
  ps : Nodes
  len : ∀ p∈ps, p.2.length=6
  table : Array FE2
  same : table=combinedTable ps

def compressHigh (ps:Nodes) (len:∀ p∈ps, p.2.length=6) : High :=
  ⟨ps,len,combinedTable ps,rfl⟩

private def foldRows (r seg:Array (List FE2)) (cf:List FE2) (A B:PackedRows)
    (h:High) (ps:Nodes) (f:List FE2→Array RowData) :=
  let rs:=ps.map fun p => (p.1,f p.2)
  let mask:=combineMask h.table
  sumRangeFE2 64 fun k =>
    let z:=mergeEntries (rs.map fun p => (p.1,p.2.getD k ⟨⟨#[],#[],#[]⟩,0⟩))
    endpointRow r seg cf A B h.table mask k z

private theorem foldRows_eq (r seg:Array (List FE2)) (cf:List FE2) (A B:Array (Array FE2))
    (h:High) (ps:Nodes) (f:List FE2→Array RowData) :
    foldRows r seg cf (packRows A) (packRows B) h ps f =
      applyNodes ps fun l => sumRangeFE2 64 fun k =>
        endpointRow r seg cf (packRows A) (packRows B) h.table (combineMask h.table) k ((f l).getD k ⟨⟨#[],#[],#[]⟩,0⟩) :=by
  simp only [foldRows,endpointRow,m2B_mul,List.map_map,Function.comp_def]
  rw [nodes_sum]
  apply congrArg (sumRangeFE2 64)
  funext k
  simp only [nodes_scale,mergePaired,mergeRows]

private theorem weightedRow (ps:Nodes) (r e:List FE2) (rows:StateRows)
    (A B:Array (Array FE2)) (k:Nat) (msg:FE2) (len:∀ p∈ps, p.2.length=6) :
    applyNodes ps (fun x => pairedRow (maskOf x (selector x)) r e (selector x) rows (packRows A) (packRows B) k msg) =
      pairedRow (combineMask (combinedTable ps)) r e (combinedTable ps) rows (packRows A) (packRows B) k msg := by
  simp only [pairedRow,packRows_eq,fastSegment_eq,productUnlessZero_eq,m2B_mul]
  rw [nodes_sum]
  simp only [sumRangeFE2_eq]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  simp only [nodes_scale,nodes_add,combinedSegment ps r rows _ _ j (by lia) len,
    combinedSegment ps r rows _ _ (j+1) (by lia) len]

-- The table is made once and shared by all low choices. The proof
-- argument lets the evaluator use the same table for every row.
structure Tail where
  rows:Array RowData
  evaluate:Array RowData→List FE2→FE2
  combine:Array RowData→High→FE2
  correct:∀ t h, combine t h = applyNodes h.ps (evaluate t)

def Tail.run (t:Tail) (h:List FE2):FE2:=t.evaluate t.rows h
def Tail.fold (t:Tail) (h:High):FE2:=t.combine t.rows h
theorem Tail.fold_eq (t:Tail) (h:High):t.fold h=applyNodes h.ps t.run:=t.correct _ _

-- A block shares the row map across low choices. Only the contribution
-- independent of the row payload needs to be evaluated at each choice.
structure Block where
  cache:Array SharedRow
  evaluate:Array SharedRow→List FE2→Tail
  combine:Array SharedRow→Nodes→High→FE2
  correct:∀ t ps h, combine t ps h=applyNodes ps (fun l => (evaluate t l).fold h)

def Block.atLo (t:Block) (lo:List FE2):Tail:=t.evaluate t.cache lo
def Block.fold (t:Block) (ps:Nodes) (h:High):FE2:=t.combine t.cache ps h
theorem Block.fold_eq (t:Block) (ps:Nodes) (h:High) :
    t.fold ps h=applyNodes ps (fun l => (t.atLo l).fold h):=t.correct _ _ _

private def endpointRows (cache:Array SharedRow) (r:Array (List FE2)) (B:PackedRows)
    (lo:List FE2) (s:Array FE2) : Array RowData :=
  let p:=pushSA s
  let u:=selector (lo.take 4)
  let ut:=diagonalWeights (fun i => prepareGatherFactor (u.getD i 0))
  Array.ofFn (n:=64) fun k => lookupRow cache (r.getD k.val []) lo s p B k.val ut

@[noinline] private def prepareEndpoint (cache:Array SharedRow) (r seg:Array (List FE2)) (cf:List FE2)
    (A B:Array (Array FE2)) (aW bW:PackedRows)
    (ha:aW=packRows A) (hb:bW=packRows B) (lo:List FE2) (s:Array FE2) : Tail :=
  let p:=pushSA s
  let t:=endpointRows cache r bW lo s
  let dot:=fun (t:Array RowData) (h:Array FE2) (mask:SegmentMask) =>
    sumRangeFE2 64 fun k =>
      let row:=r.getD k []
      let e:=seg.getD k []
      let z:=if hk:k<t.size then t[k] else rowData row lo s p B k
      m2B (cf.getD k 0) (pairedRow mask row e h z.states aW bW k z.message)
  ⟨t,fun t hi => let sel:=selector hi; dot t sel (maskOf hi sel),
    fun t h => dot t h.table (combineMask h.table),by
    intro t h
    rw [h.same]
    symm
    rw [nodes_sum]
    apply congrArg (sumRangeFE2 64)
    funext k
    simp only [ha,hb,m2B_mul,nodes_scale,weightedRow _ _ _ _ _ _ _ _ h.len]⟩

private theorem endpointBatch (cache:Array SharedRow) (r seg:Array (List FE2)) (cf:List FE2)
    (A B:Array (Array FE2)) (s:Array FE2) (h:High) (ps:Nodes) :
    foldRows r seg cf (packRows A) (packRows B) h ps (fun l => endpointRows cache r (packRows B) l s) =
      applyNodes ps (fun l => (prepareEndpoint cache r seg cf A B (packRows A) (packRows B) rfl rfl l s).fold h) :=by
  rw [foldRows_eq]
  apply nodes_congr
  intro lo
  simp only [Tail.fold,prepareEndpoint,endpointRows,endpointRow,sumRangeFE2_eq]
  refine sum_congr rfl fun k hk => ?_
  have he:=mem_range.mp hk
  simp [Array.getD_eq_getD_getElem?,he]

private theorem endpoint_eq (r seg:Array (List FE2)) (cf:List FE2)
    (A B:Array (Array FE2)) (lo:List FE2) (s:Array FE2) (hi:List FE2) :
    (prepareEndpoint (tableOf r (lo.drop 4) s) r seg cf A B (packRows A) (packRows B) rfl rfl lo s).run hi =
    let h:=eqKernelAFB hi
    let p:=pushSA s
    sumRangeFE2 64 fun k =>
      let row:=r.getD k []
      let e:=seg.getD k []
      let rows:=pointRows row lo p
      m2B (cf.getD k 0) (sideDot 0 row e lo hi s h rows A k +
         sideDot 1 row e lo hi s h rows B k):=by
  simp only [prepareEndpoint,endpointRows,Tail.run,selector_eq,pairedRow_eq,rowMasked_eq,sumRangeFE2_eq]
  refine sum_congr rfl fun k hk => ?_
  have he:=mem_range.mp hk
  simp only [Array.size_ofFn,he,↓reduceDIte,Array.getElem_ofFn,← selector_eq (lo.take 4),lookupRow_eq r lo s B k he,rowData]
  rw [rowEval_eq (lo:=lo) (a:=s) (hv:=by simp),rowEval_eq (lo:=lo) (a:=s) (hv:=fun _ => rfl)]

-- A point evaluation already agrees with its multilinear interpolation.
private theorem dot_point (p X:List FE2) (hX:X.length=22) :
    dot8 (fun x => eqPtFB p x) (X.take 8) (X.drop 16) (sMid X) = eqPtFB p X := by
  let c:FClaim:=⟨eqPtFB p,0⟩
  have hc:c.dec.Multiaffine 22:=by
    apply IsMA.multiaffine
    simp only [c,FClaim.dec,eqPtFB_eq,toE2_eqPtF,map_toE2_ofE2]
    exact isMA_eqPt _ _
  have he:=congrFun (interpF_eq c hc) X
  rw [interpF,ite_eq_left hX] at he
  exact he

private def planesAt (p cf X:List FE2):FE2 :=
  (cf.foldl (fun a c => (a.1 + m2B c (eqPtFB a.2 X),a.2.map FE2.sq))
      ((0:FE2),p)).1

private theorem planes_go (X:List FE2) (hX:X.length=22) (cf:List FE2) (p:List FE2)
    (hp:p.length=22) (v:FE2) :
    (cf.foldl (fun a c => (a.1 + m2B c (eqPtFB a.2 X),a.2.map FE2.sq)) (v,p)).1 =
    (cf.foldl (fun a c => (a.1 + m2B c (pcDot8 a.2 (X.take 8) (X.drop 16) (sMid X).toArray),
      a.2.map FE2.sq)) (v,p)).1:=by
  induction cf generalizing v p with
  | nil => simp only [List.foldl_nil]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [pcDot8_eq p _ _ _ hp (by simp [hX]) (by simp [hX]),dot_point p X hX]
    exact ih (p.map FE2.sq) (by simpa only [List.length_map] using hp) _

private theorem planes_eq (p cf X:List FE2) (hX:X.length=22) (hp:p.length=22) :
    planesAt p cf X=ringDot8 p cf (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray:=by
  rw [ringDot8,ite_eq_left hp,ringWeightDot8,planesAt]
  exact planes_go X hX cf p hp 0

private def ringAt (p cf X:List FE2) :FE2 :=
  if p.length=22 then planesAt p cf X
  else ringDot8 p cf (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray
private theorem ringAt_eq (p cf X:List FE2) (hX:X.length=22) :
    ringAt p cf X=ringDot8 p cf (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray:=by
  unfold ringAt
  split
  · exact planes_eq _ _ _ hX ‹_›
  · rfl
private theorem pcAt_eq (p X:List FE2) (hX:X.length=22):
    eqPtFB p X=pcDot8Safe p (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray:=by
  rw [pcDot8Safe_eq _ _ _ _ (by simp [hX]) (by simp [hX]),dot_point p X hX]

-- Across all choices of the last six variables, the contribution from each
-- Frobenius power has a fixed prefix and an equality test on the suffix.
private theorem splitPrefix : ∀ (p x y:List FE2),
    eqPtFB p (x ++ y)=eqPtFB (p.take x.length) x * eqPtFB (p.drop x.length) y
  | _,[],_ => by simp [eqPtFB]
  | [],_ :: _,_ => by simp [eqPtFB]
  | a :: p,b :: x,y => by
    simp only [List.cons_append,eqPtFB,m2B_mul,List.length_cons,List.take_succ_cons,List.drop_succ_cons]
    rw [splitPrefix p x y,mul_assoc]
-- The powers of the public point depend only on the transcript.
-- Compute the sequence once before either part of the contraction.
@[noinline] private def powerPlanes : List FE2 → List FE2 → List (List FE2 × FE2)
  | _,[] => []
  | p,c :: cs =>
    (p,c) :: powerPlanes (p.map Subfield32.Fast.squareF) cs

-- Compute the two limbs of the equality factor together. The last
-- factor is already the full product when both tails are empty.
@[inline] private def eqFactor (r t : FE2) : FE2 :=
  ⟨⟨(1 ^^^ r.re.val) ^^^ t.re.val⟩,⟨r.im.val ^^^ t.im.val⟩⟩

private theorem eqFactor_eq (r t : FE2) : eqFactor r t = 1 + r + t := by
  apply fe2_ext_val
  · rfl
  · rw [fe2_add_im_val,fe2_add_im_val]
    change _ = (0 ^^^ r.im.val) ^^^ t.im.val
    rw [UInt64.zero_xor]
    rfl

private def eqWords : List FE2 → List FE2 → FE2
  | r::rs,t::ts =>
    let w:=eqFactor r t
    if rs.isEmpty || ts.isEmpty then w else m2B w (eqWords rs ts)
  | _,_ => 1

private theorem eqWords_eq : ∀ a b, eqWords a b = eqPtFB a b
  | [],_ => by simp [eqWords,eqPtFB]
  | _::_,[] => by simp [eqWords,eqPtFB]
  | r::rs,t::ts => by
    rw [eqWords,eqPtFB,eqFactor_eq,eqWords_eq rs ts]
    cases rs <;> cases ts <;> simp [eqPtFB,m2B_mul]

private def prefixAt (x:List FE2) (t:List FE2 × FE2) : FE2 × List FE2 :=
  (m2B t.2 (eqWords (t.1.take x.length) x),t.1.drop x.length)

private def prefixes (x:List FE2) : List FE2 → List FE2 → List (FE2 × List FE2)
  | _,[] => []
  | p,c :: cs =>
    (m2B c (eqPtFB (p.take x.length) x),p.drop x.length) :: prefixes x (p.map FE2.sq) cs
private theorem prefixes_eq (x p cf:List FE2) :
    (powerPlanes p cf).map (prefixAt x) = prefixes x p cf := by
  induction cf generalizing p with
  | nil => rfl
  | cons c cs ih =>
    simp only [powerPlanes,List.map_cons,prefixAt,eqWords_eq,show Subfield32.Fast.squareF=FE2.sq from funext Subfield32.Fast.squareF_eq,prefixes,ih]

private def evalSuffix (l:List (FE2 × List FE2)) (y:List FE2) (a:FE2) : FE2 :=
  l.foldl (fun v t => v + m2B t.1 (eqWords t.2 y)) a
private theorem evalSuffix_eq (x y cf p:List FE2) (a:FE2) :
    evalSuffix (prefixes x p cf) y a =
      (cf.foldl (fun v c => (v.1 + m2B c (eqPtFB v.2 (x++y)),v.2.map FE2.sq)) (a,p)).1:=by
  induction cf generalizing a p with
  | nil => rfl
  | cons c cs ih =>
    simpa only [evalSuffix,eqWords_eq,prefixes,List.foldl_cons,splitPrefix,m2B_mul,mul_assoc] using
      ih (p.map FE2.sq) (a + m2B c (eqPtFB p (x++y)))
private def useSuffix (p cf x:List FE2) (l:List (FE2 × List FE2)) (y:List FE2):FE2 :=
  if p.length=22 then evalSuffix l y 0 else ringAt p cf (x++y)
private theorem useSuffix_eq (p cf x y:List FE2) :
    useSuffix p cf x (prefixes x p cf) y=ringAt p cf (x++y):=by
  unfold useSuffix
  split
  · next hp =>
    rw [ringAt,ite_eq_left hp,planesAt,evalSuffix_eq]
  · rfl

open KBB.Six.Fast in
private theorem leafLanes : ∀ i:Fin 86,
    leafAddress i.val 0 / 65536 = (if i.val%2=0 then 30 else 31) ∧
    leafAddress i.val 1 / 65536 = (if i.val%2=0 then 30 else 31):=by decide +kernel

private theorem eqAtMod (lo:List FE2) (a:Nat) :
    eqAtFB lo (a % 2^lo.length)=eqAtFB lo a := by
  induction lo generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,pow_succ,eqAtFB]
    rw [mul_comm (2 ^ xs.length) 2, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

private def leafValue (lo:List FE2) (tab sA:Array FE2) (a:Nat) : FE2 :=
  let v:=tab.getD (a % 2^lo.length) 0
  if v=0 then 0 else m2B v (sA.getD ((a/256)%256) 0)

private theorem leafValue_eq (lo:List FE2) (sA:Array FE2) (a:Nat) :
    leafValue lo (selector lo) sA a=m2B (eqAtFB lo a) (sA.getD ((a/256)%256) 0) := by
  simp only [leafValue,selector_eq,eqKernelAFB_eq,eqKernelAF_getD,
    ite_eq_left (Nat.mod_lt a (by positivity : 0<2^lo.length)),←eqAtFB_eq,eqAtMod]
  split
  · next h => rw [h,m2B_mul,zero_mul]
  · rfl

private def leafMul (a b:FE2) := if b=0 then 0 else m2B a b

open KBB.Six.Fast in
private def leafBand (cs:Array (FE2 × FE2)) (eqs:Array FE2)
    (base:Nat→FE2) (b:Nat) : FE2 :=
  sumRangeFE2 86 fun l => if l%2=b then
      let v:=base (leafAddress l 0) + m2B (FE2.ofE2 e2Y) (base (leafAddress l 1))
      leafMul (m2B (eqs.getD l 0) (cs.getD (l/2) (0,0)).2) v
    else 0

private def onLanes (a b:FE2) (hi:List FE2) : FE2 :=
  m2B a (eqAtFB hi 30) + m2B b (eqAtFB hi 31)
open KBB.Six.Fast in
private theorem onLanes_eq (cs:Array (FE2 × FE2)) (eqs:Array FE2) (lo hi:List FE2)
    (sA:Array FE2) :
    onLanes (leafBand cs eqs (leafValue lo (selector lo) sA) 0) (leafBand cs eqs (leafValue lo (selector lo) sA) 1) hi=leafDotTab cs eqs lo hi sA:=by
  have skip (a b:FE2) : leafMul a b=m2B a b:=by
    unfold leafMul
    split
    · next h => rw [h,m2B_mul,mul_zero]
    · rfl
  simp only [onLanes,leafBand,leafValue_eq,skip,leafDotTab,cellDot,m2B_mul,sumRangeFE2_eq,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨h0,h1⟩:=leafLanes ⟨l,mem_range.mp hl⟩
  simp only at h0 h1
  rw [h0,h1]
  have h:l%2=0 ∨ l%2=1:=by lia
  rcases h with h|h <;> simp only [h,↓reduceIte,Nat.zero_ne_one,Nat.one_ne_zero] <;> ring

-- The link check touches only a few of the 64 possible high indices.
private def noActive (tab:Array FE2) (base n width:Nat) : Bool :=
  if base=0 ∧ n=25 ∧ width=8 then blank tab 0
  else if base=928 ∧ n=17 ∧ width=5 then tab.getD 29 0 == 0
  else (List.range n).all fun l =>
    let q:=(base+l)/2^width
    decide (q<64) && tab.getD q 0 == 0

private theorem noActive_eq (tab:Array FE2) (base n width:Nat) (e:noActive tab base n width=true) :
    ((List.range n).all fun l =>
      let q:=(base+l)/2^width
      decide (q<64) && tab.getD q 0 == 0)=true := by
  unfold noActive at e
  split at e
  · next h =>
    rcases h with ⟨rfl,rfl,rfl⟩
    simp only [blank,Bool.and_eq_true] at e
    apply List.all_eq_true.mpr
    intro l hl
    have hl':=List.mem_range.mp hl
    have h:l/2^8=0:=by lia
    simp only [zero_add,h,e.1.1.1]; decide
  · split at e
    · next h =>
      rcases h with ⟨rfl,rfl,rfl⟩
      apply List.all_eq_true.mpr
      intro l hl
      have hl':=List.mem_range.mp hl
      have h:(928+l)/2^5=29:=by lia
      simp only [h,e]; decide
    · exact e

-- When a coordinate is Boolean, a fold selects one entry from each
-- pair. Otherwise the same prepared multiplier serves the whole level.
private def foldLevel (y:FE2) (n:Nat) (v:Array FE2) : Array FE2 :=
  if y=0 then Array.ofFn (n:=n) fun i => v.getD (2*i.val) 0
  else if y=1 then Array.ofFn (n:=n) fun i => v.getD (2*i.val+1) 0
  else
    let u:=prepareField y
    Array.ofFn (n:=n) fun i =>
      let x:=v.getD (2*i.val) 0
      let z:=v.getD (2*i.val+1) 0
      m2PreparedAddLeft x u (z+x)

private theorem foldLevel_eq (y:FE2) (n:Nat) (v:Array FE2) :
    foldLevel y n v=foldHalve y n v := by
  unfold foldLevel foldHalve
  split
  · next h => simp [h,m2B_mul]
  · split
    · next h => simp [h,m2B_mul,add_comm,← add_assoc,fe2_add_self']
    · simp only [m2PreparedAddLeft_eq,m2Prepared_eq]
      rfl

private def foldLevels : List FE2 → Nat → Array FE2 → Array FE2
  | [],_,v => v
  | y::ys,n,v => foldLevels ys (n/2) (foldLevel y n v)

private theorem foldLevels_eq (ys:List FE2) (n:Nat) (v:Array FE2) :
    foldLevels ys n v=foldHalveN ys n v := by
  induction ys generalizing n v with
  | nil => rfl
  | cons y ys ih => rw [foldLevels,foldLevel_eq,ih,foldHalveN]

private def activeLane (lam p:List FE2) (base n w:ℕ) (lo hi:List FE2)
    (hiTab:Array FE2) (s:List FE2) (sA:Array FE2) : FE2 :=
  if 8≤p.length∧p.length≤16∧p.length+w=22 then
    if noActive hiTab base n (16-p.length) then 0 else
      let p2r:=2^(16-p.length)
      let folded:=foldLevels (p.drop 8) 128 sA
      m2B (eqWords (p.take 8) lo) (sumRangeFE2 n fun l =>
        let m:=base+l
        let q:=m/p2r
        let a:=if q<64 then hiTab.getD q 0 else eqAtFB hi q
        if a=0 then 0 else m2B (eqAtFB lam l) (m2B a (folded.getD (m%p2r) 0)))
  else laneDot8Safe lam p base n w lo hi hiTab s sA
private theorem activeLane_eq : activeLane = laneDot8Safe:=by
  funext lam p base n w lo hi hiTab s sA
  unfold activeLane
  split
  · next h =>
    rw [laneDot8Safe,ite_eq_left h]
    dsimp only
    split
    · next h4 =>
      symm
      rw [m2B_mul,sumRangeFE2_eq]
      apply mul_eq_zero_of_right
      refine sum_eq_zero fun i hi' => ?_
      have h:=List.all_eq_true.mp (noActive_eq _ _ _ _ h4) i (List.mem_range.mpr (mem_range.mp hi'))
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      simp only [h.1,h.2,↓reduceIte,m2B_mul,zero_mul,mul_zero]
    · rw [eqWords_eq,foldLevels_eq]
      congr 1
      apply congrArg (sumRangeFE2 n)
      funext l
      let q:=(base+l)/2^(16-p.length)
      by_cases he:(if q<64 then hiTab.getD q 0 else eqAtFB hi q)=0
      · simp only [q] at he
        simp only [he,↓reduceIte,m2B_mul,zero_mul,mul_zero]
      · simp only [q] at he
        rw [ite_eq_right he]
  · rfl

private theorem storeRowsBound (i:ℕ) (hi:i∈ivRows yStoreIvs):0 < i∧i < 8192:=by
  unfold ivRows yStoreIvs at hi
  simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1] at hi
  rcases hi with ⟨p,hp,h1,h2⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> lia
private def cold (hi:List FE2) : Bool :=
  let a:=eqArrB 6 hi
  (List.range 4).all fun b => a.getD (25+b) 0 == 0
private theorem cold_lane (hi lam:List FE2) (j:Nat) (hh:hi.length=6) (hz:cold hi) :
    (laneSFB lam [] 200 25 9 0).f (cubePtF 3 j ++ hi)=0:=by
  simp only [laneSFB,List.nil_append,sumRangeFE2_eq]
  refine sum_eq_zero fun l hl => ?_
  have hl':=mem_range.mp hl
  have hlen:(cubePtF 3 j ++ hi).length=9:=by simp [cubePtF_length,hh]
  have he:=eqAtF_eq_eqPtFB_bitsF' (cubePtF 3 j++hi) (200+l)
  rw [hlen,eqAtF_append,cubePtF_length] at he
  have z:=List.all_eq_true.mp hz (l/8) (List.mem_range.mpr (by lia))
  have ht:(eqArrB 6 hi).getD (25+l/8) 0=0:=beq_iff_eq.mp z
  rw [eqArrB_getD hi (by lia)] at ht
  rw [← he,show (200+l)/2^3=25+l/8 by lia,ht,mul_zero,m2B_mul,mul_zero]
private def storeShift (ρ lam lo hi:List FE2) (sA:Array FE2) : FE2 :=
  if ρ.length=13 ∧ lo.length=8 ∧ hi.length=6 ∧ cold hi=true then 0
  else contShiftDot53 yStoreIvs ρ (fun v => (laneSFB lam [] 200 25 9 0).f v) lo hi sA
private theorem storeShift_eq (ρ lam lo hi:List FE2) (sA:Array FE2) :
    storeShift ρ lam lo hi sA=contShiftDot53 yStoreIvs ρ
      (fun v => (laneSFB lam [] 200 25 9 0).f v) lo hi sA:=by
  unfold storeShift
  split
  · next hh =>
    obtain ⟨hp,hl,hh,hz⟩:=hh
    have h:=contShiftDot53_eq yStoreIvs storeRowsBound ρ (fun v =>
      (laneSFB lam [] 200 25 9 0).f v) lo hi sA.toList hp hl
    rw [Array.toArray_toList] at h
    rw [h]
    simp only [split53Dot8,cold_lane hi lam _ hh hz,m2B_mul,zero_mul,sumRangeFE2_eq,sum_const_zero]
  · rfl
private def liveScale (a:FE2) (f:Unit→FE2):FE2 :=
  if a=0 then 0 else m2B a (f ())
private theorem liveScale_eq (a:FE2) (f:Unit→FE2): liveScale a f=m2B a (f ()):=by
  by_cases h:a=0 <;> simp [liveScale,h,m2B_mul]
private def liveP (kc lo hi:List FE2) (hiTab:Array FE2) (s:List FE2) (sA:Array FE2):FE2 :=
  let tA:=if (kc.take 13).length=13 then
      storeShift (kc.take 13) (kc.drop 13) lo hi sA
    else
      split53Dot8 (fun u => contShiftIvB yStoreIvs (kc.take 13) u)
        (fun v => (laneSFB (kc.drop 13) [] 200 25 9 0).f v) lo hi sA
  let tB:=(Lvm6.V.linkBlocks.map fun b => m2B (eqAtFB ((kc.take 13).drop b.2) b.1)
    (activeLane (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 lo hi hiTab s sA)).sum
  tA + tB
-- Only nonzero entries of the low equality table can contribute.
private def linkInner (lam lo:List FE2) (sA:Array FE2) (x:Nat) : FE2 :=
  let lamT:=Array.ofFn (n:=17) fun l => eqAtFB lam l.val
  let loT:=selector lo
  sumRangeFE2 17 fun l =>
    let n:=17*x+l
    let a:=loT.getD (n%256) 0
    if a=0 then 0 else m2B (lamT.getD l 0) (m2B a (sA.getD (n/256) 0))

private theorem linkInner_eq (lam lo:List FE2) (sA:Array FE2) (x:Nat) :
    linkInner lam lo sA x =
      sumRangeFE2 17 fun l =>
        m2B ((Array.ofFn (n:=17) fun i => eqAtFB lam i.val).getD l 0)
          (m2B ((eqKernelAFB lo).getD ((17*x+l)%256) 0) (sA.getD ((17*x+l)/256) 0)) :=by
  simp only [linkInner,selector_eq]
  apply congrArg (sumRangeFE2 17)
  funext l
  split
  · next he => rw [he,m2B_mul,m2B_mul,zero_mul,mul_zero]
  · rfl

private def linkRows (ρ lam lo:List FE2) (sA:Array FE2) : FE2 :=
  let lamT:=Array.ofFn (n:=17) fun l => eqAtFB lam l.val
  let loT:=selector lo
  let rlo:=eqKernelAFB (ρ.take 6)
  let rhi:=eqKernelAFB (ρ.drop 6)
  let row:=fun x:Nat =>
    m2B (m2B (rlo.getD (x%64) 0) (rhi.getD (x/64) 0)) (sumRangeFE2 17 fun l =>
      let n:=17*x+l
      let a:=loT.getD (n%256) 0
      if a=0 then 0 else m2B (lamT.getD l 0) (m2B a (sA.getD (n/256) 0)))
  row 0 + sumRangeFE2 63 fun k => row (3009+k)

private theorem linkRows_eq (ρ lam lo:List FE2) (sA:Array FE2) :
    linkRows ρ lam lo sA=cLinkCDot8 ρ lam lo sA :=by
  let rlo:=eqKernelAFB (ρ.take 6)
  let rhi:=eqKernelAFB (ρ.drop 6)
  let row:=fun x:Nat =>
    m2B (m2B (rlo.getD (x%64) 0) (rhi.getD (x/64) 0)) (linkInner lam lo sA x)
  change row 0 + sumRangeFE2 63 (fun k => row (3009+k)) = _
  simp only [row,linkInner_eq]
  rfl

private def liveM (kc lo hi:List FE2) (hiTab:Array FE2) (s:List FE2) (sA:Array FE2):FE2 :=
  let tC:=liveScale (halfSelHi (kc.take 13) hi) fun _ =>
    (if (kc.take 13).length=13 then linkRows ((kc.take 13).take 12) (kc.drop 13) lo sA
      else cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 3072 17 sA +
        cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 3009 17 sA +
        cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 1 17 sA)
  let tD:=m2B (selXF 10 ((kc.take 13).take 12))
    (activeLane (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 lo hi hiTab s sA)
  tC + tD

private def sparseLink (kc lo hi:List FE2) (p:List FE2) (a:Array FE2) : FE2 :=
  let b:=pushSA a
  let h:=selector hi
  liveP kc lo hi h b.toList b + liveM kc lo hi h p a
private theorem sparseLink_eq : sparseLink = linkTerm:=by
  funext kc lo hi p a
  simp only [sparseLink,selector_eq,liveP,liveM,activeLane_eq,storeShift_eq,liveScale_eq,linkRows_eq]
  rfl
private structure Regions where
  pre:Array FE2
  tabs:RegTabs
  lane:FE2

@[noinline] private def makeRegions (o:OutBF) (lo:List FE2) : Regions :=
  let ry:=o.ry2.take yVars
  ⟨(eqPreGo ry lo 1).toArray,regTabsOf ry lo,headerLaneWeight ry lo⟩

private def readRegions (data:Regions) (o:OutBF) (lo:List FE2) : CorrectionEval :=
  regionWithS o lo data.pre data.tabs data.lane
private theorem readRegions_eq (o:OutBF) (lo:List FE2) :
    readRegions (makeRegions o lo) o lo=regionEval o lo:=rfl

-- Prepare the part of the region evaluation common to all high coordinates.
@[noinline] private def prepareRegion (o:OutBF) (a:Array FE2) : Array (Array FE2) :=
  (foldLadderGo (((o.ry2.take yVars).drop 8).take 8) 128 a).toArray

private def evalRegion (o:OutBF) (lo:List FE2) (data:Regions) (lad:Array (Array FE2))
    (hi s:List FE2) (a:Array FE2):FE2 :=
  let tx:=[o.ry2.getD yVars 0]
  let ry:=o.ry2.take yVars
  let ryLen:=ry.length
  let hiTab:=selector hi
  let row:=fun t => livePieceS t ry lo hi ryLen hiTab data.pre lad data.tabs s a
  let s0:=baseAllPiecesB0S.foldl (fun acc x => acc + row 0 x) 0
  let s1:=baseAllPiecesB1S.foldl (fun acc x => acc + row 1 x) 0
  let x0:=eqAtFB tx 0
  let x1:=eqAtFB tx 1
  (m2B x0 s0 + m2B x1 s1) + m2B x0 (headerAt data.lane 0 hi a) + m2B x1 (headerAt data.lane 1 hi a)

-- Both correction polynomials use the same table of high-coordinate weights.
private def scaleTable (hi:List FE2) (s tab:Array FE2) : ℕ→FE2 :=
  fun dst =>
    let k:=dst/256
    let v:=if k<64 then tab.getD k 0 else eqAtFB hi k
    if v=0 then 0 else m2B v (s.getD (dst%256) 0)

private theorem scaleTable_eq (hi:List FE2) (s:Array FE2) :
    scaleTable hi s (eqArrB 6 hi)=blockScale hi s:=by
  funext dst
  simp only [scaleTable,blockScale]
  have h : (if dst/256<64 then (eqArrB 6 hi).getD (dst/256) 0 else eqAtFB hi (dst/256)) =
      eqAtFB hi (dst/256) := by
    split
    · next h => rw [eqArrB_getD hi (show dst/256 < 2^6 from h),eqAtFB_eq]
    · rfl
  rw [h]
  split
  · next he => rw [he,m2B_mul,zero_mul]
  · rfl

private def correctionTerms (o:OutBF) (lo:List FE2) (data:Regions)
    (link:CorrectionEval) (hi s:List FE2) (sa:Array FE2) : FE2 × FE2 :=
  let u:=scaleTable hi sa (if hi.length=6 then selector hi else eqArrB 6 hi)
  let a:=sparsePoly fun j => u (checkpointBlock j) + u (xBlock j)
  let b:=sparsePoly fun j => u (xBlock j) + u (resultBlock j)
  let skipA:=a.all fun z => z == 0
  let skipB:=b.all fun z => z == 0
  let corr:=fun f:CorrectionEval =>
    (if skipA then 0 else f (bitsF 29 6) a a.toArray) +
    (if skipB then 0 else f (bitsF 37 6) b b.toArray)
  (link hi s sa + corr link,corr (readRegions data o lo))

private def evalCorrections (o:OutBF) (lo:List FE2) (data:Regions) (lad:Array (Array FE2))
    (link:CorrectionEval) (hi s:List FE2) (sa:Array FE2) : FE2 × FE2 :=
  let pair:=correctionTerms o lo data link hi s sa
  (pair.1,evalRegion o lo data lad hi s sa + pair.2)

private theorem evalRegion_eq (o:OutBF) (lo:List FE2) (data:Regions)
    (hi s:List FE2) (a:Array FE2) :
    evalRegion o lo data (prepareRegion o a) hi s a=readRegions data o lo hi s a:=by
  simp only [evalRegion,selector_eq]
  rfl

private theorem evalCorrections_eq (o:OutBF) (lo:List FE2) (data:Regions)
    (link:CorrectionEval) (hi s:List FE2) (sa:Array FE2) :
    evalCorrections o lo data (prepareRegion o sa) link hi s sa =
      pairedCorrections link (readRegions data o lo) hi s sa:=by
  have ht : (if hi.length=6 then selector hi else eqArrB 6 hi)=eqArrB 6 hi := by
    by_cases h:hi.length=6 <;> simp only [h,eqArrB,selector_eq,↓reduceIte]
  simp only [evalCorrections,correctionTerms,ht,scaleTable_eq,evalRegion_eq]
  rfl

private theorem nodes_dot (ps:Nodes) (a:List FE2) (f:List (List FE2→FE2)) :
    applyNodes ps (fun x => dotF a (f.map fun g => g x)) =
      dotF a (f.map (applyNodes ps)) := by
  simp only [dotF,← List.sum_eq_foldl]
  induction a generalizing f with
  | nil => simp [applyNodes,m2B_mul]
  | cons a as ih =>
    cases f with
    | nil => simp [applyNodes,m2B_mul]
    | cons g gs =>
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons]
      rw [nodes_add,nodes_scale,ih]

private theorem fold_dot (ps:Nodes) (a:List FE2) (b c d e f g:List FE2→FE2) :
    applyNodes ps (fun x => dotF a [b x,c x,d x,e x,f x,g x]) =
      dotF a [applyNodes ps b,applyNodes ps c,applyNodes ps d,applyNodes ps e,
        applyNodes ps f,applyNodes ps g] :=
  nodes_dot ps a [b,c,d,e,f,g]

private def partialDot (ps:Nodes) (a:FE2) (b:List FE2) :=
  m2B a (applyNodes ps (eqWords b))

private theorem partialDot_eq (ps:Nodes) (a:FE2) (b:List FE2) :
    partialDot ps a b=applyNodes ps (fun hi => a * eqPtFB b hi) := by
  rw [partialDot,show eqWords = eqPtFB from funext fun x => funext (eqWords_eq x),m2B_mul,nodes_scale]

private def weightedSuffix (ps:Nodes) (l:List (FE2 × List FE2)) : FE2 :=
  (l.map fun z => partialDot ps z.1 z.2).sum

private theorem weightedSuffix_eq (ps:Nodes) (l:List (FE2 × List FE2)) :
    weightedSuffix ps l=applyNodes ps (fun hi => evalSuffix l hi 0) := by
  have hp (hi:List FE2) (a:FE2) :
      evalSuffix l hi a = a + (l.map fun z => m2B z.1 (eqPtFB z.2 hi)).sum := by
    induction l generalizing a with
    | nil => simp [evalSuffix]
    | cons z zs ih =>
      simp only [evalSuffix,List.foldl_cons,List.map_cons,List.sum_cons]
      rw [← evalSuffix,ih,eqWords_eq,add_assoc]
  simp only [hp,zero_add,weightedSuffix]
  clear hp
  induction l with
  | nil => simp [applyNodes,m2B_mul]
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,partialDot_eq,m2B_mul,nodes_add]
    simpa only [partialDot_eq,m2B_mul] using congrArg (fun v => applyNodes ps (fun hi => z.1*eqPtFB z.2 hi) + v) ih

-- Only the first eight coordinates vary across the low choices.
-- Keep the middle and the high factors outside the sum over those choices.
private def fixedPlanes (m:List FE2) : List FE2 → List FE2 → List (FE2 × List FE2 × List FE2)
  | _,[] => []
  | p,c :: cs =>
    let mid:=p.drop 8
    (m2B c (eqPtFB (mid.take m.length) m),p.take 8,mid.drop m.length) ::
      fixedPlanes m (p.map FE2.sq) cs

private def fixedAt (m:List FE2) (t:List FE2 × FE2) : FE2 × List FE2 × List FE2 :=
  let mid:=t.1.drop 8
  (m2B t.2 (eqWords (mid.take m.length) m),t.1.take 8,mid.drop m.length)

private theorem fixedAt_eq (m p cf:List FE2) :
    (powerPlanes p cf).map (fixedAt m) = fixedPlanes m p cf := by
  induction cf generalizing p with
  | nil => rfl
  | cons c cs ih =>
    simp only [powerPlanes,List.map_cons,fixedAt,eqWords_eq,show Subfield32.Fast.squareF=FE2.sq from funext Subfield32.Fast.squareF_eq,fixedPlanes,ih]

private def foldPlanes (ps:Nodes) (h:High) (l:List (FE2 × List FE2 × List FE2)) :=
  (l.map fun z => m2B (partialDot h.ps z.1 z.2.2)
    (applyNodes ps (eqWords z.2.1))).sum

private theorem foldPlanes_eq (ps:Nodes) (h:High) (m p cf:List FE2)
    (hl:∀ z∈ps,z.2.length=8) :
    foldPlanes ps h (fixedPlanes m p cf) =
      applyNodes ps fun lo => weightedSuffix h.ps (prefixes (lo++m) p cf) :=by
  induction cf generalizing p with
  | nil => simp [foldPlanes,eqWords_eq,fixedPlanes,weightedSuffix,prefixes,applyNodes,m2B_mul]
  | cons c cs ih =>
    have step (lo:List FE2) :
        weightedSuffix h.ps (prefixes (lo++m) p (c::cs)) =
          partialDot h.ps (m2B c (eqPtFB (p.take (lo++m).length) (lo++m))) (p.drop (lo++m).length) +
          weightedSuffix h.ps (prefixes (lo++m) (p.map FE2.sq) cs) := rfl
    simp only [step,nodes_add]
    rw [←ih]
    simp only [fixedPlanes,foldPlanes,List.map_cons,List.sum_cons]
    congr 1
    simp only [partialDot,m2B_mul]
    rw [←nodes_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    have len:=hl z hz
    simp only [List.length_append,len,List.drop_drop,m2B_mul]
    rw [splitPrefix, len, List.take_take, Nat.min_eq_left (by lia : 8≤8+m.length),
      List.drop_take,show 8+m.length-8=m.length by lia,eqWords_eq]
    ring

private def foldLeaf (h:High) (a b:FE2) :=
  m2B a (h.table.getD 30 0) + m2B b (h.table.getD 31 0)

private theorem highAt (h:High) (i:Nat) (hi:i<64) :
    h.table.getD i 0=applyNodes h.ps (fun x => eqAtFB x i) :=by
  rw [h.same,combinedTable_eq _ _ hi]
  unfold applyNodes
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hn:=h.len p hp
  dsimp only
  rw [selector_eq,eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (by rw [hn]; exact hi),eqAtFB_eq]

private theorem foldLeaf_eq (h:High) (a b:FE2) :
    foldLeaf h a b=applyNodes h.ps (fun x => onLanes a b x) :=by
  simp only [foldLeaf,onLanes,highAt h _ (by decide : 30<64),highAt h _ (by decide : 31<64),
    m2B_mul,nodes_add,nodes_scale]

-- The high index of an aligned region is constant across that region.
-- Accumulate the weights at that index before computing the region value.
private abbrev Piece := (YSrc × YReg × ℕ) × Bool × ℕ

private def regionRow (h:High) (t:Nat) (ry lo:List FE2) (data:Regions) (lad:Array (Array FE2))
    (s:List FE2) (a:Array FE2) (x:Piece) : FE2 :=
  let p:=x.1.2.1
  let b:=x.1.2.2
  let l:=p.log
  if l≤16 ∧ l≤ry.length ∧ p.base%2^l=0 ∧ b%2^l=0 ∧ b/65536<64 then
    let v:=h.table.getD (b/65536) 0
    if v=0 then 0 else
      if l≤8 then
        m2B (m2B (ryEqT data.tabs ry l p.base)
                 (m2B (data.pre.getD l 0) (loEqT data.tabs lo l b)))
           (m2B v (a.getD ((b/256)%256) 0))
      else
        m2B (m2B (ryEqT data.tabs ry l p.base) (data.pre.getD 8 0))
           (m2B v ((lad.getD (l-8) #[]).getD ((b/2^l)%2^(16-l)) 0))
  else applyNodes h.ps fun hi => livePieceS t ry lo hi ry.length (selector hi) data.pre lad data.tabs s a x

private theorem nodes_coeff (ps:Nodes) (a b:FE2) (f:List FE2→FE2) :
    applyNodes ps (fun x => m2B a (m2B (f x) b)) = m2B a (m2B (applyNodes ps f) b) := by
  simp only [m2B_mul,mul_comm _ b,nodes_scale]

private theorem region_zero (a b:FE2) : m2B a (m2B 0 b) = 0 := by
  simp only [m2B_mul,zero_mul,mul_zero]

private theorem regionRow_eq (h:High) (t:Nat) (ry lo:List FE2) (data:Regions) (lad:Array (Array FE2))
    (s:List FE2) (a:Array FE2) (x:Piece) (hx:x.2.2=x.1.2.2/65536) :
    regionRow h t ry lo data lad s a x =
      applyNodes h.ps fun hi => livePieceS t ry lo hi ry.length (selector hi) data.pre lad data.tabs s a x :=by
  unfold regionRow
  dsimp only
  split
  · next he =>
    obtain ⟨hl,hr,hp,hb,hq⟩:=he
    let p:=x.1.2.1
    let b:=x.1.2.2
    let l:=p.log
    let idx:=b/65536
    have hr' : x.1.2.1.log≤22:=by lia
    let term:=fun v:FE2 =>
      if l≤8 then
        m2B (m2B (ryEqT data.tabs ry l p.base)
                 (m2B (data.pre.getD l 0) (loEqT data.tabs lo l b)))
            (m2B v (a.getD ((b/256)%256) 0))
      else
        m2B (m2B (ryEqT data.tabs ry l p.base) (data.pre.getD 8 0))
            (m2B v ((lad.getD (l-8) #[]).getD ((b/2^l)%2^(16-l)) 0))
    have term_zero : term 0 = 0 := by
      dsimp only [term]
      split <;> exact region_zero _ _
    have ht (hi:List FE2) : livePieceS t ry lo hi ry.length (selector hi) data.pre lad data.tabs s a x =
        term ((selector hi).getD idx 0) :=by
      simp only [livePieceS,pieceDot8,term,p,b,l,idx,hl,hr,hr',hp,hb,hq,↓reduceIte]
      split
      · next e =>
        have hz:=e.2.2
        rw [hx] at hz
        rw [hz]
        exact term_zero.symm
      · rfl
    have ht' : applyNodes h.ps (fun hi => term ((selector hi).getD idx 0)) = term (h.table.getD idx 0) :=by
      rw [h.same,combinedTable_eq _ _ (show idx<64 from hq)]
      dsimp only [term]
      split <;> exact nodes_coeff h.ps _ _ (fun hi => (selector hi).getD idx 0)
    rw [nodes_congr h.ps ht,ht']
    split
    · next hz =>
      change h.table.getD idx 0 = 0 at hz
      rw [hz]
      exact term_zero.symm
    · rfl
  · rfl

private theorem nodes_fold {α:Type} (ps:Nodes) (l:List α)
    (f:α→List FE2→FE2) (g:α→FE2)
    (h:∀ x∈l, g x=applyNodes ps (f x)) :
    l.foldl (fun acc x => acc + g x) 0 =
      applyNodes ps (fun hi => l.foldl (fun acc x => acc + f x hi) 0) := by
  have aux (q:List α) (t:α→FE2) (b:FE2) :
      q.foldl (fun acc x => acc+t x) b=b+(q.map t).sum:=by
    induction q generalizing b with
    | nil => simp
    | cons a q ih => simp [ih,add_assoc]
  simp only [aux,zero_add]
  induction l with
  | nil => simp [applyNodes,m2B_mul]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,nodes_add]
    exact congrArg₂ (· + ·) (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private def sumRegions (h:High) (o:OutBF) (lo:List FE2) (data:Regions)
    (lad:Array (Array FE2)) (s:List FE2) (a:Array FE2) : FE2 :=
  let tx:=[o.ry2.getD yVars 0]
  let ry:=o.ry2.take yVars
  let row:=fun t => regionRow h t ry lo data lad s a
  let s0:=baseAllPiecesB0S.foldl (fun acc x => acc + row 0 x) 0
  let s1:=baseAllPiecesB1S.foldl (fun acc x => acc + row 1 x) 0
  let x0:=eqAtFB tx 0
  let x1:=eqAtFB tx 1
  let head:=fun i => m2B data.lane (m2B (h.table.getD i 0) (a.getD 202 0))
  (m2B x0 s0 + m2B x1 s1) + m2B x0 (head 30) + m2B x1 (head 31)

private theorem sumRegions_eq (h:High) (o:OutBF) (lo:List FE2) (data:Regions)
    (lad:Array (Array FE2)) (s:List FE2) (a:Array FE2) :
    sumRegions h o lo data lad s a=applyNodes h.ps (fun hi => evalRegion o lo data lad hi s a) := by
  let ry:=o.ry2.take yVars
  have pieces (xs:List (YSrc × YReg × ℕ)) (t:Nat) :
      (piecesS xs).foldl (fun acc x => acc + regionRow h t ry lo data lad s a x) 0 =
        applyNodes h.ps (fun hi => (piecesS xs).foldl (fun acc x =>
          acc + livePieceS t ry lo hi ry.length (selector hi) data.pre lad data.tabs s a x) 0) :=by
    simp only [← Array.foldl_toList]
    refine nodes_fold h.ps _ (fun x hi => livePieceS t ry lo hi ry.length (selector hi) data.pre lad data.tabs s a x) _ ?_
    intro x hx
    apply regionRow_eq
    simp only [piecesS,List.toList_toArray,List.mem_map] at hx
    obtain ⟨e,_,rfl⟩:=hx
    rfl
  simp only [sumRegions,evalRegion,baseAllPiecesB0S,baseAllPiecesB1S,KBB.Four.Fast.headerAt,
    SPB.streamSlotB,Nat.one_ne_zero,↓reduceIte]
  change (m2B _ ((piecesS baseAllPiecesB0).foldl (fun acc x => acc + regionRow h 0 ry lo data lad s a x) 0) +
      m2B _ ((piecesS baseAllPiecesB1).foldl (fun acc x => acc + regionRow h 1 ry lo data lad s a x) 0)) +
    m2B _ (m2B data.lane (m2B (h.table.getD 30 0) (a.getD 202 0))) +
    m2B _ (m2B data.lane (m2B (h.table.getD 31 0) (a.getD 202 0))) = _
  simp only [pieces,m2B_mul,nodes_add,nodes_scale,ry]
  simp only [mul_comm _ (a.getD 202 0),nodes_scale,highAt h 30 (by decide),highAt h 31 (by decide)]


private def foldPair (ps:Nodes) (f:List FE2→FE2 × FE2) : FE2 × FE2 :=
  let l:=ps.map fun p => (p.1,f p.2)
  ((l.map fun p => m2B p.1 p.2.1).sum,(l.map fun p => m2B p.1 p.2.2).sum)

private theorem foldPair_eq (ps:Nodes) (f:List FE2→FE2 × FE2) :
    foldPair ps f=(applyNodes ps (fun x => (f x).1),applyNodes ps (fun x => (f x).2)) := by
  simp only [foldPair,applyNodes,List.map_map,Function.comp_def]

private theorem foldCorrections (h:High) (o:OutBF) (lo:List FE2) (data:Regions)
    (lad:Array (Array FE2)) (link:CorrectionEval) (s:List FE2) (sa:Array FE2) :
    let extra:=fun hi => correctionTerms o lo data link hi s sa
    let corr:=fun hi => evalCorrections o lo data lad link hi s sa
    let pair:=foldPair h.ps extra
    (pair.1,sumRegions h o lo data lad s sa+pair.2) = foldPair h.ps corr :=by
  simp only [foldPair_eq,sumRegions_eq,evalCorrections,nodes_add]

private theorem addEndpoint {F:Type} [Field F] (v:List F) (a b c d e f x:F) :
    dotF v [a,b,c,d,e,f] + v.getD 2 0 * x=dotF v [a,b,x+c,d,e,f] := by
  match v with
  | [] | [_] | [_,_] => simp [dotF]
  | p::q::r::xs =>
    simp only [dotF,← List.sum_eq_foldl,List.zipWith_cons_cons,List.sum_cons,
      List.getD_cons_succ,List.getD_cons_zero,mul_add]
    ac_rfl

private def composeBlock (cache:Array SharedRow) (ready:Prop) [Decidable ready]
    (coeffs:List FE2) (localDot:Array SharedRow→List FE2→Tail × (High→FE2))
    (joint:Array SharedRow→Nodes→High→FE2)
    (proof:∀ t ps h, ready ∧ (∀ z∈ps,z.2.length=8) → applyNodes ps (fun l => (localDot t l).2 h) +
      coeffs.getD 2 0 * joint t ps h = applyNodes ps (fun l => (localDot t l).1.fold h)) : Block :=
  let view:=fun t l => (localDot t l).1
  ⟨cache,view,fun t ps h =>
    if ready ∧ (∀ z∈ps,z.2.length=8) then
      let extra:=applyNodes ps fun l => (localDot t l).2 h
      extra + coeffs.getD 2 0 * joint t ps h
    else applyNodes ps fun l => (view t l).fold h,by
    intro t ps h
    split
    · next hp => exact proof t ps h hp
    · rfl⟩

-- The dot product evaluator is shared with the four-checkpoint verifier.
-- The two lane tables and the conjugates depend only on the front transcript.
@[noinline] private def prepareDot (c0 c1:PointValue) (p:FrontWord) (mu:FE2)
    (rl:List (FE2 × FE2)) (gamma:FE2): (List FE2→List FE2→Block) × FClaim :=
  let f:=mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl
  let c:=batchF gamma (pcFB c0 :: pcFB c1 :: f :: residues p)
  let sp:=endWord p.1.1.1
  let w:=wBitOfFB p.2
  let a:=p.1.1.2.2
  let cs:=KBB.Six.Fast.accCoefficients a
  let eqs:=eqArrB 7 a.zs
  let coeffs:=powersF gamma 6
  let cf:=cfListB (rl.map Prod.snd)
  let planes:=List.zipWith m2B (List.zipWith m2B cf (FrobK.frobPowsF 64 mu)) (upsFB w.om)
  let planeData:=powerPlanes w.pt planes
  let r:=(pointPowers 64 (sp.point.take 13)).toArray
  let seg:=(pointPowers 64 (segValues sp.point)).toArray
  let A:=pairedTable sp.forward
  let B:=pairedTable sp.backward
  let aW:=packRows A
  let bW:=packRows B
  let rowData:=selectors r
  let g:List FE2→List FE2→Block:=fun m v =>
    let sA:=eqKernelAFB m
    let s:=sA.toList
    let lad:=prepareRegion p.2 sA
    let cache:=factoredShared rowData v m sA
    let localDot:=fun cache lo =>
    let endpoint:=prepareEndpoint cache r seg cf A B aW bW rfl rfl lo sA
    let data:=makeRegions p.2 lo
    let suff:=planeData.map (prefixAt (lo++m))
    let pc:=fun p:List FE2 =>
      let headWeight:=eqWords (p.take (lo++m).length) (lo++m)
      let tail:=p.drop (lo++m).length
      fun hi => headWeight * eqWords tail hi
    let pc0:=pc c0.1
    let pc1:=pc c1.1
    let leaf:=leafValue lo (selector lo) sA
    let l0:=leafBand cs eqs leaf 0
    let l1:=leafBand cs eqs leaf 1
    let corr:=fun hi => evalCorrections p.2 lo data lad (sparseLink p.1.2 lo) hi s sA
    let extra:=fun hi => correctionTerms p.2 lo data (sparseLink p.1.2 lo) hi s sA
    let inheritedDot:=fun t hi =>
    let X:=lo ++ m ++ hi
    let d0:=pc0 hi
    let d1:=pc1 hi
    let dF:=if sp.point.length=16 then
        endpoint.evaluate t hi + useSuffix w.pt planes (lo++m) suff hi
      else dot8 (mergedClaim sp w mu rl).f lo hi s
    let pair:=corr hi
    let dL:=pair.1
    let dA:=onLanes l0 l1 hi
    let dR:=pair.2
    dotF coeffs [d0,d1,dF,dL,dA,dR]
    let post:=fun (t:Array RowData) (h:High) (value suffix:FE2) =>
      let pair:=foldPair h.ps extra
      let dF:=if sp.point.length=16 ∧ w.pt.length=22 then
          value + suffix
        else applyNodes h.ps fun hi =>
          if sp.point.length=16 then endpoint.evaluate t hi + useSuffix w.pt planes (lo++m) suff hi
          else dot8 (mergedClaim sp w mu rl).f lo hi s
      dotF coeffs [applyNodes h.ps pc0,applyNodes h.ps pc1,dF,pair.1,foldLeaf h l0 l1,sumRegions h p.2 lo data lad s sA+pair.2]
    let rest:=fun h => post endpoint.rows h 0 0
    let verified:Tail:=⟨endpoint.rows,inheritedDot,fun t h => post t h (endpoint.combine t h) (weightedSuffix h.ps suff),by
      intro t h
      dsimp only [post]
      have hc:=foldCorrections h p.2 lo data lad (sparseLink p.1.2 lo) s sA
      simp only [inheritedDot,foldLeaf_eq,fold_dot]
      have h1:=congrArg Prod.fst hc
      have h2:=congrArg Prod.snd hc
      dsimp only at h1 h2
      simp only [foldPair_eq] at h1 h2
      simp only [extra,corr,foldPair_eq]
      simp only [h1,h2]
      by_cases hp:sp.point.length=16 ∧ w.pt.length=22
      · simp only [hp,↓reduceIte,useSuffix,endpoint.correct,weightedSuffix_eq,nodes_add]
        rfl
      · rw [ite_eq_right hp]
        ⟩
    (verified,rest)
    let fixed:=planeData.map (fixedAt m)
    composeBlock cache (sp.point.length=16 ∧ w.pt.length=22)
      coeffs localDot
      (fun t ps h => foldRows r seg cf aW bW h ps (fun l => endpointRows t r bW l sA) +
        foldPlanes ps h fixed) (by
        intro t ps h hp
        dsimp only [fixed,planeData]
        rw [endpointBatch,fixedAt_eq,foldPlanes_eq _ _ _ _ _ hp.2,←nodes_add]
        simp only [localDot,planeData,prefixes_eq,Tail.fold,hp.1,and_self,↓reduceIte,zero_add]
        rw [←nodes_scale,←nodes_add]
        apply nodes_congr
        intro lo
        rw [addEndpoint,add_zero])
  (g,c)
private theorem prepareDot_eq (c0 c1:PointValue) (p:FrontWord) (mu:FE2)
    (rl:List (FE2 × FE2)) (gamma:FE2) (X:List FE2) (hX:X.length=22) :
    ((prepareDot c0 c1 p mu rl gamma).1 ((X.drop 8).take 8) ((X.take 8).drop 4) |>.atLo (X.take 8)).run (X.drop 16) =
      terminalDot c0 c1 p mu rl gamma (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray:=by
  have splitX:X.take 8 ++ (X.drop 8).take 8 ++ X.drop 16=X:=by
    rw [show X.drop 16=(X.drop 8).drop 8 by rw [List.drop_drop]]
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have kernel:=middleWeights_eq X hX
  unfold middleWeights at kernel
  have he:=endpoint_eq
  unfold Tail.run at he
  have hl : (X.take 8).length=8 := by simp [hX]
  have kernelA := congrArg List.toArray kernel
  rw [Array.toArray_toList] at kernelA
  simp only [prepareDot,factoredShared_eq,eqWords_eq,kernelA,prefixes_eq,sharedTable_eq,composeBlock,Block.atLo,Tail.run,evalCorrections_eq,readRegions_eq,sparseLink_eq,useSuffix_eq,onLanes_eq,←splitPrefix,splitX,pcAt_eq _ X hX,ringAt_eq _ _ X hX,he,
    pairedCorrections_eq _ _ _ _ _ _ hl]
  rfl

structure Armed where
  claim:FClaim
  lowerPart:List FE2→Block
  run_eq:∀ Y Q H,((lowerPart Y).atLo Q).run H=claim.f ((Q++Y)++H)

private def assemble (g:List FE2→List FE2→Block) (c:FClaim):Armed :=
  let eval:=fun X:List FE2 =>
    let lo:=X.take 8
    if X.length=22 then ((g ((X.drop 8).take 8) (lo.drop 4)).atLo lo).run (X.drop 16)
    else c.f X
  let lowerPart:=fun Y:List FE2 =>
    let pre:=g (Y.drop 4) (Y.take 4)
    let atPoint:=fun cache (Q:List FE2) =>
      if Y.length=12 ∧ Q.length=4 then
        let u:=pre.evaluate cache (Q ++ Y.take 4)
        ⟨u.rows,fun t H => if H.length=6 then u.evaluate t H else c.f ((Q++Y)++H),
          u.combine,by
          intro t h
          rw [u.correct]
          apply congrArg List.sum
          apply List.map_congr_left
          intro p hp
          simp only [h.len p hp,↓reduceIte]⟩
      else ⟨#[],fun _ H => eval ((Q++Y)++H),fun _ h => applyNodes h.ps (fun H => eval ((Q++Y)++H)),by intros; rfl⟩
    (⟨pre.cache,atPoint,fun cache ps h =>
      if Y.length=12 ∧ (ps.all fun p => p.2.length == 4) then
        pre.combine cache (ps.map fun p => (p.1,p.2 ++ Y.take 4)) h
      else applyNodes ps (fun l => (atPoint cache l).fold h),by
        intro cache ps h
        split
        · next hp =>
          rw [pre.correct]
          simp only [applyNodes,List.map_map,Function.comp_def]
          apply congrArg List.sum
          apply List.map_congr_left
          intro p hp'
          have hq:=beq_iff_eq.mp (List.all_eq_true.mp hp.2 p hp')
          simp only [atPoint,hq,hp.1,↓reduceIte,and_self,Tail.fold]
        · rfl⟩:Block)
  ⟨⟨eval,c.v⟩,lowerPart,by
    intro Y Q H
    by_cases h:Y.length=12 ∧ Q.length=4
    · obtain ⟨hy,hq⟩:=h
      have ht:((Q++Y)++H).take 8=Q++Y.take 4:=by
        rw [List.take_append_of_le_length (by simp [hq,hy])]
        rw [List.take_append,List.take_of_length_le (by omega),hq]
      have hd:((Q++Y)++H).drop 16=H:=by
        rw [show 16=(Q++Y).length by simp [hq,hy],List.drop_left]
      have hm:(((Q++Y)++H).drop 8).take 8=Y.drop 4:=by
        rw [List.drop_append_of_le_length (by simp [hq,hy]),List.drop_append,
          List.drop_eq_nil_of_le (by omega),List.nil_append,hq]
        rw [List.take_append_of_le_length (by simp [hy]),List.take_of_length_le (by simp [hy])]
      have hv:(Q++Y.take 4).drop 4=Y.take 4:=by rw [← hq,List.drop_left]
      simp only [lowerPart,Block.atLo,Tail.run,hy,hq,and_self,↓reduceIte,eval,List.length_append,ht,hd,hm,hv]
      split <;> rename_i h
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
    · simp only [lowerPart,Block.atLo,Tail.run,h,↓reduceIte]⟩

private def makeClaim (c0 c1:PointValue) (p:FrontWord) (mu:FE2)
    (rl:List (FE2 × FE2)) (gamma:FE2):Armed :=
  let v:=prepareDot c0 c1 p mu rl gamma
  assemble v.1 v.2
private theorem makeClaim_eq (c0 c1:PointValue) (p:FrontWord) (mu:FE2)
    (rl:List (FE2 × FE2)) (gamma:FE2) :
    (makeClaim c0 c1 p mu rl gamma).claim =
      let f:=mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl
      let c:=batchF gamma (pcFB c0 :: pcFB c1 :: f :: residues p)
      FClaim.mk (interpF c.f) c.v:=by
  unfold makeClaim assemble
  dsimp only
  congr 1
  funext X
  unfold interpF
  split_ifs with h
  · rw [prepareDot_eq _ _ _ _ _ _ X h,terminalDot_eq _ _ _ _ _ _ _ _ _ (by simp [h]) (by simp [h])]
  · rfl
def armedRapid (x:Hdr):VF Armed :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (frontF x y) fun p =>
  VF.bind (fE2Sample gC1) fun mu =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT=true ∧
      Params17BS.batchT≤2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => VF.pure (makeClaim c.1 c.2 p mu rl (v.getD 0 0))
def rapid (x:Hdr):VF FClaim:=VF.bind (armedRapid x) fun c => VF.pure c.claim
theorem rapid_eq (x:Hdr) :
    rapid x=VF.bind (fast x) (fun c => VF.pure (FClaim.mk (interpF c.f) c.v)):=by
  unfold rapid armedRapid fast
  rw [← fCommitBB_eq]
  unfold fCommitBD fCommitBB fastPhase switch fRingPhaseB claimOfBHF
  simp only [vf_bind_assoc,vf_bind_pure_left,vf_bind_guard_left]
  refine vf_bind_congr _ fun y => vf_bind_congr _ fun _ => vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z => vf_bind_congr _ fun y0 => vf_bind_congr _ fun y1 =>
    vf_bind_congr _ fun p => vf_bind_congr _ fun mu => vf_bind_congr _ fun rl =>
    vf_guard_congr _ (vf_bind_congr _ fun v => ?_)
  exact congrArg VF.pure (makeClaim_eq _ _ _ _ _ _)
end

def header (p:Proof):=p.extract 0 824
def view (p:Proof):=hdrView P17B (bl (header p))
theorem fast_logged {p:Proof} {s:NS} {cl:FClaim}
    (hg:guard6=true) (hc:regChkB base6.Ti=true)
    (h:fast (view p) p s.acc.reverse=some (cl,[])) :
    replayP (spec (view p)) (s.acc.reverse.map (NV.val p))=some (cl.dec,[]) ∧
    cl.dec.Multiaffine 22:=by
  have ht:=twin hg hc (view p) p s.acc.reverse
  rw [h] at ht
  have hp:replayP (spec (view p)) (s.acc.reverse.map (NV.val p))=some (cl.dec,[]):=by
    generalize replayP (spec (view p)) (s.acc.reverse.map (NV.val p))=w at ht ⊢
    cases ht with
    | some he => exact congrArg some (Prod.ext he.1.symm he.2)
  exact ⟨hp,retAll_replayP _ _ _ (spec_ma _) hp⟩
def inputOf (p:Proof) (cl:FClaim):Public :=
  ⟨cl.v.re.val.toNat,(FK.x*cl.v.im).val.toNat,digestAt p 840⟩
noncomputable def publicValue (pub:Public):E2 :=
  ProjectedPack.pair (FK.toBF64 ⟨UInt64.ofNat pub.lo⟩) (FK.toBF64 ⟨UInt64.ofNat pub.hi⟩)
theorem public_eq (cl:FClaim):publicValue (inputOf p cl)=cl.dec.2:=by
  change ProjectedPack.pair _ _=cl.v.toE2
  have he (a:FK):(⟨UInt64.ofNat a.val.toNat⟩:FK)=a:=by cases a; simp
  dsimp only [inputOf]
  rw [he,he,FK.toBF64_mul]
  exact ProjectedPack.pair_convert cl.v.toE2
structure Checked where
  claim:FClaim
  prev:Digest
  lowerPart:List FE2→Block
  run_eq:∀ Y Q H,((lowerPart Y).atLo Q).run H=claim.f ((Q++Y)++H)
def Checked.toArmed (x:Checked):Armed:=⟨x.claim,x.lowerPart,x.run_eq⟩
def validHeader (vk c:Digest) (p:Proof):Bool :=
  hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (header p)
def close (p:Proof) (s:NS):Option Checked :=
  if s.off=6240∧s.buf.size=0∧s.caps=[(840,23,64)] then
    match armedRapid (view p) p s.acc.reverse with
    | some (cl,[]) => some ⟨cl.claim,s.st,cl.lowerPart,cl.run_eq⟩
    | _ => none
  else none
theorem cap_bytes:32*2^capOfL (levsB P17B) 23 64=32:=by decide +kernel
def check (vk c:Digest) (p:Proof):Bound Checked 222 :=
  if flagB=true∧p.size=6240∧validHeader vk c p=true then
    (Bound.ask q0Q).next fun d =>
    (Bound.ask (digestBytes d ++ header p)).next fun st =>
    (drive p st).applyOpt (close p)
  else .reject
structure CheckedLog (L:Log) (vk c:Digest) (p:Proof) (x:Checked):Prop where
  flag:flagB=true
  size:p.size=6240
  headerOk:hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c (header p)=true
  value:publicValue (inputOf p x.claim)=x.claim.dec.2
  multiaffine:x.claim.dec.Multiaffine 22
  traced : ∃ d st s,(q0Q,d)∈L∧(digestBytes d ++ header p,st)∈L ∧
    s.off=6240∧s.buf.size=0∧s.caps=[(840,23,64)]∧s.st=x.prev ∧
    Extends L d x.prev 221∧success L (drive p st) s ∧
    (∀ k,(driveN p (levsB P17B) items (initial st) k).runLog L=(k s).runLog L) ∧
    replayP (spec (view p)) (s.acc.reverse.map (NV.val p))=some (x.claim.dec,[])
theorem close_spec {p:Proof} {s:NS} {x:Checked} (h:close p s=some x) :
    s.off=6240∧s.buf.size=0∧s.caps=[(840,23,64)]∧s.st=x.prev ∧
    rapid (view p) p s.acc.reverse=some (x.claim,[]):=by
  unfold close at h
  split at h
  · rename_i he
    split at h
    · rename_i v hv
      cases h
      refine ⟨he.1,he.2.1,he.2.2,rfl,?_⟩
      unfold rapid VF.bind
      rw [hv]
      rfl
    · contradiction
  · contradiction
theorem header_predecessor (d:Digest) (p:Proof) (hp:p.size=6240) :
    previous (digestBytes d ++ header p)=d:=by
  rw [request_eq]
  apply previous_rust
  have he:(bl (header p)).length=824:=by
    rw [← size_bl,header,ByteArray.size_extract,hp]; decide
  apply select_chain <;> rw [rust_size,he] <;> decide
theorem check_logged {L:Log} {vk c:Digest} {p:Proof} {x:Checked}
    (h:success L (check vk c p) x):CheckedLog L vk c p x:=by
  unfold check at h
  split at h
  · rename_i hh
    obtain ⟨d,hd,h⟩:=Bound.success_next h
    obtain ⟨st,hst,h⟩:=Bound.success_next h
    obtain ⟨s,hs,hc⟩:=Bound.success_applyOpt h
    obtain ⟨he,hb,ha,hl,hf⟩:=close_spec hc
    obtain ⟨hg,ht⟩:=Bool.and_eq_true_iff.mp hh.1
    rw [rapid_eq] at hf
    obtain ⟨⟨cl,acc⟩,hcl,hres⟩:=Option.bind_eq_some_iff.mp hf
    change some (FClaim.mk (interpF cl.f) cl.v,acc)=some (x.claim,[]) at hres
    have hacc:=congrArg Prod.snd (Option.some.inj hres)
    change acc=[] at hacc
    subst acc
    obtain ⟨hr,hma⟩:=fast_logged (s:=s) hg ht hcl
    rw [interpF_eq cl hma] at hres
    have heq : cl=x.claim := congrArg Prod.fst (Option.some.inj hres)
    rw [heq] at hr hma
    have hk:hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c (header p)=true:=by
      have hz:=hh.2.2
      rwa [validHeader,leafStmtF_eq,nodeStmtF_eq] at hz
    obtain ⟨hp,hpn⟩:=drive_logged p hs
    refine ⟨hh.1,hh.2.1,hk,public_eq p x.claim,hma,d,st,s,Bound.success_ask hd,
      Bound.success_ask hst,he,hb,ha,hl,?_,hs,hpn,hr⟩
    rw [← hl]
    exact (Extends.step (Bound.success_ask hst) (header_predecessor d p hh.2.1)).trans hp
  · exact (Bound.reject_false h).elim
theorem CheckedLog.statement {L:Log} {vk c:Digest} {p:Proof} {x:Checked}
    (h:CheckedLog L vk c p x) :
    digestAt (header p) 88=vk∧c=stmtWith leafStmt nodeStmt (header p):=by
  have hs:=h.headerOk
  simp only [hdrOkWithM,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨hs.1.1.1.1.2,hs.2⟩
def expanded (packet:Proof):=toQ (logicalFront packet)
theorem expanded_size (packet:Proof):(expanded packet).size=6240:=by
  rw [expanded,size_toQ,logicalFront_length]
def suffix (front:Bytes) (r:CompactB.Reader) (x:Checked):Bound Opening 1945 :=
  let pub:=inputOf (toQ front) x.claim
  ((parseCore pub x.prev front r).next fun pc =>
    (tailChain pc.suffix pc.second.carry.draw).next fun ds =>
      (tailOpen pc.suffix ds pc.samples.root).applyOpt fun rows =>
        some ⟨pc,ds,rows⟩).weaken (by rw [coreCost_eq])
theorem suffix_eq {packet:Proof} {b:Bytes} {r:CompactB.Reader}
    (h:readFront packet=some (b,r)) (x:Checked) :
    suffix b r x=ProjectedParser.parse (inputOf (toQ b) x.claim) x.prev packet:=by
  unfold ProjectedParser.parse
  rw [h]
  rfl
structure Input where
  front:Checked
  opening:Opening
def readAll (vk c:Digest) (packet:Proof):Bound Input 2167 :=
  match readFront packet with
  | none => .reject
  | some (b,r) =>
    (check vk c (toQ b)).next fun x =>
    (suffix b r x).applyOpt fun o => some ⟨x,o⟩
structure Verified (L:Log) (vk c:Digest) (packet:Proof) (x:Input):Prop where
  front:CheckedLog L vk c (expanded packet) x.front
  opening:ParsedLog L (inputOf (expanded packet) x.front.claim) x.front.prev packet x.opening
theorem readAll_logged {L:Log} {vk c:Digest} {packet:Proof} {x:Input}
    (h:success L (readAll vk c packet) x):Verified L vk c packet x:=by
  unfold readAll at h
  cases hh:readFront packet with
  | none =>
    rw [hh] at h
    exact (Bound.reject_false h).elim
  | some fr =>
    obtain ⟨b,r⟩:=fr
    rw [hh] at h
    obtain ⟨f,hf,ht⟩:=Bound.success_next h
    obtain ⟨o,ho,he⟩:=Bound.success_applyOpt ht
    rw [suffix_eq hh] at ho
    have hb:b=logicalFront packet:=by
      unfold readFront at hh
      split at hh
      · exact (Prod.mk.inj (Option.some.inj hh)).1.symm
      · cases hh
    subst b
    rw [← Option.some.inj he]
    exact ⟨check_logged hf,parse_logged ho⟩
theorem Verified.chain {L:Log} {vk c:Digest} {packet:Proof} {x:Input}
    (h:Verified L vk c packet x) (hb : ¬ProjectedTranscript.Bad L) :
    ∃ d f,(q0Q,d)∈L∧Extends L d f 548 ∧
      ∃! xs:List (Fin L.length),xs.length=549∧history L f xs∧xs.Pairwise (· > ·):=by
  obtain ⟨d,st,s,hd,_,_,_,_,_,hfront,_⟩:=h.front.traced
  obtain ⟨hcore,_,_,_⟩:=h.opening.core.tape
  obtain ⟨f,ht⟩:=h.opening.terminal.path
  have hall:=(hfront.trans hcore).trans ht
  exact ⟨d,f,hd,hall,((Extends.step hd rfl).trans hall).chrono hb⟩
def verifyWith (accept:Input→Bool) (vk c:Digest) (packet:Proof):OProg Bool :=
  (readAll vk c packet).prog.bind fun x => .ret (x.any accept)
theorem queries_verifyWith (accept:Input→Bool) (vk c:Digest) (packet:Proof)
    (H:Proof→Digest):((verifyWith accept vk c packet).queries H).length≤2167:=by
  rw [verifyWith,OProg.queries_bind,List.length_append,OProg.queries,List.length_nil,add_zero]
  exact (readAll vk c packet).cap H
theorem verifyWith_logged {L:Log} {accept:Input→Bool} {vk c:Digest} {packet:Proof}
    (h:(verifyWith accept vk c packet).runLog L=some true) :
    ∃ x,Verified L vk c packet x∧accept x=true:=by
  rw [verifyWith,CompactB.OProg.runLog_bind] at h
  cases he:(readAll vk c packet).prog.runLog L with
  | none => simp [he] at h
  | some y =>
    cases y with
    | none => simp [he,OProg.runLog] at h
    | some x =>
      refine ⟨x,readAll_logged he,?_⟩
      simpa [he,OProg.runLog] using h
end Lvm6.ProjectedFront
