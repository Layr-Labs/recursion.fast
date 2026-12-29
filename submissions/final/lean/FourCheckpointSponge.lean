import FourCheckpointHosts
import SixCheckpointSponge

-- FourCheckpointExits.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset
structure Boundary where
  point:List E2
  weights:Weights
  value:E2
def crossBoundary (forward backward:List E2) (mask:ℕ→E2) (out:PositionExit):Boundary :=
  let v:=inverseRoundWeights (fun j ↦ backward.getD j 0)
  let m:=fun j ↦ out.tail.sent.getD j 0
  let a:=pivotA 0 out.positions mask out.tail.beta
  let b:=pivotB 0 out.positions m
  let c:=pivotA 2 out.positions mask out.tail.beta
  let d:=pivotB 2 out.positions m
  ⟨out.point,crossWeights forward (fun j ↦ v.getD j 0) a b c d,
    out.tail.value + (a 960 + c 1600)⟩
def cycleBoundary (last:Bool) (w:Weights) (out:PositionExit):Boundary :=
  let m:=fun j ↦ out.tail.sent.getD j 0
  let a:=pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta
  let b:=pivotB 0 out.positions m
  let c:=pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta
  let d:=pivotB 2 out.positions m
  let nw:=cycleWeights w a b c d
  ⟨out.point,nw,(out.tail.value + (a 960 + c 960)) +
    segmentIota out.point nw.backward (if last then 5 else 4)⟩
def firstBoundary (s:Start) (o:FirstOut):Boundary :=
  crossBoundary s.weights s.weights (fun j ↦ (eqAtF s.mask j)⁻¹) ⟨o.point,o.positions,o.tail⟩
noncomputable def Boundary.CrossHolds (x:Boundary) (last:Bool) (off:ℕ) (col:Stack):Prop :=
  x.value=linearValue x.weights (column 16 (bitsOf (stateBits col off)) x.point)
    (column 16 (bitsOf (backRowAt last col)) x.point)
    (column 16 (bitsOf (fun u ↦ chiB (backRowAt last col u))) x.point)
noncomputable def Boundary.CycleHolds (x:Boundary) (last:Bool) (off:ℕ) (col:Stack):Prop :=
  x.value=weightedDirect (fun j ↦ x.weights.forward.getD j 0)
      (column 16 (bitsOf (stateBits col off)) x.point) +
    weightedDirect (fun j ↦ x.weights.backward.getD j 0)
      (column 16 (bitsOf (fun u ↦ sbit (backEndpoint last col u))) x.point)
theorem firstBoundaryHolds (s:Start) (o:FirstOut) (q:Stack) (rider:E2)
    (h:PivotHolds o.tail (posA s q o.point o.positions) (posB s q o.point o.positions) rider) :
    o.tail.carry=rider∧(firstBoundary s o).CrossHolds false 3 (logicalStack q):=by
  exact first_successor s q o.point o.positions o.tail rider h
private theorem correct_iota (v i t:E2) (h:v+i=t):t+i=v:=by
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
private theorem bitsOf_eq (f:ℕ→ℕ→Bool):bitsOf f=fun u j ↦ bitF (f u j):=rfl
theorem cycleBoundaryHolds (last:Bool) (col:Stack) (off:ℕ) (w:Weights) (out:PositionExit)
    (hp:out.point.length=16)
    (h:out.Holds (cycleTablesA last col off) (cycleTablesB last col w off)) :
    (cycleBoundary last w out).CycleHolds last off col:=by
  let f:=stateBits col off
  let y:=fun u j ↦ (bitF (backRowAt last col u j):E2)
  have ah:cycleTablesA last col off =
      fun p ↦ cycleAs (column 16 (fun u j ↦ bitF (Lb (f u) j)) p) (column 16 y p):=by
    funext p
    rfl
  have bh:cycleTablesB last col w off =
      fun p ↦ cycleBs w (column 16 (fun u j ↦ bitF (Lb (f u) j)) p) (column 16 y p):=by
    funext p
    rfl
  rw [ah,bh] at h
  have t:=cycle_transport w out.point f y out h rfl
  dsimp only at t
  let nw:=(cycleBoundary last w out).weights
  have iota:=column_iota last col out.point nw.backward hp
  dsimp only [nw,cycleBoundary] at iota
  dsimp only [Boundary.CycleHolds,cycleBoundary]
  rw [t]
  dsimp only [y]
  rw [iota,add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [bitsOf_eq,f]
theorem crossBoundaryHolds (col:Stack) (w:Weights) (out:PositionExit)
    (h:out.Holds (crossTablesA col) (crossTablesB col w)) :
    (crossBoundary w.forward w.backward (fun _ ↦ 1) out).CrossHolds true 1 col:=by
  unfold PositionExit.Holds at h
  rw [← sum_add_distrib] at h
  conv at h => rhs; arg 2; ext i; rw [add_comm]
  let t:=column 16 (bitsOf (beforeChi col 1)) out.point
  let y:=column 16 (bitsOf (backRowAt true col)) out.point
  let z:=column 16 (bitsOf (fun u ↦ chiB (backRowAt true col u))) out.point
  let m:=fun j ↦ out.tail.sent.getD j 0
  let v:=fun j ↦ (inverseRoundWeights (fun j ↦ w.backward.getD j 0)).getD j 0
  have blocks:=pivot_blocks 4 out.positions (fun _ ↦ (1:E2)) m
    (aTabA t) (cycleB w.forward (fun _ ↦ 0) t) (crossA y) (crossB v y z) out.tail.beta
  simp only [mul_one] at blocks
  dsimp only [Boundary.CrossHolds,crossBoundary]
  rw [h]
  unfold crossTablesA crossTablesB crossAs crossBs values
  rw [blocks]
  have step:=cross_step w.forward v (pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta)
    (pivotB 0 out.positions m) (pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta)
    (pivotB 2 out.positions m) (stateBits col 1) y z out.point
  change (_ + _) + _=_
  rw [show t=column 16 (fun u j ↦ bitF (Lb (stateBits col 1 u) j)) out.point from rfl,step]
  rw [add_comm _ (linearValue ..),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rfl
theorem cycleInitial (x:Boundary) {last:Bool} {off:ℕ} {col:Stack}
    (h:x.CrossHolds last (off+1) col) (hp:x.point.length=16) (ho:off < 6) :
    x.value + segmentIota x.point x.weights.forward off=cycleHost last col x.weights x.point off [] :=
  correct_iota _ _ _ ((cycleStart last col x.weights x.point hp off ho).trans h.symm)
theorem crossInitial (x:Boundary) {col:Stack} (h:x.CycleHolds false 2 col) (hp:x.point.length=16) :
    x.value + segmentIota x.point x.weights.forward 1=crossHost col x.weights x.point [] :=
  correct_iota _ _ _ ((crossStart col x.weights x.point hp).trans h.symm)
end Lvm6.KBB.Four
namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti Lvm6.KBB.Six.Fast Finset
abbrev decodeArray (a:Array FE2):=a.toList.map FE2.toE2
theorem readDec (a:Array FE2) (i:ℕ) :
    (a.getD i 0).toE2=(decodeArray a).getD i 0:=by
  rw [arr_getD_toList,toE2_getD]
def iotaF (point:List FE2) (w:Array FE2) (off:ℕ):FE2 :=
  let weights:=w.toList
  sumF ((List.range 8).map fun m =>
    m2B (eqAtFB (point.drop 13) m) (rcRefF weights (Lvm.keccakRC.getD (6*(m%4)+off) 0)))
theorem iotaDec (p:List FE2) (w:Array FE2) (off:ℕ) :
    (iotaF p w off).toE2=segmentIota (p.map FE2.toE2) (decodeArray w) off:=by
  unfold iotaF
  change _=sumF ((List.range 8).map fun m => eqAtF ((p.map FE2.toE2).drop 13) m *
    rcRefF (decodeArray w) (Lvm.keccakRC.getD (6*(m%4)+off) 0))
  simp only [decodeArray,← coe_tE,map_sumF,List.map_map,Function.comp_def,m2B_mul,
    eqAtFB_eq,map_mul,map_eqAtF,List.map_drop,map_rcRefF]
structure StartF where
  row:List FE2
  seg:List FE2
  lane:List FE2
def StartF.dec (s:StartF):Start:=⟨s.row.map FE2.toE2,s.seg.map FE2.toE2,s.lane.map FE2.toE2⟩
def StartF.point (s:StartF):=s.row ++ s.seg
def StartF.mask (s:StartF):=rhoPowFE2 ++ s.lane.drop 2
def StartF.weights (s:StartF):=firstWArrB s.lane
theorem startPoint (s:StartF):s.point.map FE2.toE2=s.dec.point:=List.map_append ..
theorem startMask (s:StartF):s.mask.map FE2.toE2=s.dec.mask:=by
  simp only [StartF.mask,Start.mask,StartF.dec,List.map_append,map_rhoPowFE2,List.map_drop]
  rfl
theorem startWeights (s:StartF):decodeArray s.weights=s.dec.weights:=by
  rw [StartF.weights,firstWArrB_eq]; exact firstWArr_dec s.lane
def startF:VF StartF :=
  VF.bind (fE2Samples gC1 13) fun r => VF.bind (fGPoint Six.gSegB 7) fun sl =>
    let s:StartF:=⟨r,sl.take 3,sl.drop 3⟩
    VF.guard (ne01F s.point && ne01F s.mask) (VF.pure s)
theorem startTwin:TwinF StartF.dec starter startF:=by
  unfold starter head startF
  simp only [bind_assoc,pure_bind]
  refine tw_bind (tw_e2Samples _ _) fun r => ?_
  refine tw_bind (tw_gPoint _ _) fun sl => ?_
  let s:StartF:=⟨r,sl.take 3,sl.drop 3⟩
  have he:s.dec=(⟨r.map FE2.toE2,(sl.map FE2.toE2).take 3,(sl.map FE2.toE2).drop 3⟩:Start):=by
    simp [s,StartF.dec,List.map_take,List.map_drop]
  change TwinF _ (VerifierProgram.require _ >>= _) (VF.guard _ _)
  rw [← he]
  exact tw_guardT _ _ (by rw [Bool.and_eq_true,← ne01F_iff,← ne01F_iff,startPoint,startMask]) (tw_pure rfl)
structure FirstF extends PositionF where
  lam:FE2
  scale:FE2
def FirstF.dec (p:FirstF):FirstOut :=
  ⟨p.point.map FE2.toE2,p.positions.map FE2.toE2,p.tail.dec,p.lam.toE2,p.scale.toE2⟩
def firstF (s:StartF) (ya yb:FE2):VF FirstF :=
  VF.bind (fE2Sample gC1) fun lam => VF.bind (fE2Sample gC1) fun scale =>
  VF.bind (fPackRoundsN gC3 s.point (iotaF s.point s.weights 3 + scale*(ya + lam*yb))) fun v =>
  VF.bind (fPackRoundsN gC3 s.mask v.1) fun p =>
  VF.bind (pivotF true 6 p.1) fun t => VF.pure ⟨⟨v.2,p.2,t⟩,lam,scale⟩
theorem firstTwin (s:StartF) (ya yb:FE2) :
    TwinF FirstF.dec (firstLayer s.dec ya.toE2 yb.toE2) (firstF s ya yb):=by
  unfold firstLayer firstF
  refine tw_bind (tw_e2Sample gC1) fun lam => tw_bind (tw_e2Sample gC1) fun scale => ?_
  rw [← startPoint,← startMask]
  refine tw_bind (tw_packRoundsNE gC3 s.point _ _ ?_) fun v => tw_bind (tw_packRoundsN gC3 s.mask v.1) fun p =>
    tw_bind (pivotTwin true 6 p.1) fun t => tw_pure rfl
  simp only [toE2_add',toE2_mul',iotaDec,startPoint,startWeights]
structure WeightF where
  forward:Array FE2
  backward:Array FE2
  direct:Array FE2
def WeightF.dec (w:WeightF):Weights:=⟨decodeArray w.forward,decodeArray w.backward,decodeArray w.direct⟩
def cycleCell (a b:ℕ→FE2) (base:FE2) (w extra:Array FE2) (x y z:ℕ):FE2 :=
  let atCol:=fun i => w.getD (64*(i+5*y)+z) 0
  let linear:=m2B base ((atCol x + atCol ((x+3)%5)) + extra.getD (64*(x+5*y)+z) 0)
  let s:=fun i => aSlot i y z
  linear + match x with
    | 0 => a (s 0) + m2B (b (s 2)) (atCol 3)
    | 1 => m2B (b (s 0)) (atCol 4) + m2B (b (s 1)) (atCol 0)
    | 2 => a (s 1)
    | 3 => m2B (b (s 1)) (atCol 1) + m2B (b (s 2)) (atCol 2)
    | _ => a (s 2)
def cycleArray (a b:ℕ→FE2) (w extra:Array FE2):Array FE2 :=
  let base:=b 960
  (Array.range 1600).map fun j => cycleCell a b base w extra ((j/64)%5) (j/320) (j%64)
private theorem decodeCell (a b:ℕ→FE2) (w extra:Array FE2) (x y z:Nat) :
    (cycleCell a b (b 960) w extra x y z).toE2 =
    cycleCoefficient (fun i => (a i).toE2) (fun i => (b i).toE2) (decodeArray w)
      (fun i => (extra.getD i 0).toE2) x y z :=by
  have hm (u v:FE2) : (m2B u v).toE2 = u.toE2 * v.toE2 :=
    (congrArg FE2.toE2 (m2B_mul u v)).trans (toE2_mul' u v)
  simp only [cycleCell,cycleCoefficient,aW]
  rw [toE2_add',hm,toE2_add',toE2_add',readDec,readDec]
  congr 1
  rcases x with _ | _ | _ | _ | x <;>
    simp only [hm,toE2_add',readDec]
private theorem mapCycleRange (n:Nat) (f:Nat→FE2) (g:Nat→E2)
    (h:∀ j,(f j).toE2 = g j) :
    decodeArray ((Array.range n).map f) = (List.range n).map g := by
  unfold decodeArray
  rw [Array.toList_map,Array.toList_range,List.map_map]
  exact List.map_congr_left (fun j _ => h j)

theorem cycleArrayDec (a b:ℕ→FE2) (w extra:Array FE2) :
    decodeArray (cycleArray a b w extra) =
      cycleVector (fun i => (a i).toE2) (fun i => (b i).toE2) (decodeArray w) (fun i => (extra.getD i 0).toE2):=by
  exact mapCycleRange 1600 _ _ (fun _ => decodeCell a b w extra _ _ _)
def transposed (a:Array FE2):Array FE2:=(linearTransposeF a.toList).toArray
theorem transposedDec (a:Array FE2):decodeArray (transposed a)=linearTransposeF (decodeArray a):=by
  simp only [decodeArray,transposed,List.toList_toArray,← coe_tE,map_linearTransposeF]
private def permuted := Array.ofFn (n:=1600) fun j => rhoPiDst j.val

private def transposedFast (a:Array FE2) :=
  let g := permuted.map fun i => a.getD i 0
  let sums := Array.ofFn (n:=320) fun i =>
    let atRow := fun y => g.getD (i.val+320*y) 0
    atRow 0 + atRow 1 + atRow 2 + atRow 3 + atRow 4
  Array.ofFn (n:=1600) fun j =>
    let x := j.val/64%5
    let z := j.val%64
    g.getD j.val 0 + sums.getD (64*((x+1)%5)+z) 0 +
      sums.getD (64*((x+4)%5)+(z+1)%64) 0

private theorem transposedFast_eq (a:Array FE2) : transposedFast a = transposed a := by
  let g := permuted.map fun i => a.getD i 0
  have entry (j:Nat) (hj:j<1600) : g.getD j 0 = gOfF a.toList j := by
    simp only [g,permuted,Array.getD_eq_getD_getElem?,Array.getElem?_map,
      Array.getElem?_ofFn,hj,↓reduceDIte,Option.map_some,Option.getD_some,gOfF]
    rw [← Array.getD_eq_getD_getElem?,arr_getD_toList]
  have col (x z:Nat) (hx:x<5) (hz:z<64) :
      g.getD (64*x+z+320*0) 0 + g.getD (64*x+z+320*1) 0 +
      g.getD (64*x+z+320*2) 0 + g.getD (64*x+z+320*3) 0 +
      g.getD (64*x+z+320*4) 0 = Lvm.E2V.colLF (gOfF a.toList) x z := by
    simp only [Lvm.E2V.colLF,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    rw [entry _ (by omega),entry _ (by omega),entry _ (by omega),entry _ (by omega),entry _ (by omega)]
    simp only [show ∀ y:Nat,64*x+z+320*y = 64*(x+5*y)+z by intro y; omega]
  apply Array.ext
  · simp [transposedFast,transposed,linearTransposeF_length]
  · intro j hj hk
    have h : j<1600 := by simpa [transposedFast] using hj
    have h1 : 64*((j/64%5+1)%5)+j%64 < 320 := by omega
    have h2 : 64*((j/64%5+4)%5)+(j%64+1)%64 < 320 := by omega
    simp only [transposedFast,transposed,Array.getElem_ofFn,List.getElem_toArray,
      Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,h1,h2,↓reduceDIte,Option.getD_some]
    have hj1 : j < (linearTransposeF a.toList).length := by rw [linearTransposeF_length]; exact h
    have hval : (linearTransposeF a.toList)[j] = thetaTF (gOfF a.toList) j := by
      have t := linearTransposeF_getD a.toList h
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j < (linearTransposeF a.toList).length by rw [linearTransposeF_length]; exact h),Option.getD_some] at t
      exact t
    rw [hval,thetaTF]
    simp only [←Array.getD_eq_getD_getElem?]
    rw [entry _ h,col _ _ (by omega) (by omega),col _ _ (by omega) (by omega)]

def pivotPowers (start:ℕ) (beta:FE2):=Array.ofFn (n:=4) fun i => beta^(start+i.val+1)
def readPivotA (start:ℕ) (eqs powers:Array FE2) (mask:ℕ→FE2) (beta:FE2) (s:ℕ):FE2 :=
  m2B (m2B (if s/512 < 4 then powers.getD (s/512) 0 else beta^(start+s/512+1))
    (eqs.getD (s%512) 0)) (mask (s%512))
def pivotAF (start:ℕ) (p:List FE2) (mask:ℕ→FE2) (beta:FE2):ℕ→FE2 :=
  readPivotA start (eqArrB 9 p) (pivotPowers start beta) mask beta
theorem pivotADec (start:ℕ) (p:List FE2) (mask:ℕ→FE2) (beta:FE2) :
    (fun s => (pivotAF start p mask beta s).toE2) =
      pivotA start (p.map FE2.toE2) (fun j => (mask j).toE2) beta.toE2:=by
  funext s
  simp only [pivotAF,pivotA,readPivotA,pivotPowers]
  split <;> rename_i h <;> simp [h,m2B_mul,← coe_tE,map_mul,map_pow,
    eqArrB_getD (n:=9) p (i:=s%512) (by omega),map_eqAtF]
def readPivotB (start:ℕ) (eqs:Array FE2) (m:List FE2) (s:ℕ) :=
  m2B (m.getD (start+s/512) 0) (eqs.getD (s%512) 0)
def pivotBF (start:ℕ) (p m:List FE2):ℕ→FE2:=readPivotB start (eqArrB 9 p) m
private theorem readPivotATable (start:ℕ) (p:List FE2) (mask:ℕ→FE2) (beta:FE2) :
    readPivotA start (eqArrB 9 p) (pivotPowers start beta) mask beta=pivotAF start p mask beta:=rfl
private theorem readPivotBTable (start:ℕ) (p m:List FE2) :
    readPivotB start (eqArrB 9 p) m=pivotBF start p m:=rfl
theorem pivotBDec (start:ℕ) (p m:List FE2) :
    (fun s => (pivotBF start p m s).toE2) =
      pivotB start (p.map FE2.toE2) (fun j => (m.map FE2.toE2).getD j 0):=by
  funext s
  simp only [pivotBF,readPivotB,pivotB,m2B_mul,toE2_mul',toE2_getD,
    eqArrB_getD (n:=9) p (i:=s%512) (by omega),toE2_eqAtF]
def vecF (f:ℕ→FE2):=(Array.range 1600).map f
theorem vecDec (f:ℕ→FE2):decodeArray (vecF f)=vector (fun j => (f j).toE2):=by
  simp only [decodeArray,vecF,vector,Array.toList_map,Array.toList_range,List.map_map,Function.comp_def]
def crossTablesF (w:Array FE2) (v a b c d:ℕ→FE2):WeightF :=
  let base:=d 1600
  ⟨transposedFast (cycleArray a b w #[]),vecF (fun j =>
    let u:=keccakAlong j 3
    m2B (d u + base) (v u)),vecF (fun j => c (keccakAlong j 4) + m2B base (v j))⟩
theorem crossTablesDec (w:Array FE2) (v a b c d:ℕ→FE2) :
    (crossTablesF w v a b c d).dec=crossWeights (decodeArray w) (fun j => (v j).toE2)
      (fun j => (a j).toE2) (fun j => (b j).toE2) (fun j => (c j).toE2) (fun j => (d j).toE2):=by
  simp [transposedFast_eq,WeightF.dec,crossTablesF,crossWeights,transposedDec,cycleArrayDec,vecDec,crossZ,crossY,
    m2B_mul,toE2_add',toE2_mul',Array.getD_eq_getD_getElem?,toE2_zero']
  exact ⟨rfl,rfl⟩
def cycleTablesF (w:WeightF) (a b c d:ℕ→FE2):WeightF :=
  ⟨transposedFast (cycleArray a b w.forward #[]),cycleArray c d w.backward w.direct,#[]⟩
theorem cycleTablesDec (w:WeightF) (a b c d:ℕ→FE2) :
    (cycleTablesF w a b c d).dec=cycleWeights w.dec (fun j => (a j).toE2) (fun j => (b j).toE2)
      (fun j => (c j).toE2) (fun j => (d j).toE2):=by
  have hz:(fun i => ((#[]:Array FE2).getD i 0).toE2)=fun _ => (0:E2):=by
    funext i; simp [Array.getD_eq_getD_getElem?,toE2_zero']
  simp only [transposedFast_eq,WeightF.dec,cycleTablesF,cycleWeights,transposedDec,cycleArrayDec,hz,readDec]
  rfl
structure BoundaryWord where
  point:List FE2
  weights:WeightF
  value:FE2
def BoundaryWord.dec (b:BoundaryWord):Boundary:=⟨b.point.map FE2.toE2,b.weights.dec,b.value.toE2⟩
def maskedPositionsF (eqs:Array FE2) (mask:ℕ→FE2):Array FE2 :=
  Array.ofFn (n:=512) fun i => m2B (eqs.getD i.val 0) (mask i.val)
def scaledPositionF (start:ℕ) (eqs powers:Array FE2) (beta:FE2) (s:ℕ):FE2 :=
  m2B (if s/512<4 then powers.getD (s/512) 0 else beta^(start+s/512+1)) (eqs.getD (s%512) 0)
private theorem scaledMasked (start:ℕ) (eqs powers:Array FE2) (mask:ℕ→FE2) (beta:FE2) :
    scaledPositionF start (maskedPositionsF eqs mask) powers beta =
      readPivotA start eqs powers mask beta:=by
  funext s
  have h:s%512<512:=Nat.mod_lt _ (by decide)
  simp only [scaledPositionF,maskedPositionsF,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,h,dite_true,
    Option.getD_some,readPivotA,m2B_mul,mul_assoc]
private theorem scaledUnit (start:ℕ) (eqs powers:Array FE2) (beta:FE2) :
    scaledPositionF start eqs powers beta=readPivotA start eqs powers (fun _ => 1) beta:=by
  funext s
  simp only [scaledPositionF,readPivotA,m2B_mul,mul_one]
def columnMoves (a:ZMod 5):Vector (ℕ × ℕ) 5:=Vector.ofFn fun x =>
  (((x.val:ZMod 5)-a).val,((x.val:ZMod 5)+a).val)
def rowMoves (b:ZMod 64):Vector ℕ 64:=Vector.ofFn fun z => ((z.val:ZMod 64)-b).val
def indexedPass (xs:Vector (ℕ × ℕ) 5) (zs:Vector ℕ 64) (t:ColumnTable FE2):ColumnTable FE2 :=
  Array.ofFn (n:=5) fun x =>
    let pair:=xs[x]
    let center:=t.getD x.val #[]
    let left:=t.getD pair.1 #[]
    let right:=t.getD pair.2 #[]
    Array.ofFn (n:=64) fun z => center.getD z.val 0 + left.getD z.val 0 + right.getD zs[z] 0
private theorem indexedPass_eq (a:ZMod 5) (b:ZMod 64) (t:ColumnTable FE2) :
    indexedPass (columnMoves a) (rowMoves b) t=passTable a b t:=by
  have hx (x:Fin 5):x.val % 5=x.val:=Nat.mod_eq_of_lt x.isLt
  have hz (z:Fin 64):z.val % 64=z.val:=Nat.mod_eq_of_lt z.isLt
  simp [hx,hz,indexedPass,passTable,columnTable,columnAt,parityPass,columnMoves,rowMoves,ZMod.val_natCast]
def moves1:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 1,rowMoves 1)
def moves2:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 2,rowMoves 2)
def moves4:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 4,rowMoves 4)
def moves8:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 8,rowMoves 8)
def moves16:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 16,rowMoves 16)
def moves32:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 32,rowMoves 32)
def moves128:Vector (ℕ × ℕ) 5 × Vector ℕ 64:=(columnMoves 128,rowMoves 128)
def reflectX:Vector ℕ 5:=Vector.ofFn fun x => (-((x.val:ℕ):ZMod 5)).val
def reflectZ:Vector ℕ 64:=Vector.ofFn fun z => (-((z.val:ℕ):ZMod 64)).val
def reflectTable (t:ColumnTable FE2):ColumnTable FE2 :=
  Array.ofFn (n:=5) fun x =>
    let col:=t.getD reflectX[x] #[]
    Array.ofFn (n:=64) fun z => col.getD reflectZ[z] 0
private theorem reflectTable_eq (t:ColumnTable FE2) :
    reflectTable t=columnTable (reflectColumns (columnAt t)):=by
  simp [reflectTable,reflectX,reflectZ,columnTable,reflectColumns,columnAt]
def addTables (a b:ColumnTable FE2):ColumnTable FE2 :=
  Array.ofFn (n:=5) fun x =>
    let p:=a.getD x.val #[]
    let q:=b.getD x.val #[]
    Array.ofFn (n:=64) fun z => p.getD z.val 0 + q.getD z.val 0
private theorem addTables_eq (a b:ColumnTable FE2) :
    addTables a b=columnTable (columnAt a + columnAt b):=by
  have hx (x:Fin 5):x.val % 5=x.val:=Nat.mod_eq_of_lt x.isLt
  have hz (z:Fin 64):z.val % 64=z.val:=Nat.mod_eq_of_lt z.isLt
  simp [hx,hz,addTables,columnTable,columnAt,ZMod.val_natCast]
def indexedRecover (t:ColumnTable FE2):ColumnTable FE2 :=
  let step:=fun (m:Vector (ℕ × ℕ) 5 × Vector ℕ 64) => indexedPass m.1 m.2
  let q:=step moves128 (step moves32 (step moves16 (step moves8 (step moves4
    (step moves2 (step moves1 (reflectTable t)))))))
  reflectTable q
private theorem indexedRecover_eq (t:ColumnTable FE2):indexedRecover t=recoveredTable t:=by
  simp only [indexedRecover,moves1,moves2,moves4,moves8,moves16,moves32,moves128,
    indexedPass_eq,reflectTable_eq,recoveredTable]
def inverseSlots:=Array.ofFn (n:=1600) fun j =>
  let p:=rhoPiSrc j.val
  let x:ZMod 5:=(p/64:ℕ)
  let y:Fin 5:=⟨p/320%5,Nat.mod_lt _ (by decide)⟩
  let z:ZMod 64:=p
  (gridPos x y z,x.val,z.val)
def fiveParities (w:Array FE2):ColumnTable FE2 :=
  Array.ofFn (n:=5) fun x => Array.ofFn (n:=64) fun z =>
    let pos:=fun y:ℕ => w.getD (64*(x.val + 5*y)+z.val) 0
    pos 0 + (pos 1 + (pos 2 + (pos 3 + pos 4)))
private theorem fiveParities_eq (w:Array FE2) :
    fiveParities w=columnTable (colParities (asGrid fun j => w.getD j 0)):=by
  have hx (x:Fin 5):x.val % 5=x.val:=Nat.mod_eq_of_lt x.isLt
  have hz (z:Fin 64):z.val % 64=z.val:=Nat.mod_eq_of_lt z.isLt
  simp [hx,hz,fiveParities,columnTable,colParities,asGrid,gridPos,Fin.sum_univ_succ,ZMod.val_natCast]
def fastInverseWeights (w:Array FE2):Array FE2 :=
  let c:=fiveParities w
  let d:=addTables (indexedRecover c) c
  inverseSlots.map fun p => w.getD p.1 0 + (d.getD p.2.1 #[]).getD p.2.2 0
private theorem fastInverseWeights_eq (w:Array FE2):fastInverseWeights w=inverseWeightsArray w:=by
  simp only [fastInverseWeights,addTables_eq,fiveParities_eq,indexedRecover_eq,inverseWeightsArray]
  apply Array.ext
  · simp [inverseSlots]
  · intro j h h'
    have hj:j < 1600:=by simpa [inverseSlots] using h
    simp [inverseSlots,hj,flatGrid,mixColumns,asGrid,columnAt]
def crossExitF (wf wb:Array FE2) (mask:ℕ→FE2) (out:PositionF):BoundaryWord :=
  let v:=fastInverseWeights wb
  let eqs:=eqArrB 9 out.positions
  let masked:=maskedPositionsF eqs mask
  let a:=scaledPositionF 0 masked (pivotPowers 0 out.tail.beta) out.tail.beta
  let b:=readPivotB 0 eqs out.tail.sent
  let c:=scaledPositionF 2 masked (pivotPowers 2 out.tail.beta) out.tail.beta
  let d:=readPivotB 2 eqs out.tail.sent
  ⟨out.point,crossTablesF wf (v.getD · 0) a b c d,out.tail.value + (a 960 + c 1600)⟩
theorem inverseRead (w:Array FE2) (j:ℕ) :
    ((inverseWeightsArray w).getD j 0).toE2 =
      (inverseRoundWeights (fun j => (decodeArray w).getD j 0)).getD j 0:=by
  rw [readDec,decodeArray,← coe_tE,inverseWeightsArray_map]
  simp only [coe_tE,readDec]
theorem crossExitDec (wf wb:Array FE2) (mask:ℕ→FE2) (out:PositionF) :
    (crossExitF wf wb mask out).dec =
      crossBoundary (decodeArray wf) (decodeArray wb) (fun j => (mask j).toE2) out.dec:=by
  unfold crossExitF BoundaryWord.dec crossBoundary
  dsimp only
  simp only [fastInverseWeights_eq,scaledMasked,readPivotATable,readPivotBTable]
  simp only [PositionF.dec,PivotF.dec,crossTablesDec,inverseRead,pivotADec,pivotBDec,toE2_add']
  rw [show ∀ n j,(pivotAF n out.positions mask out.tail.beta j).toE2 =
    pivotA n (out.positions.map FE2.toE2) (fun j => (mask j).toE2) out.tail.beta.toE2 j from
    fun n j => congrFun (pivotADec n _ _ _) j]
  rw [show (pivotAF 2 out.positions mask out.tail.beta 1600).toE2=_ from
    congrFun (pivotADec 2 _ _ _) 1600]
def cycleExitF (last:Bool) (w:WeightF) (out:PositionF):BoundaryWord :=
  let eqs:=eqArrB 9 out.positions
  let a:=scaledPositionF 0 eqs (pivotPowers 0 out.tail.beta) out.tail.beta
  let b:=readPivotB 0 eqs out.tail.sent
  let c:=scaledPositionF 2 eqs (pivotPowers 2 out.tail.beta) out.tail.beta
  let d:=readPivotB 2 eqs out.tail.sent
  let nw:=cycleTablesF w a b c d
  ⟨out.point,nw,(out.tail.value + (a 960 + c 960)) + iotaF out.point nw.backward (if last then 5 else 4)⟩
private theorem finalIotaDec (p:List FE2) (w:WeightF) (last:Bool) :
    (iotaF p w.backward (if last then 5 else 4)).toE2 =
      segmentIota (p.map FE2.toE2) w.dec.backward (if last then 5 else 4) :=
  iotaDec p w.backward _
theorem cycleExitDec (last:Bool) (w:WeightF) (out:PositionF) :
    (cycleExitF last w out).dec=cycleBoundary last w.dec out.dec:=by
  unfold cycleExitF BoundaryWord.dec cycleBoundary
  dsimp only
  simp only [scaledUnit,readPivotATable,readPivotBTable]
  simp only [PositionF.dec,PivotF.dec,toE2_add',finalIotaDec,cycleTablesDec,
    pivotADec,pivotBDec,congrFun (pivotADec 0 out.positions (fun _ => 1) out.tail.beta) 960,
    congrFun (pivotADec 2 out.positions (fun _ => 1) out.tail.beta) 960,toE2_one']
def inverseFactors (p:List FE2):List (FE2 × FE2) :=
  p.map fun r => ((1+r)⁻¹,r⁻¹)
def inverseAt:List (FE2 × FE2)→ℕ→FE2
  | [],_ => 1
  | (a,b) :: rs,i => m2B (if i%2=1 then b else a) (inverseAt rs (i/2))
theorem inverseAt_eq (p:List FE2) (i:ℕ) :
    inverseAt (inverseFactors p) i=(Lvm.E2V.eqAtF p i)⁻¹:=by
  induction p generalizing i with
  | nil => simp [inverseFactors,inverseAt,Lvm.E2V.eqAtF]
  | cons r rs ih =>
    change m2B (if i%2=1 then r⁻¹ else (1+r)⁻¹)
        (inverseAt (inverseFactors rs) (i/2))=_
    rw [m2B_mul,ih,Lvm.E2V.eqAtF,mul_inv_rev]
    split <;> apply mul_comm
-- The first six mask coordinates are fixed. The other three
-- determine one factor for each block of 64 lanes.
private def fixedInv :=
  let factors := inverseFactors rhoPowFE2
  Array.ofFn (n:=64) fun i => inverseAt factors i.val

private def inverseMask (s:StartF) :=
  let factors := inverseFactors (s.lane.drop 2)
  let tail := Array.ofFn (n:=8) fun j => inverseAt factors j.val
  Array.ofFn (n:=512) fun j =>
    m2B (fixedInv.getD (j.val%64) 0) (tail.getD (j.val/64) 0)

private theorem inverseMask_eq (s:StartF) (j:Nat) (hj:j<512) :
    (inverseMask s).getD j 0 = (eqAtF s.mask j)⁻¹ := by
  have h : rhoPowFE2.length=6 := rfl
  have h1 : j%64 < 64 := by omega
  have h2 : j/64 < 8 := by omega
  simp only [inverseMask,fixedInv,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    hj,h1,h2,↓reduceDIte,Option.getD_some,m2B_mul,inverseAt_eq,StartF.mask,
    eqAtF_append,h,show 2^6=64 from rfl,mul_inv_rev]
  have hw := eqAtF_mod rhoPowFE2 j
  rw [h,show 2^6=64 from rfl] at hw
  rw [←hw,mul_comm]

def firstExitF (s:StartF) (p:FirstF):BoundaryWord :=
  let inv:=inverseMask s
  let w:=s.weights
  crossExitF w w (fun j =>
    if j<512 then inv.getD j 0 else (eqAtFB s.mask j)⁻¹) p.toPositionF
theorem firstExitDec (s:StartF) (p:FirstF) :
    (firstExitF s p).dec=firstBoundary s.dec p.dec:=by
  unfold firstExitF firstBoundary
  rw [crossExitDec,startWeights]
  congr 1
  funext j
  split_ifs with h
  · rw [inverseMask_eq s j h,FE2.toE2_inv,toE2_eqAtF,startMask]
  · rw [eqAtFB_eq,FE2.toE2_inv,toE2_eqAtF,startMask]
end Lvm6.KBB.Four.Fast
end

-- FourCheckpointReflection.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset
def expectedValue {n:ℕ} (p:PivotOut) (a b:Fin n→E2):E2 :=
  (∑ i,values p.sent i * b i) + ∑ i,a i * p.beta^(i.val+1)
theorem firstReflect (s:Start) (o:FirstOut) (q:Stack) (rider:E2)
    (carry:o.tail.carry=rider) (host:(firstBoundary s o).CrossHolds false 3 (logicalStack q)) :
    PivotHolds o.tail (posA s q o.point o.positions) (posB s q o.point o.positions) rider:=by
  let v:=expectedValue o.tail (posA s q o.point o.positions) (posB s q o.point o.positions)
  let reval:FirstOut:={o with tail:={o.tail with value:=v}}
  have truth:PivotHolds reval.tail (posA s q reval.point reval.positions)
      (posB s q reval.point reval.positions) rider:=⟨carry,rfl⟩
  have known:=(firstBoundaryHolds s reval q rider truth).2
  dsimp only [Boundary.CrossHolds,firstBoundary,crossBoundary,reval] at host known
  exact ⟨carry,add_right_cancel (host.trans known.symm)⟩
def PositionExit.expected {n:ℕ} (out:PositionExit) (a b:List E2→Fin n→ℕ→E2):E2 :=
  expectedValue out.tail (fun i ↦ aMle (a out.point i) 0 out.positions)
    (fun i ↦ aMle (b out.point i) 0 out.positions)
def PositionExit.revalue (out:PositionExit) (v:E2):PositionExit :=
  {out with tail:={out.tail with value:=v}}
private theorem from_expected {n:ℕ} (out:PositionExit) (a b:List E2→Fin n→ℕ→E2)
    (h:out.tail.value=out.expected a b) : out.Holds a b:=h
private theorem same_expected {n:ℕ} (out:PositionExit) (a b:List E2→Fin n→ℕ→E2) (v:E2) :
    out.expected a b = (out.revalue v).expected a b := by
  unfold PositionExit.expected expectedValue
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl (fun _ _ ↦ rfl)
  · exact Finset.sum_congr rfl (fun _ _ ↦ rfl)
theorem PositionExit.revalue_holds {n:ℕ} (out:PositionExit) (a b:List E2→Fin n→ℕ→E2) :
    (out.revalue (out.expected a b)).Holds a b:=
  from_expected _ a b (same_expected out a b _)
private theorem cycleRecover (last:Bool) (col:Stack) (off:ℕ) (w:Weights) (out:PositionExit)
    (host:(cycleBoundary last w out).CycleHolds last off col)
    (v:E2) (known:(cycleBoundary last w (out.revalue v)).CycleHolds last off col) :
    out.tail.value=v:=by
  dsimp only [Boundary.CycleHolds,cycleBoundary,PositionExit.revalue] at host known
  exact add_right_cancel (add_right_cancel (host.trans known.symm))
theorem cycleReflect (last:Bool) (col:Stack) (off:ℕ) (w:Weights) (out:PositionExit)
    (hp:out.point.length=16) (host:(cycleBoundary last w out).CycleHolds last off col) :
    out.Holds (cycleTablesA last col off) (cycleTablesB last col w off):=by
  let a:=cycleTablesA last col off
  let b:=cycleTablesB last col w off
  let o:=out.revalue (out.expected a b)
  have known:=cycleBoundaryHolds last col off w o hp (out.revalue_holds a b)
  exact from_expected out a b <| cycleRecover last col off w out host _ known
private theorem crossRecover (col:Stack) (w:Weights) (out:PositionExit)
    (host:(crossBoundary w.forward w.backward (fun _ ↦ 1) out).CrossHolds true 1 col)
    (v:E2) (known:(crossBoundary w.forward w.backward (fun _ ↦ 1) (out.revalue v)).CrossHolds true 1 col) :
    out.tail.value=v:=by
  dsimp only [Boundary.CrossHolds,crossBoundary,PositionExit.revalue] at host known
  exact add_right_cancel (host.trans known.symm)
theorem crossReflect (col:Stack) (w:Weights) (out:PositionExit)
    (host:(crossBoundary w.forward w.backward (fun _ ↦ 1) out).CrossHolds true 1 col) :
    out.Holds (crossTablesA col) (crossTablesB col w):=by
  let a:=crossTablesA col
  let b:=crossTablesB col w
  let o:=out.revalue (out.expected a b)
  have known:=crossBoundaryHolds col w o (out.revalue_holds a b)
  exact from_expected out a b <| crossRecover col w out host _ known
theorem cycleInitialReflect (x:Boundary) {last:Bool} {off:ℕ} {col:Stack}
    (hp:x.point.length=16) (ho:off < 6)
    (h:x.value + segmentIota x.point x.weights.forward off=cycleHost last col x.weights x.point off []) :
    x.CrossHolds last (off+1) col:=by
  have eq:=cycleStart last col x.weights x.point hp off ho
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at eq
  exact eq
theorem crossInitialReflect (x:Boundary) {col:Stack} (hp:x.point.length=16)
    (h:x.value + segmentIota x.point x.weights.forward 1=crossHost col x.weights x.point []) :
    x.CycleHolds false 2 col:=by
  have eq:=crossStart col x.weights x.point hp
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at eq
  exact eq
end Lvm6.KBB.Four
end

-- FourCheckpointCore.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.SPB
open Lvm.ASM (εS)
open scoped ENNReal
abbrev CoreOut:=Boundary × RideOut × AccOut
def layers (phi:List E2→E2) (s:Start) (ya yb:E2):VerifierProgram CoreOut:=do
  let a ← firstLayer s ya yb
  let one:=firstBoundary s a
  let b ← secondLayer phi a.point (one.value + segmentIota a.point one.weights.forward 2)
    a.tail.carry a.scale a.lam (a.point ++ a.positions)
  let two:=cycleBoundary false one.weights b.1
  let c ← thirdLayer b.1.point (two.value + segmentIota b.1.point two.weights.forward 1)
    b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1
  let three:=crossBoundary two.weights.forward two.weights.backward (fun _ ↦ 1) c.1
  let d ← lastLayer c.1.point (three.value + segmentIota c.1.point three.weights.forward 0)
    c.2.2.1 (c.2.2.2.1*b.2.2.2.1) c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2
  pure (cycleBoundary true three.weights d.claim,
    ⟨b.2.1.1,b.2.1.2.1,(b.2.1.2.2 ++ c.2.1) ++ d.wirePoint,d.wireValue⟩,
    ⟨a.lam,(s.point ++ s.mask) ++ a.point,b.2.2.2.2.2.2,d.leafPoint,d.leafValue⟩)
def CoreShape (o:CoreOut):Prop :=
  o.1.point.length=16∧o.2.1.xpt.length=21∧o.2.1.ry.length=21 ∧
  o.2.2.pt.length=43∧o.2.2.hosts.length=41∧o.2.2.zs.length=7∧ne01 o.2.2.hosts
variable {β:Type} [Finite β] {C:List Ev→Set β}
open Classical in
noncomputable def layersSpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (rd:Rider β) (ar:E2→AccRider β) (phi:List E2→E2) (SA SB:β→E2)
    (hlam : ∀ l,(ar l).lam=l) (hphi : ∀ l,(ar l).phi=phi)
    (hstart : ∀ l q,(ar l).P q [] []=SA q + l * SB q)
    (s:Start) (hs:s.Shape) (stk:β→Stack) (ya yb:E2) :
    Spec (layers phi s ya yb)
      (Doomed C (fun q ↦ s.holds (stk q)∧ZeroOnF (rd.δ q) [] 21∧ya=SA q∧yb=SB q∧R q))
      (fun o hist ↦ CoreShape o∧Doomed C (fun q ↦ o.1.CycleHolds true 0 (logicalStack (stk q)) ∧
        Six.riderClaims rd ar q o.2.1 o.2.2∧R q) hist) εS 0 0:=by
  let col:=fun q ↦ logicalStack (stk q)
  unfold layers
  refine (firstLayerSpec hst hcard R rd ar SA SB hstart s hs stk ya yb).bind' fun a ↦ ?_
  by_cases ha:a.point.length=16∧a.positions.length=9∧a.tail.sent.length=6
  swap
  · exact Spec.dead.mono (fun _ h ↦ ha ⟨h.1,h.2.1,h.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let one:=firstBoundary s a
  let old:=s.point ++ s.mask
  let pt25:=a.point ++ a.positions
  have hold:old.length=25:=by simp [old,hs.2.2.2.1,hs.2.2.2.2.1]
  have h25:pt25.length=25:=by simp [pt25,ha.1,ha.2.1]
  have step1:=secondLayerSpec (T:=0) hst hcard R rd (ar a.lam) a.point ha.1
    (one.value + segmentIota a.point one.weights.forward 2)
    (fun q ↦ cycleHost false (col q) one.weights a.point 2)
    (fun q ↦ cycleTablesA false (col q) 2) (fun q ↦ cycleTablesB false (col q) one.weights 2)
    (cycleFamily false col one.weights a.point ha.1 2)
    (fun q p hp ↦ cycleBridge false (col q) one.weights a.point p 2 ha.1 hp)
    old pt25 hold h25 a.tail.carry a.scale errG_c1
  rw [hphi,hlam] at step1
  refine (step1.mono (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨h,hz,hk,hr⟩ ↦
    ⟨firstReflect s a (stk q) _ (by simpa only [old,pt25,List.map_append] using hk)
      (cycleInitialReflect one ha.1 (by decide:2 < 6) h),hz,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
  by_cases hb:ne01 a.point∧b.1.point.length=16∧b.2.1.1.length=21 ∧
      b.2.1.2.2.length=4∧b.2.2.2.2.2.1.length=5∧b.2.2.2.2.2.2.length=43
  swap
  · exact Spec.dead.mono (fun _ h ↦ hb ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let two:=cycleBoundary false one.weights b.1
  let hosts:=old ++ a.point
  have hh:hosts.length=41:=by simp [hosts,hold,ha.1]
  have hn:ne01 hosts:=ne01_append.mpr ⟨ne01_append.mpr ⟨hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩,hb.1⟩
  let leaf:=fun q ↦ (ar a.lam).leaf q (hosts.map some ++ [none,none]) b.2.2.2.2.2.2
  refine ((thirdLayerSpec (T:=0) hst hcard R b.1.point hb.2.1
    (two.value + segmentIota b.1.point two.weights.forward 1)
    (fun q ↦ crossHost (col q) two.weights b.1.point) (fun q ↦ crossTablesA (col q))
    (fun q ↦ crossTablesB (col q) two.weights) (crossFamily col two.weights b.1.point hb.2.1)
    (fun q p hp ↦ crossBridge (col q) two.weights b.1.point p hb.2.1 hp)
    rd b.2.1.2.1 b.2.1.1 b.2.1.2.2 hb.2.2.2.1 leaf b.2.2.2.2.2.1 hb.2.2.2.2.1
    b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 (pivot_budget (by decide))).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2.2.2 fun q ⟨h,hk,hr⟩ ↦
      ⟨cycleReflect false (col q) 2 one.weights b.1 hb.2.1 (crossInitialReflect two hb.2.1 h),hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
  by_cases hc:c.1.point.length=16∧c.2.1.length=9∧c.2.2.2.2.2.1.length=6∧c.2.2.2.2.2.2.length=4
  swap
  · exact Spec.dead.mono (fun _ h ↦ hc ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let three:=crossBoundary two.weights.forward two.weights.backward (fun _ ↦ 1) c.1
  let y13:=b.2.1.2.2 ++ c.2.1
  have h13:y13.length=13:=by simp [y13,hb.2.2.2.1,hc.2.1]
  refine ((lastLayerSpec (T:=0) hst hcard R c.1.point hc.1
    (three.value + segmentIota c.1.point three.weights.forward 0)
    (fun q ↦ cycleHost true (col q) three.weights c.1.point 0)
    (fun q ↦ cycleTablesA true (col q) 0) (fun q ↦ cycleTablesB true (col q) three.weights 0)
    (cycleFamily true col three.weights c.1.point hc.1 0)
    (fun q p hp ↦ cycleBridge true (col q) three.weights c.1.point p 0 hc.1 hp)
    rd b.2.1.2.1 b.2.1.1 y13 h13 leaf c.2.2.2.2.2.1 c.2.2.2.2.2.2 hc.2.2.1 hc.2.2.2
    c.2.2.1 (c.2.2.2.1*b.2.2.2.1) c.2.2.2.2.1 (pivot_budget (by decide))).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2 fun q ⟨h,hk,hr⟩ ↦
      ⟨crossReflect (col q) two.weights c.1 (cycleInitialReflect three hc.1 (by decide:0 < 6) h),hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun d ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨⟨hd.1,hb.2.2.1,by change (y13 ++ d.wirePoint).length=21; simp [h13,hd.2.2.2.1],
       hb.2.2.2.2.2,hh,hd.2.2.2.2.1,hn⟩,
      Doomed.mono hd.2.2.2.2.2.2 fun q ⟨h,hw,hr⟩ ↦
        ⟨⟨hd.2.2.2.2.2.1,cycleReflect true (col q) 0 three.weights d.claim hd.1 h⟩,hw.1,hw.2,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
end Lvm6.KBB.Four
end

-- FourCheckpointSponge.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.SPB Lvm6.KsH
open Lvm.ASM (εS)
open scoped ENNReal
def caller (phi:List E2→E2) (ya yb:E2):VerifierProgram CoreOut :=
  starter >>= fun s ↦ layers phi s ya yb
def sponge (Ti:TInst6) (ya yb:E2):VerifierProgram (CoreOut × List E2):=do
  let o ← caller (phiAcc Ti) ya yb
  let k ← ksLinkProgB 12
  pure (o,k)
def spongeGood (q:Stack):Prop :=
  let c:=logicalStack q
  Lvm.KG.OutRel 13 25 c (yOfB c)∧LinkRelB c
variable {β:Type} [Finite β] {C:List Ev→Set β}
open Classical in
noncomputable def callerSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (rd:Rider β) (ar:E2→AccRider β) (phi:List E2→E2) (SA SB:β→E2)
    (hlam : ∀ l,(ar l).lam=l) (hphi : ∀ l,(ar l).phi=phi)
    (hstart : ∀ l q,(ar l).P q [] []=SA q + l * SB q)
    (stk:β→Stack) (ya yb:E2) :
    Spec (caller phi ya yb)
      (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (logicalStack (stk q)) (yOfB (logicalStack (stk q))) ∧
        ZeroOnF (rd.δ q) [] 21∧ya=SA q∧yb=SB q∧R q))
      (fun o hist ↦ CoreShape o∧Doomed C (fun q ↦ o.1.CycleHolds true 0 (logicalStack (stk q)) ∧
        Six.riderClaims rd ar q o.2.1 o.2.2∧R q) hist) εS 0 0:=by
  let side:=fun q ↦ ZeroOnF (rd.δ q) [] 21∧ya=SA q∧yb=SB q∧R q
  unfold caller
  refine (starterSpec hst hcard side stk).bind' fun s ↦ ?_
  by_cases hs:s.Shape
  · exact (layersSpec hst hcard R rd ar phi SA SB hlam hphi hstart s hs stk ya yb).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ hs h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
open Classical in
noncomputable def spongeSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Ti:TInst6) (rd:Rider β) (stk:β→Stack) (ya yb:E2) :
    Spec (sponge Ti ya yb)
      (Doomed C (fun q ↦ spongeGood (stk q)∧ZeroOnF (rd.δ q) [] 21 ∧
        ya=Six.accValue Ti 0 (stk q)∧yb=Six.accValue Ti 1 (stk q)∧R q))
      (fun o hist ↦ CoreShape o.1∧o.2.length=18∧Doomed C (fun q ↦
        o.1.1.CycleHolds true 0 (logicalStack (stk q))∧(cLinkB o.2).Holds 22 (logicalStack (stk q)) ∧
        (leafClaimB o.1.2.2).Holds 22 (stk q)∧o.1.2.1.wfin=rd.W q o.1.2.1.γ o.1.2.1.xpt o.1.2.1.ry∧R q) hist)
      εS 0 0:=by
  let st:=fun q ↦ logicalStack (stk q)
  let pts:=fun q ↦ (accPtOf 0 (stk q),accPtOf 1 (stk q))
  let ar:=accRiderB Ti pts
  unfold sponge
  refine ((callerSpec hst hcard (fun q ↦ LinkRelB (st q)∧R q) rd ar (phiAcc Ti)
    (fun q ↦ Six.accValue Ti 0 (stk q)) (fun q ↦ Six.accValue Ti 1 (stk q))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun l q ↦ accRiderB_start Ti pts l q (accPtOf_length ..) (accPtOf_length ..))
    stk ya yb).mono (fun _ hd ↦ Doomed.mono hd fun _ ⟨ho,hz,ha,hb,hl,hr⟩ ↦ ⟨⟨ho,hl⟩,hz,ha,hb,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
  by_cases hs:CoreShape o
  swap
  · exact Spec.dead.mono (fun _ h ↦ hs h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let side:=fun q ↦ o.1.CycleHolds true 0 (st q)∧Six.riderClaims rd ar q o.2.1 o.2.2∧R q
  refine (((ksLinkSpecB hst hcard 12 10 (by decide) contRowsB contRowsB_bounds st
    (fun q x l ↦ yOfB (st q) l x) (fun q ↦ mOfB (st q)) (fun q ↦ xOfB (st q)) side).some).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun _ ⟨hl,he,ht,hr⟩ ↦ ⟨he,ht,hl,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun k ↦ ?_
  refine (Spec.ret _).mono (fun _ hd ↦ ⟨hs,hd.1,Doomed.mono hd.2 fun q ⟨he,hl,ha,hw,hr⟩ ↦
    ⟨linkSum_of_holds (by simp [hd.1]) hl,he,⟨hw,?_⟩,hr⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  rw [Tree.mle_seven _ hs.2.2.2.2.2.1]
  exact (leafClaimB_holds Ti stk o.2.2 q).mpr ha
end Lvm6.KBB.Four
end
