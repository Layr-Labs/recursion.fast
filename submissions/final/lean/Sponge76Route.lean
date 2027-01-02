import Sponge76
import OpeningLog76
import OpeningTrace76Front
section
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
theorem cache_eq (n : Nat) (f : Nat → FE2) : (cache n f).read = f := by
  funext i
  simp only [cache]
  split <;> simp [Array.getElem_ofFn]
theorem highPages_eq (f : Nat → FE2) : (highPages f).read = f := by
  funext j
  simp only [highPages]
  split
  · simp only [Array.getElem_ofFn,show 1250+(j-1250)=j by omega]
  · rfl
theorem highTable_eq (col top : Nat → FE2) (poly : Array FE2) (j : Nat) :
    (highTable col top poly).read j =
      m2B (col (j/194)) (m2B (top (j%2)) (poly.getD (j%194/2) 0)) := by
  simp only [highTable,fillHigh,highPages_eq,cache_eq,m2B_mul]
  rw [show (2*(j/194)+j%2)/2=j/194 by omega,show (2*(j/194)+j%2)%2=j%2 by omega,mul_assoc]
theorem table_eq (p : List FE2) : (table p).read = eqAtFB p := by
  funext i
  rw [table]
  split
  · dsimp only
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
      eqAtFB_eq,← eqAtF_mod]
  · rfl
section
open Finset
theorem tableTotal (p : List FE2) :
    ∑ i ∈ range (2 ^ p.length), eqAtF p i = 1 := by
  simpa only [← List.sum_toFinset (eqAtF p) List.nodup_range,List.toFinset_range] using eqSum_one p
theorem upperPadding_eq (x : List FE2) :
    upperPadding x = tailWeight (table (x.take 8)).read (table (x.drop 8)).read := by
  unfold upperPadding
  dsimp only
  split
  · rename_i h
    generalize x.take 8 = p at *
    have hl : (p.take 7).length = 7 := by simp [h]
    have full : ∑ i ∈ range 256, eqAtF p i = 1 := by
      simpa only [h,show 2^8=(256:Nat) by decide] using tableTotal p
    have half : ∑ i ∈ range 128, eqAtF p i = eqAtF (p.drop 7) 0 := by
      have hh : ∑ i ∈ range 128, eqAtF (p.take 7) i = 1 := by
        simpa only [hl,show 2^7=(128:Nat) by decide] using tableTotal (p.take 7)
      calc
        _ = ∑ i ∈ range 128, eqAtF (p.take 7) i * eqAtF (p.drop 7) 0 := by
          refine sum_congr rfl fun i hi => ?_
          have e := eqAtF_append (p.take 7) (p.drop 7) i
          rw [List.take_append_drop,hl,Nat.div_eq_of_lt (by exact mem_range.mp hi)] at e
          exact e
        _ = _ := by rw [← sum_mul,hh,one_mul]
    simp only [tailWeight,table_eq,sumRangeFE2_eq,eqAtFB_eq,full,half,m2B_mul,mul_one]
  · rfl
theorem upperLayer_eq (v : View) (x : List FE2) (c : LaneRow) :
    layer v (upperRow x c) true = layer v (row x c) true := by
  simp only [layer_spec,laneSum,laneState,stateWeightsBuilt,fillStateWeights,
    upperRow,row,upperPadding_eq,↓reduceIte]
theorem upperPart_eq (v : View) (r : Result) (k : Nat) :
    part v ((endpointsWith upperRow r).read k) = part v ((endpoints r).read k) := by
  simp only [part,endpoints,endpointsWith,Array.getElem_ofFn,upperLayer_eq]
end
theorem state_route (l r : Nat) (hl : l < 150) (hr : r < 2560) :
    Bridge.route ((2560*l+r)/2) = some (Bridge.slot ((2560*l+r)/2)) := by
  simp [Bridge.route,Bridge.rank,show (2560*l+r)/2 < 192000 by omega]
theorem stream_route (l r : Nat) (hl : l < 17) (h : 17*r+l < 34643) :
    Bridge.route ((950272+17*r+l)/2) = some (Bridge.slot ((538602+17*r+l)/2)) := by
  unfold Bridge.route Bridge.rank
  split_ifs <;> try omega
  simp only [Option.map_some,Option.some.injEq]
  apply congrArg Bridge.slot
  omega
theorem input_route (l r : Nat) (hl : l < 17) (hr : r < 449) :
    Bridge.route ((1015868+512*l+r)/2) = some (Bridge.slot ((573842+450*l+r)/2)) := by
  have div : ((1015868+512*l+r)/2-507934)/256 = l := by omega
  have rem : ((1015868+512*l+r)/2-507934)%256 = r/2 := by omega
  simp only [Bridge.route,Bridge.rank,div,rem]
  split_ifs <;> try omega
  simp only [Option.map_some,Option.some.injEq]
  apply congrArg Bridge.slot
  omega
theorem slot_parts (n : Nat) (h : n < 2*live) :
    Bridge.slot (n/2)%16 = n/256/194 ∧ Bridge.slot (n/2)/16%128 = n/2%128 ∧
    Bridge.slot (n/2)/2048%2 = n/256%2 ∧ Bridge.slot (n/2)/4096 = n/256%194/2 := by
  unfold live at h
  unfold Bridge.slot height at *
  have d : 16*(n/2%24832)+n/2/24832 = n/2/24832 + 16*(n/2%24832) := by omega
  have le : n/2/24832 < 16 := by omega
  rw [d,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt le]
  have dv : (n/2/24832 + 16*(n/2%24832))/16 = n/2%24832 := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16),Nat.div_eq_of_lt le,Nat.zero_add]
  rw [show (2048:Nat)=16*128 by decide,show (4096:Nat)=16*256 by decide,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,dv]
  rw [show (24832:Nat)=128*194 by decide, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
  simp only [Nat.div_div_eq_div_mul]
  refine ⟨trivial,trivial,Nat.mod_mul_right_mod _ 2 97,?_⟩
  rw [show (256:Nat)=128*2 by decide, ← Nat.div_div_eq_div_mul (n/2%(128*194)) 128 2, Nat.mod_mul_right_div_self]
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 128]
def limb (v : View) (n b : Nat) :=
  (if b = 0 then v.d0 else v.d1) * (v.low n * v.high (n/256))
theorem low_periodic (eq : Equation) (t n : Nat) (len : eq.alphas.size = 12) :
    (make eq t).low n = (make eq t).low (n%256) := by
  simp only [make,table_eq,eqAtFB_eq]
  refine (eqAtF_mod _ n).trans ?_
  rw [show (FaceTwist.applyTwist t dualCoordinates.2.1 ::
    ((eq.alphas.toList.map (FaceTwist.applyTwist t)).drop 4).take 7).length = 8 by
      simp [len]]
  rfl
theorem split_kernel (ws : List FE2) (len : ws.length = 12) (n : Nat) (h : n < 2*live) :
    eqAtFB ws (Bridge.slot (n/2)) =
      eqAtFB (ws.take 4) (n/256/194) *
        (eqAtFB ((ws.drop 4).take 7) (n/2) * eqAtFB (ws.drop 11) (n/256%2)) := by
  obtain ⟨col,digit,top,_⟩ := slot_parts n h
  have mod_eq (p : List FE2) (x y : Nat) (he : x%2^p.length = y%2^p.length) :
      eqAtF p x = eqAtF p y := by rw [eqAtF_mod p x,he,← eqAtF_mod]
  have hw : (ws.take 4).length = 4 := by simp [len]
  have hd : ((ws.drop 4).take 7).length = 7 := by simp [len]
  have ht : (ws.drop 11).length = 1 := by simp [len]
  have s := eqAtF_append (ws.take 4) (ws.drop 4) (Bridge.slot (n/2))
  rw [List.take_append_drop,hw] at s
  have r := eqAtF_append ((ws.drop 4).take 7) ((ws.drop 4).drop 7) (Bridge.slot (n/2)/16)
  rw [List.take_append_drop,hd,List.drop_drop] at r
  simp only [eqAtFB_eq]
  rw [s,show 2^4 = (16:Nat) by decide,r]
  rw [mod_eq (ws.take 4) (Bridge.slot (n/2)) (n/256/194) (by rw [hw]; omega),
    mod_eq ((ws.drop 4).take 7) (Bridge.slot (n/2)/16) (n/2) (by rw [hd]; omega),
    mod_eq (ws.drop 11) (Bridge.slot (n/2)/16/2^7) (n/256%2) (by rw [ht,Nat.div_div_eq_div_mul]; norm_num; rw [top])]
theorem limb_eq (eq : Equation) (t n b : Nat)
    (len : eq.alphas.size = 12) (h : n < 2*live) (hb : b < 2) :
    limb (make eq t) n b =
      eqAtFB ([dualCoordinates.1,dualCoordinates.2.1].map (twist t)) (2*n+b) *
      (eqAtFB (eq.alphas.toList.map (twist t)) (Bridge.slot (n/2)) *
        (eq.poly.map (twist t)).getD (Bridge.slot (n/2)/4096) 0) := by
  have hl : (eq.alphas.toList.map (twist t)).length = 12 := by simp [len]
  obtain ⟨_,_,_,band⟩ := slot_parts n h
  simp only [limb,make,highTable_eq,table_eq,FaceTwist.applyTwist_eq,m2B_mul,
    split_kernel _ hl n h,band,List.map_cons,List.map_nil,eqAtFB_eq,eqAtF_succ,
    show (2*n+b)/2 = n by omega,eqAtF_nil,mul_one]
  have br : (2*n+b)%2=b := by omega
  rw [br]
  interval_cases b <;> simp only [Nat.zero_ne_one,↓reduceIte,Nat.one_ne_zero] <;> ring
theorem limb_bank (eq : Equation) (t n word b : Nat)
    (len : eq.alphas.size = 12) (h : n < 2*live) (hb : b < 2)
    (parity : n%2 = word%2) (hr : Bridge.route (word/2) = some (Bridge.slot (n/2))) :
    limb (make eq t) n b = (Bridge.bank eq t).read (2*word+b) := by
  have size : ([dualCoordinates.1,dualCoordinates.2.1].map (twist t)).length = 2 := by simp
  rw [limb_eq eq t n b len h hb]
  simp only [Bridge.bank,pair_lo,pair_hi,show (2*word+b)/4 = word/2 by omega,hr,m2B_mul,eqAtFB_eq]
  rw [eqAtF_mod _ (2*n+b),size,show (2*n+b)%2^2 = (2*word+b)%4 by omega]
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def src (r : Row) (i : Nat) := r.digit (i%256) * r.page (i/256)
def dst (v : View) (n : Nat) := v.low (n%256) * v.high (n/256)
theorem src_eq (p : List FE2) (c : LaneRow) (h : p.length = 12) (i : Nat) :
    src (row p c) i = eqAtFB p i := by
  have hw : (p.take 8).length = 8 := by simp [h]
  have hs := eqAtF_append (p.take 8) (p.drop 8) i
  rw [List.take_append_drop,eqAtF_mod (p.take 8),hw] at hs
  simp only [src,row,table_eq,eqAtFB_eq]
  exact hs.symm
theorem src_tile (r : Row) (i j : Nat) (hi : i < 256) :
    src r (i+256*j) = r.digit i * r.page j := by
  rw [src,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide : 0 < 256),
    Nat.div_eq_of_lt hi,Nat.zero_add]
theorem dst_tile (v : View) (i j : Nat) (hi : i < 256) :
    dst v (i+256*j) = v.low i * v.high j := by
  rw [dst,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide : 0 < 256),
    Nat.div_eq_of_lt hi,Nat.zero_add]
theorem tail_eq (r : Row) :
    tail r = ∑ i ∈ range 1152, src r (2560+i) := by
  rw [show 1152=256*4+128 by decide,sum_range_add,sum_range_mulW]
  simp only [tail,tailWeight,m2B_mul,sumRangeFE2_eq,sum_mul]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [show 2560+(i+256*j)=i+256*(10+j) by omega,src_tile r i _ (mem_range.mp hi),mul_comm]
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [show 2560+(256*4+i)=i+256*14 by omega,src_tile r i _ (by have := mem_range.mp hi; omega),mul_comm]
theorem state_formula (v : View) (r : Row) (l : Nat) :
    (∑ i ∈ range 256, r.digit i * v.low i) *
      (∑ j ∈ range 10, r.page j * v.high (10*l+j)) +
      tail r * v.low 255 * v.high (10*l+9) =
    ∑ i ∈ range 3712, src r i * dst v (2560*l + min i 2559) := by
  rw [show 3712=256*10+1152 by decide,sum_range_add,sum_range_mulW]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have := mem_range.mp hj
    rw [min_eq_left (by omega : i+256*j ≤ 2559),
      show 2560*l+(i+256*j)=i+256*(10*l+j) by omega,src_tile _ _ _ h,dst_tile _ _ _ h]
    ac_rfl
  · rw [tail_eq,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [min_eq_right (by omega : 2559 ≤ 256*10+i),
      show 2560*l+2559=255+256*(10*l+9) by omega,dst_tile _ _ _ (by decide),mul_assoc]
theorem stateDigitsSum (a b : List FE2) (ha : a.length ≤ 8) (hb : b.length ≤ 8) :
    digitPair 8 a b = ∑ i ∈ range 256, (table a).read i * (table b).read i := by
  have h := Placement.lowPair_eq id (fun _ _ => rfl) 8 0 0 a b
  simp only [id_eq,Nat.mul_zero,Nat.add_zero,List.drop_eq_nil_of_le ha,
    List.drop_eq_nil_of_le hb,eqAtF,mul_one] at h
  simp only [digitPair_eq,table_eq,eqAtFB_eq]
  exact h.symm
theorem stateHighPair (col top : Nat → FE2) (poly : Array FE2) (j i : Nat) (hi : i < 2) :
    (highTable col top poly).read (2*j+i) = top i * coreAt col poly j := by
  simp only [highTable_eq,coreAt,m2B_mul]
  rw [show (2*j+i)/194 = j/97 by omega,show (2*j+i)%2=i by omega,
    show (2*j+i)%194/2=j%97 by omega]
  ac_rfl
theorem statePacked (p : List FE2) (top hi core : Nat → FE2)
    (lo pad : FE2) (l : Nat)
    (pair : ∀ j i : Nat, i < 2 → hi (2*j+i) = top i * core j) :
    (∑ i ∈ range 5,
      (let x := lo * ((table (p.take 1)).read 0 * top 0 +
        (table (p.take 1)).read 1 * top 1) * (table (p.drop 1)).read i
       if i = 4 then x + pad * top 1 else x) * core (5*l+i)) =
    lo * (∑ j ∈ range 10, (table p).read j * hi (10*l+j)) + pad * hi (10*l+9) := by
  rw [show 10 = 2*5 by decide, sum_range_mulW 2 5, mul_sum,
    show 2*5*l+9=2*(5*l+4)+1 by omega,pair _ 1 (by decide)]
  simp only [table_eq,eqAtFB_eq]
  have base (i : Nat) :
      lo * (eqAtF (p.take 1) 0 * top 0 + eqAtF (p.take 1) 1 * top 1) *
        eqAtF (p.drop 1) i * core (5*l+i) =
      lo * (∑ j ∈ range 2, eqAtF p (j+2*i) * hi (10*l+(j+2*i))) := by
    rw [sum_range_succ,sum_range_one,Nat.zero_add, Nat.add_comm 1 (2*i),
      Placement.eqEven,Placement.eqOdd, show 10*l+2*i=2*(5*l+i)+0 by omega,
      show 10*l+(2*i+1)=2*(5*l+i)+1 by omega,pair _ 0 (by decide),pair _ 1 (by decide)]
    ring
  have zz : pad * (top 1 * core (5*l+4)) =
      ∑ i ∈ range 5, if i = 4 then (pad * top 1) * core (5*l+i) else 0 := by
    rw [sum_ite_eq']
    simp [mul_assoc]
  rw [zz,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← base i]
  split <;> simp only [add_mul,add_zero]
theorem state_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (l : Nat) (hl : l < 150) :
    (state (make eq t) (row p c)).read l =
      ∑ i ∈ range 3712, src (row p c) i * dst (make eq t) (2560*l + min i 2559) := by
  rw [← state_formula]
  let r := row p c
  let v := make eq t
  let z := FaceTwist.applyTwist t
  let ws := eq.alphas.toList.map z
  let col := (table (ws.take 4)).read
  let poly := eq.poly.map z
  have h : v.stateLow.length ≤ 8 := by simp [v,make]
  change dotGFArr (prepareGather 5 (stateWeights v r)) (prepareGather 750 (coreAt col poly))
    0 (5*l) 5 = _
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
  simp only [stateWeights,stateWeightsBuilt,fillStateWeights,Nat.zero_add,m2B_mul]
  rw [stateDigitsSum (r.statePoint.take 8) v.stateLow (by simp) h]
  exact statePacked (r.statePoint.drop 8) v.stateTop v.high (coreAt col poly)
    (∑ i ∈ range 256, r.digit i * v.low i) (tail r * v.low 255) l (stateHighPair col v.stateTop poly)
theorem laneState_eq (eq : Equation) (t : Nat) (r : Row) (top : Bool) (l : Nat) (hl : l < 25) :
    (laneState (make eq t) r top).read l =
      let start := if top then 0 else 1
      sumRangeFE2 (6-start) fun m =>
        m2B (r.col.seg.getD (m+start) 0) ((state (make eq t) r).read (25*m+l)) := by
  let v := make eq t
  let start := if top then 0 else 1
  have hc : v.laneCore = Kernel.columns (prepareGather 750 (fun j => v.stateCore (laneIndex j))) := rfl
  change (laneState v r top).read l =
    sumRangeFE2 (6-start) (fun m => m2B (r.col.seg.getD (m+start) 0) ((state v r).read (25*m+l)))
  simp only [laneState,laneReader,cache_eq,hc,Kernel.dot_eq,sumRangeFE2_eq,state,stateWeights,m2B_mul]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sum_range_mulW]
  refine sum_congr rfl fun m hm => ?_
  have h := mem_range.mp hm
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [Nat.zero_add,show (i+5*m)/5=m by omega,show (i+5*m)%5=i by omega,
    show laneIndex (30*l+(i+5*m)) = 5*(25*m+l)+i by unfold laneIndex; omega,mul_assoc]
  rfl
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
theorem shifted_eq (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256))
    (hm : v.mirror = prepareGather 512 v.low)
    (hd : r.digits = prepareGather 256 r.digit)
    (s d n : Nat) (hs : s%256+n ≤ 256) :
    shifted v r s d n = ∑ i ∈ range n, src r (s+i) * dst v (d+i) := by
  let m := min n (256-d%256)
  have cut : m ≤ n ∧ d%256+m ≤ 256 := by unfold m; omega
  have slice (offset count j : Nat) (bound : offset+count ≤ n)
      (page : ∀ i < count, (d+(offset+i))/256 = d/256+j) :
      r.page (s/256) * (v.high (d/256+j) *
        dotGFArr r.digits v.mirror (s%256+offset) (d%256+offset) count) =
      ∑ i ∈ range count, src r (s+(offset+i)) * dst v (d+(offset+i)) := by
    rw [hd,hm,gather_sum _ _ _ _ _ _ _ (by omega) (by omega),mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have low : (d%256+offset+i)%256 = (d+(offset+i))%256 := by
      rw [Nat.add_assoc,Nat.mod_add_mod]
    rw [src,dst,page i h,hp (d%256+offset+i),low,
      show (s+(offset+i))/256 = s/256 by omega,
      show (s+(offset+i))%256 = s%256+offset+i by omega]
    ac_rfl
  have first := slice 0 m 0 (by omega) (by intros; omega)
  simp only [Nat.zero_add,Nat.add_zero] at first
  unfold shifted
  simp only [m2B_mul]
  by_cases hn : m = n
  · rw [hn] at first
    simp only [show min n (256-d%256) = n from hn,ite_true,add_zero,first]
  · have second := slice m (n-m) 1 (by omega) (by unfold m at *; intros; omega)
    rw [ite_eq_right hn,mul_add,first,second,← sum_range_add,Nat.add_sub_of_le cut.1]
def read16 (g : Groups) (n : Nat) := g.digit (n%16) * g.page (n/16)
theorem read16_eq (x : List FE2) (f : Nat → FE2) (base count n : Nat) :
    read16 (groups x f base count) n = eqAtFB x (n%256) * f (n/256) := by
  simp only [read16,groups,fillGroups,table_eq,m2B_mul,eqAtFB_eq,← mul_assoc,
    show n/16/16 = n/256 by omega]
  congr 1
  by_cases hx : 4 ≤ x.length
  · have hs := eqAtF_append (x.take 4) (x.drop 4) (n%256)
    rw [List.take_append_drop,eqAtF_mod (x.take 4),
      show (x.take 4).length = 4 by simp [hx],
      show n%256%2^4=n%16 by omega,show n%256/2^4=n/16%16 by omega] at hs
    exact hs.symm
  · rw [List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega),
      eqAtF_nil,mul_one,eqAtF_mod x (n%16),eqAtF_mod x (n%256)]
    congr 1
    generalize x.length = k at *
    interval_cases k <;> omega
theorem source16 (p : List FE2) (c : LaneRow) (n : Nat) :
    read16 (row p c).input n = src (row p c) n := by
  simp only [row,src,read16_eq,table_eq]
theorem dest16 (eq : Equation) (t n : Nat) :
    read16 (make eq t).input n = dst (make eq t) n := by
  simp only [make,dst,read16_eq,table_eq]
set_option maxHeartbeats 950000 in
theorem aligned_eq (u v : Groups)
    (hu : u.digits = prepareGather 16 u.digit)
    (hv : v.digits = prepareGather 16 v.digit)
    (hp : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (hq : v.pages = prepareGather 480 (fun j => v.page (35865+j)))
    (d : Nat) (hd : 573840 ≤ d) (he : d ≤ 581052) :
    aligned u v d = ∑ j ∈ range 432, read16 u (2048+j) * read16 v (d+j) := by
  simp only [aligned,hu,hv,hp,hq,m2B_mul]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    show (432:Nat) = 16*27 by decide,sum_range_mulW,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => lhs; arg 1; rw [show 16=(16-d%16)+d%16 by omega]
  rw [sum_range_add,sum_mul,sum_mul]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [Nat.zero_add,read16]
    rw [
      show (2048+(i+16*j))%16 = i by omega,
      show (2048+(i+16*j))/16 = 128+j by omega,
      show (d+(i+16*j))%16 = d%16+i by omega,
      show (d+(i+16*j))/16 = 35865+(d/16-35865+j) by omega]
    exact mul_mul_mul_comm _ _ _ _
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [Nat.zero_add,read16]
    rw [
      show (2048+(16-d%16+i+16*j))%16 = 16-d%16+i by omega,
      show (2048+(16-d%16+i+16*j))/16 = 128+j by omega,
      show (d+(16-d%16+i+16*j))%16 = i by omega,
      show (d+(16-d%16+i+16*j))/16 = 35865+(d/16-35865+1+j) by omega]
    exact mul_mul_mul_comm _ _ _ _
set_option maxHeartbeats 1200000 in
theorem pageRead_eq (u v : Groups) (high : Nat → FE2)
    (hu : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (hv : v.pages = prepareGather 480 (fun j => v.page (35865+j)))
    (hm : v.middleDigits = prepareGather 16 v.middle)
    (he : ∀ i, v.page i = m2B (v.middle (i%16)) (high (i/16)))
    (j : Nat) (hj : 35865 ≤ j) (hb : j ≤ 36318) :
    pageRead (pageBank u v) high j = dotGFArr u.pages v.pages 0 (j-35865) 27 := by
  let n := 16-j%16
  let m := min 16 (27-n)
  have hn : n ≤ 16 := by unfold n; omega
  have hn' : 1 ≤ n := by unfold n; omega
  have hm' : m ≤ 16 := by unfold m; omega
  have hnm : n+m ≤ 27 := by unfold m; omega
  have hl : 27-(n+m) ≤ 16 := by unfold m; omega
  have split (a b k : Nat) (h : a+b ≤ 27) (h' : k+b ≤ 16)
      (z : Nat) (hz : b = 0 ∨ j+a = 16*z+k) :
      dotGFArr u.pages v.middleDigits a k b * high z =
        ∑ i ∈ range b, u.page (128+(a+i)) * v.page (j+(a+i)) := by
    rw [hu,hm,gather_sum _ _ _ _ _ _ _ h h',sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [he,show (j+(a+i))%16 = k+i by omega, show (j+(a+i))/16 = z by omega,
      m2B_mul,mul_assoc]
  have h1 := split 0 n (j%16) (by omega) (by unfold n; omega) (j/16) (by omega)
  have h2 := split n m 0 hnm (by omega) (j/16+1) (by unfold n; omega)
  have h3 := split (n+m) (27-(n+m)) 0 (by omega) (by omega) (j/16+2)
    (by unfold m n; omega)
  have tot : dotGFArr u.pages v.pages 0 (j-35865) 27 =
      ∑ i ∈ range 27, u.page (128+i) * v.page (j+i) := by
    rw [hu,hv,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.zero_add,show 35865+(j-35865+i) = j+i by omega]
  have ht := sum_range_add (fun i => u.page (128+i) * v.page (j+i)) (n+m) (27-(n+m))
  rw [Nat.add_sub_of_le hnm,sum_range_add] at ht
  simp only [Nat.zero_add] at h1
  simp only [pageRead,pageBank,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (Nat.mod_lt j (by decide : 0 < 16)),Option.getD_some,pageSums,m2B_mul]
  rw [tot,ht,← h1,← h2,← h3]
  split
  · next le =>
      have hz : 27-(n+m) = 0 := by unfold m n; omega
      rw [hz,dotGFArr_eq _ _ (n+m) 0 0,sumU_eq]
      simp; rfl
  · rfl
theorem alignedFast_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (d : Nat) (hd : 573852 ≤ d) (he : d ≤ 581052) :
    alignedFast (row p c).input (make eq t).input (make eq t).high d =
      aligned (row p c).input (make eq t).input d := by
  have h := pageRead_eq (row p c).input (make eq t).input (make eq t).high
    rfl rfl rfl (fun _ => rfl)
  unfold alignedFast aligned
  dsimp only
  rw [h (d/16) (by omega) (by omega),h (d/16+1) (by omega) (by omega),
    show d/16+1-35865 = d/16-35865+1 by omega]
theorem input_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (l : Nat)
    (len : eq.alphas.size = 12) (hl : l < 17) :
    inputX (make eq t) (row p c) l = ∑ i ∈ range 449,
      src (row p c) (2038+i) * dst (make eq t) (573842+450*l+i) := by
  have piece := shifted_eq (make eq t) (row p c) (fun i => low_periodic eq t i len) rfl rfl
  have middle := aligned_eq (row p c).input (make eq t).input rfl rfl rfl rfl
    (573842+450*l+10) (by omega) (by omega)
  simp only [source16,dest16] at middle
  dsimp only [inputX]
  rw [alignedFast_eq eq t p c (573842+450*l+10) (by omega) (by omega)]
  rw [piece 2038 _ 10 (by decide),middle,piece 2480 _ 7 (by decide),
    show (449:Nat)=10+432+7 by decide,sum_range_add,sum_range_add]
  simp only [← Nat.add_assoc]
theorem previousWeights_eq (v : View)
    (ht : v.tiles = prepareGather 250 (fun i => v.high (1250+i)))
    (full : Nat → FE2) (last sig : FE2) (l : Nat) (hl : l < 25) :
    dotGFArr (prepareGather 10 (priorDigit full last sig)) v.tiles 0 (10*l) 10 =
      dotGFArr (prepareGather 7 full) v.tiles 0 (10*l) 7 +
        last * v.high (1250+10*l+7) + sig * v.high (1250+10*l+9) := by
  rw [ht,gather_sum 10 250 _ _ 0 _ 10 (by decide) (by omega),
    gather_sum 7 250 _ _ 0 _ 7 (by decide) (by omega),
    sum_range_succ (n := 9),sum_range_succ (n := 8),sum_range_succ (n := 7)]
  simp only [priorDigit,Nat.zero_add,← Nat.add_assoc 1250]
  norm_num
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]
theorem previous_eq (v : View) (r : Row)
    (hm : v.mirror = prepareGather 512 v.low)
    (ht : v.tiles = prepareGather 250 (fun i => v.high (1250+i)))
    (hs : r.digit = eqAtFB (r.statePoint.take 8))
    (hv : v.low = eqAtFB v.stateLow)
    (hd : r.digits = prepareGather 256 r.digit)
    (l : Nat) (hl : l < 25) :
    (previous v r).read l =
      (∑ i ∈ range 2037, src r (1+i) * dst v (2560*(125+l)+i)) +
      (∑ i ∈ range 31, src r (2438+i) * dst v (2560*(125+l)+2437+i)) := by
  have split245 :
      dotGFArr r.digits v.mirror 1 0 245 + dotGFArr r.digits v.mirror 246 245 10 =
      dotGFArr r.digits v.mirror 1 0 255 := by
    rw [hd,hm,gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      show (255:Nat)=245+10 by decide,sum_range_add]
    simp only [Nat.zero_add,← Nat.add_assoc]
  have shiftedPair : (Carry.pair 8 (r.statePoint.take 8) v.stateLow).2 =
      dotGFArr r.digits v.mirror 1 0 255 := by
    rw [Carry.pair_eq,hd,hm,gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
    simp only [hs,hv,eqAtFB_eq,Nat.zero_add,Nat.add_comm 1]
    rfl
  have prefix245 := eq_sub_of_add_eq split245
  simp only [previous,priorTiles,previousWeights_eq v ht _ _ _ l hl,shiftedPair,← prefix245,m2B_mul]
  simp only [hd,hm,ht]
  rw [gather_sum 256 512 _ _ 1 0 255 (by decide) (by decide),
    gather_sum 7 250 _ _ 0 _ 7 (by decide) (by omega),
    gather_sum 256 512 _ _ 1 0 245 (by decide) (by decide),
    gather_sum 256 512 _ _ 134 133 31 (by decide) (by decide)]
  simp only [← Nat.add_assoc 1250]
  rw [show (2037:Nat)=256*7+245 by decide,sum_range_add,sum_range_mulW]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun j _ => ?_
    rw [show (256:Nat) = 255+1 by decide,sum_range_succ (n := 255),add_mul,sum_mul,sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      rw [show 1+(i+(255+1)*j)=1+i+256*j by omega,
          show 2560*(125+l)+(i+(255+1)*j)=i+256*(1250+10*l+j) by omega,
          src_tile _ _ _ (by omega),dst_tile _ _ _ (by omega),Nat.zero_add,Nat.zero_add]
      ac_rfl
    · rw [show 1+(255+(255+1)*j)=0+256*(j+1) by omega,
          show 2560*(125+l)+(255+(255+1)*j)=255+256*(1250+10*l+j) by omega,
          src_tile _ _ _ (by decide),dst_tile _ _ _ (by decide),Nat.zero_add]
      ac_rfl
  · rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show 1+(256*7+i)=1+i+256*7 by omega,
        show 2560*(125+l)+(256*7+i)=i+256*(1250+10*l+7) by omega,
        src_tile _ _ _ (by omega),dst_tile _ _ _ (by omega),Nat.zero_add]
    ac_rfl
  · rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show 2438+i=134+i+256*9 by omega,
        show 2560*(125+l)+2437+i=133+i+256*(1250+10*l+9) by omega,
        src_tile _ _ _ (by omega),dst_tile _ _ _ (by omega)]
    ac_rfl
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
theorem windows16_eq (u v w : Nat → FE2) (l : Nat) (hl : l ≤ 32) :
    (windows16 u (prepareGather 16 v) w).read l =
      ∑ i ∈ range 16, u i * v ((i+l)%16) * w (i+(i+l)/16) := by
  simp only [windows16]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  symm
  refine sum_bij (fun i _ => (i+l)%16) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro i hi j hj h
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro j hj
    have := mem_range.mp hj
    refine ⟨(32-l+j)%16,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    omega
  · intro i hi
    have := mem_range.mp hi
    have h₀ : (32-l+(i+l)%16)%16 = i := by omega
    have h₁ : 2-(32-l+(i+l)%16)/16 = (i+l)/16 := by omega
    simp only [h₀,h₁,Nat.zero_add,m2B_mul]
    ac_rfl
theorem digits16 (x : List FE2) (f : Nat → FE2) (base count i : Nat) (hi : i < 256) :
    let a := groups x f base count
    (table x).read i = a.digit (i%16) * a.middle (i/16) := by
  have h := read16_eq x (fun _ => 1) base count i
  simp only [read16,groups,fillGroups,table_eq,m2B_mul,mul_one,Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (by omega : i/16 < 16)] at h
  simp only [groups,fillGroups,table_eq]
  exact h.symm
def streamSum (v : View) (r : Row) (l : Nat) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let inner := windows16 r.input.middle v.input.middleDigits w
  let mid := cache 18 fun i => inner.read (14+i)
  (windows16 r.input.digit v.input.digits mid.read).read (10+l)
theorem msg_full (v : View) (r : Row)
    (hu : ∀ i < 256, r.digit i = r.input.digit (i%16) * r.input.middle (i/16))
    (hv : ∀ i < 256, v.low i = v.input.digit (i%16) * v.input.middle (i/16))
    (hd : v.input.digits = prepareGather 16 v.input.digit)
    (hm : v.input.middleDigits = prepareGather 16 v.input.middle)
    (hh : r.pages = prepareGather 16 r.page)
    (hs : v.streamHigh = prepareGather (18*8) (fun j => v.high (2103+j/8+17*(j%8))))
    (l : Nat) (hl : l < 17) :
    streamSum v r l = ∑ i ∈ range 2048, src r i * dst v (538602+17*i+l) := by
  have high (q : Nat) (hq : q < 18) :
      dotGFArr r.pages v.streamHigh 0 (8*q) 8 =
        ∑ j ∈ range 8, r.page j * v.high (2103+q+17*j) := by
    rw [hh,hs,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp only [Nat.zero_add,show (8*q+j)/8=q by omega,show (8*q+j)%8=j by omega]
  simp only [streamSum,cache_eq,hd,hm]
  rw [windows16_eq _ _ _ _ (by omega)]
  conv_rhs =>
    rw [show (2048:Nat)=256*8 by decide,sum_range_mulW,sum_comm,
      show (256:Nat)=16*16 by decide,sum_range_mulW,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.mp ha
  rw [windows16_eq _ _ _ _ (by omega),mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.mp hb
  rw [high _ (by omega),mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let k := 538602+17*(a+16*b+16*16*j)+l
  let m := 14+(a+(a+(10+l))/16)
  have hk : k/256 = 2103+(b+(b+m)/16)+17*j := by unfold k m; omega
  have hn : k%256/16 = (b+m)%16 := by unfold k m; omega
  have ht : k%256%16 = (a+(10+l))%16 := by unfold k; omega
  rw [show (16:Nat)*16=256 by decide,src_tile _ _ _ (by omega),hu _ (by omega),
    show (a+16*b)%16=a by omega,show (a+16*b)/16=b by omega,
    dst,hk,hv _ (Nat.mod_lt _ (by decide)),hn,ht]
  unfold m
  ac_rfl
theorem msg_part (v : View) (r : Row)
    (hp : ∀ i, v.low i = v.low (i%256)) (l : Nat) (hl : l < 17) :
    let off := if l < 14 then 246 else 245
    r.page 7 * v.high (2103+17+17*7) *
      (∑ i ∈ range (256-off), r.digit (off+i) * v.low (234+17*(off+i)+l)) =
      ∑ i ∈ range (256-off), src r (1792+off+i) * dst v (538602+17*(1792+off+i)+l) := by
  dsimp only
  let off := if l < 14 then 246 else 245
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i < 256-off := mem_range.mp hi
  have offval : off=246 ∨ off=245 := by unfold off; split <;> simp
  have dx : 538602+17*(1792+off+i)+l =
      (234+17*(off+i)+l)%256+256*(2103+17+17*7) := by omega
  rw [dx,dst_tile _ _ _ (Nat.mod_lt _ (by decide)),hp (234+17*(off+i)+l),
    show 1792+off+i = off+i+256*7 by omega,src_tile _ _ _ (by omega)]
  unfold off
  ac_rfl
theorem windowLoop_get (x : FE2) (a : Array FE2) (n step : Nat) (stop i j : USize)
    (hn : stop.toNat = n) (ha : a.size = n+step) (hs : a.size < 1073741824)
    (hi : i.toNat ≤ n) (hj : j.toNat = i.toNat+step)
    (out : Array FE2) (ho : out.size = i.toNat)
    (ok : ∀ k (hk : k < out.size), out[k] = a.getD k 0 + m2B x (a.getD k 0 + a.getD (k+step) 0))
    (k : Nat) (hk : k < n) :
    (windowLoop x a n step stop i j hn ha hs hi hj out ho).val.getD k 0 =
      a.getD k 0 + m2B x (a.getD k 0 + a.getD (k+step) 0) := by
  rw [windowLoop]
  split
  next lt =>
    have hl : i.toNat < stop.toNat := lt
    refine windowLoop_get _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ k hk
    intro t ht
    rw [Array.getElem_push]
    split
    · exact ok _ _
    next h =>
      have he : t = i.toNat := by rw [Array.size_push] at ht; omega
      subst t
      simp [Array.uget, Array.getD_eq_getD_getElem?, hj,
        show i.toNat < a.size by omega, show i.toNat+step < a.size by omega]
  next lt =>
    have hl : stop.toNat ≤ i.toNat := le_of_not_gt lt
    have hko : k < out.size := by omega
    simpa [Array.getD_eq_getD_getElem?, hko] using ok k hko
termination_by n-i.toNat
decreasing_by
  have il := usize_toNat_add_one i (by omega)
  omega
theorem windowStep_eq (x : FE2) (n step : Nat) (a : { a : Array FE2 // a.size = n+step }) :
    windowStep x n step a =
    ⟨Array.ofFn (fun j : Fin n =>
      let b := a.val[j.val]'(by rw [a.property]; omega)
      b + m2B x (b + a.val[j.val+step]'(by rw [a.property]; omega))), by simp⟩ := by
  unfold windowStep
  split
  · apply Subtype.ext
    apply Array.ext
    · rw [Array.size_ofFn]; exact (windowLoop ..).property
    intro k hk hk'
    have hkn : k < n := by simpa using hk'
    have ha := a.property
    have hw := windowLoop_get x a.val n step (USize.ofNat n) 0 (USize.ofNat step)
      (usize_toNat_ofNat_lt n (by omega)) ha (by assumption) (by simp)
      (by simpa using usize_toNat_ofNat_lt step (by omega))
      (Array.mkEmpty n) (by simp) (by simp) k hkn
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk] at hw
    simpa [Array.getD_eq_getD_getElem?, show k < a.val.size by omega,
      show k+step < a.val.size by omega] using hw
  · rfl
theorem compactWindows_eq (f : Nat → FE2) (p : List FE2) (n step i : Nat) (h : i < n) :
    (compactWindows f p n step).val[i]'(by rw [(compactWindows f p n step).property]; exact h) =
      (foldWindows f p n step).read i := by
  induction p generalizing n step i with
  | nil => simp [compactWindows,foldWindows,cache_eq]
  | cons x xs ih =>
    simp only [compactWindows,windowStep_eq,Array.getElem_ofFn,foldWindows,mixWindows,cache_eq]
    rw [ih _ _ i (by omega),ih _ _ (i+step) (by omega)]
theorem fastWindows_eq (f : Nat → FE2) (p : List FE2) (n step i : Nat) :
    (fastWindows f p n step).read i = (foldWindows f p n step).read i := by
  simp only [fastWindows,windowReader]
  split
  · exact compactWindows_eq _ _ _ _ _ ‹_›
  · rfl
theorem foldWindows_eq (f : Nat → FE2) (p : List FE2) (n step i : Nat) :
    (foldWindows f p n step).read i =
      ∑ j ∈ range (2^p.length), f (i+step*j) * eqAtF p j := by
  induction p generalizing n step i with
  | nil => simp [foldWindows,cache_eq,eqAtF]
  | cons x xs ih =>
    rw [foldWindows,mixWindows,cache_eq]
    simp only [ih,m2B_mul,List.length_cons,pow_succ',sum_range_mulW 2,
      ← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_range_succ,range_zero,sum_empty,zero_add,eqAtF,
      show (2*j)%2=0 by omega,show (1+2*j)%2=1 by omega,
      show (2*j)/2=j by omega,show (1+2*j)/2=j by omega,
      ↓reduceIte,Nat.zero_ne_one]
    rw [show i+step*(2*j)=i+2*step*j by ring,
        show i+step*(1+2*j)=i+step+2*step*j by ring]
    ring
theorem pageSource_eq (u : Groups) (hu : u.pages = prepareGather 27 (fun j => u.page (128+j))) (i : Nat) :
    pageSource u i = if 15 ≤ i ∧ i < 42 then u.page (128+(i-15)) else 0 := by
  unfold pageSource
  split
  · rw [hu,prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dif_pos (by omega : i-15 < 27)]
    rfl
  · rfl
theorem pageWindow_eq (u : Groups) (p : List FE2) (hp : p.length = 4)
    (hu : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (j a b k : Nat) (ha : a+k ≤ 27) (hb : b+k ≤ 16)
    (start : j+b = 15+a)
    (support : ∀ i < 16, 15 ≤ j+i → j+i < 42 → b ≤ i ∧ i < b+k) :
    (fastWindows (pageSource u) p 42 1).read j =
      dotGFArr u.pages (prepareGather 16 (table p).read) a b k := by
  rw [fastWindows_eq,foldWindows_eq,hp,hu,gather_sum _ _ _ _ _ _ _ ha hb]
  simp only [one_mul,show (2:Nat)^4=16 by decide,table_eq,eqAtFB_eq]
  let s := (range k).image (fun i => b+i)
  have incl : s ⊆ range 16 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simp only [mem_range] at *
    omega
  rw [← sum_subset incl]
  · unfold s
    rw [sum_image (by intro x _ y _ h; dsimp at h; omega : Set.InjOn (fun i => b+i) (range k))]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [pageSource_eq u hu,ite_eq_left (by omega : 15 ≤ j+(b+i) ∧ j+(b+i) < 42),
      show j+(b+i)-15 = a+i by omega]
  · intro i hi ne
    have hz : ¬ (15 ≤ j+i ∧ j+i < 42) := by
      intro h
      have hh := support i (mem_range.mp hi) h.1 h.2
      exact ne (mem_image.mpr ⟨i-b,mem_range.mpr (by omega),by omega⟩)
    simp [pageSource_eq u hu,hz]
theorem windowBank_eq (u v : Groups) (p : List FE2) (hp : p.length = 4)
    (hu : u.pages = prepareGather 27 (fun j => u.page (128+j)))
    (hv : v.middleDigits = prepareGather 16 (table p).read) :
    windowBank u p = pageBank u v := by
  apply Array.ext
  · simp [windowBank,collectPages,pageBank]
  · intro i hi _
    have h : i < 16 := by simpa [windowBank,collectPages] using hi
    simp only [windowBank,collectPages,pageBank,Array.getElem_ofFn,pageSums,hv]
    let n := 16-i
    let m := min 16 (27-n)
    have w := pageWindow_eq u p hp hu
    rw [w (15-i) 0 i n (by unfold n; omega) (by unfold n; omega) (by omega)
          (by unfold n; intros; omega),
        w (31-i) n 0 m (by unfold m n; omega) (by unfold m n; omega) (by unfold n; omega)
          (by unfold m n; intros; omega)]
    split
    · have z : 27-(n+m) = 0 := by unfold m n; omega
      rw [z,dotGFArr_eq _ _ (n+m) 0 0,sumU_eq]
      simp [m,n]
    · rw [w (47-i) (n+m) 0 (27-(n+m)) (by unfold m n; omega)
          (by unfold m n; omega) (by unfold m n; omega) (by unfold m n; intros; omega)]
theorem windowPart_eq (eq : Equation) (t : Nat) (len : eq.alphas.size = 12)
    (r : Result) (k : Nat) :
    windowPart (make eq t) ((endpointsWith upperRow r).read k) =
      part (make eq t) ((endpointsWith upperRow r).read k) := by
  let v := make eq t
  let e := (endpointsWith upperRow r).read k
  have w := windowBank_eq e.bottom.input v.input (v.stateLow.drop 4)
    (by simp [v,make,len]) (by simp only [e,endpointsWith,Array.getElem_ofFn]; rfl) rfl
  change windowPart v e = part v e
  unfold windowPart
  dsimp only
  rw [w]
  rfl
theorem edgePair (r : Row) (v : View) (x y : FE2) (xs ys : List FE2)
    (hr : r.digit = eqAtFB (x::xs)) (hv : v.low = eqAtFB (y::ys)) (i j : Nat) :
    r.digit (2*i) * v.low (2*j) + r.digit (2*i+1) * v.low (2*j+1) =
    (1+x+y) * (pairWeight r i * eqAtFB ys j) := by
  simp only [pairWeight,hr,hv,eqAtFB_eq,eqAtF,
    show (2*i)%2=0 by omega, show (2*j)%2=0 by omega,
    show (2*i+1)%2=1 by omega, show (2*j+1)%2=1 by omega,
    show 2*i/2=i by omega, show 2*j/2=j by omega,
    show (2*i+1)/2=i by omega, show (2*j+1)/2=j by omega,
    ↓reduceIte,Nat.zero_ne_one]
  have h (a : FE2) : (1+x)*a+x*a=a := by
    rw [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [h]
  calc
    _ = (1+x+y) * (eqAtF xs i * eqAtF ys j) +
      (x*y*(eqAtF xs i * eqAtF ys j)+x*y*(eqAtF xs i * eqAtF ys j)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
theorem edgeGather (r : Row) (v : View) (x y : FE2) (xs ys : List FE2)
    (hr : r.digit = eqAtFB (x::xs)) (hv : v.low = eqAtFB (y::ys))
    (ht : v.stateLow.tail = ys) (a b n : Nat) (hb : b+n ≤ 128) :
    (1+x+y) * dotGFArr (prepareGather n (fun i => pairWeight r (a+i))) (lowPairs v) 0 b n =
      ∑ i ∈ range (2*n), r.digit (2*a+i) * v.low (2*b+i) := by
  rw [lowPairs,gather_sum _ _ _ _ _ _ _ (by omega) hb,table_eq,ht,mul_sum,sum_range_mulW]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,add_zero,← Nat.add_assoc,
    show 2*a+1+2*i=2*(a+i)+1 by omega,show 2*b+1+2*i=2*(b+i)+1 by omega,
    show 2*a+2*i=2*(a+i) by omega,show 2*b+2*i=2*(b+i) by omega]
  exact (edgePair r v x y xs ys hr hv (a+i) (b+i)).symm
theorem scaleEdge (f g : Nat → FE2) (c : FE2) (b n : Nat) (hb : b+n ≤ 128) :
    dotGFArr (prepareGather n fun i => m2B c (f i)) (prepareGather 128 g) 0 b n =
      c * dotGFArr (prepareGather n f) (prepareGather 128 g) 0 b n := by
  rw [gather_sum _ _ _ _ _ _ _ (by omega) hb,gather_sum _ _ _ _ _ _ _ (by omega) hb,mul_sum]
  simp only [m2B_mul,mul_assoc]
theorem extendEdge (f g : Nat → FE2) (c last : FE2) (b : Nat) (hb : b+4 ≤ 128) :
    dotGFArr (prepareGather 4 fun i => if i < 3 then m2B c (f i) else last)
        (prepareGather 128 g) 0 b 4 =
      c * dotGFArr (prepareGather 3 f) (prepareGather 128 g) 0 b 3 + last * g (b+3) := by
  rw [gather_sum _ _ _ _ _ _ _ (by omega) hb,gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    sum_range_succ,mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · simp only [Nat.zero_add,ite_eq_left (mem_range.mp hi),m2B_mul,mul_assoc]
  · simp
theorem edgeInput_eq (eq : Equation) (t : Nat) (u : List FE2) (c : LaneRow)
    (s : Array (FE2 × FE2)) (bank : Array PageSums) :
    let v := make eq t
    let r := row u c
    edgeInput v r (lowPairs v) (edges v r) s bank = inputWith v r s bank := by
  intro v r
  funext l
  unfold edgeInput
  split
  · rfl
  · next ok =>
    have hl : l < 17 := by simp at ok; omega
    let base := 573842+450*l
    have ranges : base%256+10 ≤ 256 ∧ (base+442)%256+7 ≤ 256 := by
      unfold base
      interval_cases l <;> decide
    obtain ⟨x,xs,hx⟩ : ∃ x xs, r.statePoint.take 8 = x::xs := by
      change ∃ x xs, u.take 8 = x::xs
      cases u with
      | nil => simp [r,row] at ok
      | cons x xs => exact ⟨x,xs.take 7,rfl⟩
    obtain ⟨y,ys,hy⟩ : ∃ y ys, v.stateLow = y::ys := ⟨_,_,rfl⟩
    have hr : r.digit = eqAtFB (x::xs) := by
      change (table (r.statePoint.take 8)).read = _
      rw [table_eq,hx]
    have hv : v.low = eqAtFB (y::ys) := by
      change (table v.stateLow).read = _
      rw [table_eq,hy]
    have ht : v.stateLow.tail = ys := by rw [hy]; rfl
    have h0 : r.statePoint.headD 0 = x := by
      have hh := congrArg (fun z : List FE2 => z.headD 0) hx
      have he (z : List FE2) : (z.take 8).headD 0 = z.headD 0 := by cases z <;> rfl
      exact (he _).symm.trans hh
    have h1 : v.stateLow.headD 0 = y := by rw [hy]; rfl
    have rd : r.digits = prepareGather 256 r.digit := rfl
    have vm : v.mirror = prepareGather 512 v.low := rfl
    have hfirst : firstEdge v (edges v r) (lowPairs v) base = shifted v r 2038 base 10 := by
      have g := edgeGather r v x y xs ys hr hv ht 123 (base%256/2) 5 (by omega)
      rw [show 2*(base%256/2)=base%256 by unfold base; omega] at g
      have hs := scaleEdge (fun i => pairWeight r (123+i)) (table v.stateLow.tail).read
        (m2B (r.page 7) (1+x+y)) (base%256/2) 5 (by omega)
      unfold lowPairs at g
      simp only [firstEdge,edges,h0,h1,lowPairs]
      rw [hs]
      simp only [shifted,rd,vm,min_eq_left (by omega : 10 ≤ 256-base%256),
        ↓reduceIte,add_zero,m2B_mul,show 2038%256=246 by decide,show 2038/256=7 by decide]
      rw [gather_sum 256 512 _ _ _ _ _ (by omega) (by omega),mul_assoc,g]
      ac_rfl
    have hlast : lastEdge v (edges v r) (lowPairs v) (base+442) = shifted v r 2480 (base+442) 7 := by
      have g := edgeGather r v x y xs ys hr hv ht 88 ((base+442)%256/2) 3 (by omega)
      rw [show 2*((base+442)%256/2)=(base+442)%256 by unfold base; omega] at g
      have hs := extendEdge (fun i => pairWeight r (88+i)) (table v.stateLow.tail).read
        (m2B (r.page 9) (1+x+y)) (m2B (m2B (r.page 9) (r.digit 182)) (1+y))
        ((base+442)%256/2) (by omega)
      have he : v.low ((base+442)%256+6) =
          (1+y) * (table v.stateLow.tail).read ((base+442)%256/2+3) := by
        rw [hv,table_eq,ht,eqAtFB_eq,eqAtFB_eq,eqAtF,
          show ((base+442)%256+6)%2=0 by unfold base; omega,
          show ((base+442)%256+6)/2=(base+442)%256/2+3 by omega]
        rfl
      unfold lowPairs at g
      simp only [lastEdge,edges,h0,h1,lowPairs]
      rw [hs]
      simp only [shifted,rd,vm,min_eq_left (by omega : 7 ≤ 256-(base+442)%256),
        ↓reduceIte,add_zero,m2B_mul,show 2480%256=176 by decide,show 2480/256=9 by decide]
      rw [gather_sum 256 512 _ _ _ _ _ (by omega) (by omega),sum_range_succ,
        mul_assoc (r.page 9) (1+x+y),g,he]
      ring
    dsimp only [inputWith]
    rw [hfirst,hlast]
theorem priorPair_eq (eq : Equation) (t : Nat) (f : Nat → FE2) (l : Nat) :
    let v := make eq t
    (∑ i ∈ range 5, priorPair v f i * v.stateCore (625+5*l+i)) =
      ∑ i ∈ range 10, f i * v.high (1250+(10*l+i)) := by
  intro v
  have pair (j i : Nat) (hi : i < 2) :
      v.high (2*j+i) = v.stateTop i * v.stateCore j :=
    stateHighPair _ _ _ j i hi
  rw [sum_range_mulW 2 5]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range_succ,Finset.sum_range_one,
    show 1250+(10*l+(0+2*i)) = 2*(625+5*l+i)+0 by omega,
    show 1250+(10*l+(1+2*i)) = 2*(625+5*l+i)+1 by omega,
    pair _ 0 (by decide),pair _ 1 (by decide)]
  simp only [priorPair,m2B_mul,add_mul,mul_assoc,Nat.zero_add,Nat.add_comm 1 (2*i)]
theorem bottomState_eq (eq : Equation) (t : Nat) (r : Row) (l : Nat) (hl : l < 25) :
    let v := make eq t
    (bottomState v r).read l =
      (laneState v r false).read l + r.col.seg.getD 0 0 * (previous v r).read l := by
  intro v
  have hc : v.laneCore = Kernel.columns (prepareGather 750 (fun j => v.stateCore (laneIndex j))) := rfl
  have ht : v.tiles = prepareGather 250 (fun i => v.high (1250+i)) := rfl
  have prev : (previous v r).read l = dotGFArr (prepareGather 10 (priorTiles v r).read) v.tiles 0 (10*l) 10 := rfl
  simp only [bottomState,laneState,laneReader,hc,Kernel.dot_eq,prev,ht,
    Bool.false_eq_true,↓reduceIte]
  rw [gather_sum 30 750 _ _ _ _ _ (by decide) (by omega),
    gather_sum 25 750 _ _ _ _ _ (by decide) (by omega),
    gather_sum 10 250 _ _ _ _ _ (by decide) (by omega)]
  simp only [Nat.zero_add]
  rw [show (30 : Nat) = 25+5 by decide, sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (mem_range.mp hi)]
  · rw [← priorPair_eq eq t (priorTiles v r).read l,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [ite_eq_right (by omega : ¬ 25+i < 25),Nat.add_sub_cancel_left,m2B_mul,mul_assoc,
        show laneIndex ((25+5)*l+(25+i)) = 625+5*l+i by unfold laneIndex; omega]
theorem bottomSum_eq (eq : Equation) (t : Nat) (r : Row) (msg inp : Nat → FE2) :
    let v := make eq t
    bottomSum v r (bottomState v r).read msg inp =
      edgeSum v r (laneState v r false).read (previous v r).read msg inp := by
  intro v
  rw [bottomSum,edgeSum,sumRangeFE2_eq,sumRangeFE2_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [bottomState_eq eq t r l (mem_range.mp hl)]
  split <;> simp only [m2B_mul,mul_add,mul_zero,add_assoc,v]
theorem laneCoefficient_eq (eq : Equation) (t : Nat) (x y : FE2) :
    laneCoefficient (make eq t) x y =
      m2B (make eq t).d0 x + m2B (make eq t).d1 y := by
  rw [laneCoefficient,laneMul_eq,show (make eq t).d0 = 1+(make eq t).d1 by rfl,
    m2B_mul,m2B_mul,m2B_mul,mul_add,add_mul,one_mul,add_assoc]
theorem parentAt_eq (eq : Equation) (t : Nat) (r : Row) (w : Array (FE2 × FE2)) :
    let v := make eq t
    parentAt v (parentPositions v) r w = parent v r w := by
  simp only [parentAt,parentPositions,cache_eq,laneCoefficient_eq,parent,m2B_mul,mul_comm]
theorem edgePart_eq (eq : Equation) (t : Nat) (r : Result) (k : Nat) :
    let v := make eq t
    edgePart v (parentPositions v) (lowPairs v) ((endpointsWith upperRow r).read k) =
      windowPart v ((endpointsWith upperRow r).read k) := by
  intro v
  have aux (u : List FE2) (c : LaneRow) (b : Row) (mu scale : FE2) (w : Array (FE2 × FE2)) :
      edgePart v (parentPositions v) (lowPairs v) ⟨row u c,b,mu,scale,w⟩ =
      windowPart v ⟨row u c,b,mu,scale,w⟩ := by
    simp only [edgePart,parentAt_eq eq t,bottomSum_eq eq t,edgeInput_eq eq t,windowPart,layer,Bool.false_eq_true,↓reduceIte,
      laneSumUsing,edgeSum,v]
  simp only [endpointsWith,Array.getElem_ofFn]
  apply aux
theorem digitWindows_eq (u : Nat → FE2) (p : List FE2) (w : Nat → FE2)
    (base count l : Nat) (hp : p.length = 4) (hl : base ≤ 32-l) :
    (digitWindows u p w base count).read l =
      (windows16 u (prepareGather 16 (table p).read) w).read l := by
  simp only [digitWindows,readWindow,fastWindows_eq,foldWindows_eq,windows16,table_eq]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),hp]
  simp only [Nat.one_mul,show base+(32-l-base)=32-l by omega,← Nat.add_assoc,
    Nat.zero_add,m2B_mul,eqAtFB_eq]
  rfl
theorem messageFast_eq (eq : Equation) (t : Nat) (r : Row) (len : eq.alphas.size = 12)
    (l : Nat) (hl : l < 17) :
    (messageFast (make eq t) r).read l = (message (make eq t) r).read l := by
  let v := make eq t
  have hs : v.stateLow.length = 8 := by simp [v,make,len]
  have hin (w : Nat → FE2) :
      (digitWindows r.input.middle (v.stateLow.drop 4) w 0 19).read =
        (windows16 r.input.middle v.input.middleDigits w).read := by
    funext j
    rw [digitWindows_eq _ _ _ _ _ _ (by simp [hs]) (Nat.zero_le _)]
    rfl
  change (messageFast v r).read l = (message v r).read l
  simp only [messageFast,middleWindow,message,finishMessage,cacheMiddle,hin,cache_eq]
  rw [digitWindows_eq _ _ _ _ _ _ (by simp [hs]) (by omega)]
  rfl
theorem message_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (len : eq.alphas.size = 12) (l : Nat) (hl : l < 17) :
    (messageFast (make eq t) (row p c)).read l =
      ∑ i ∈ range (if l < 14 then 2038 else 2037),
        src (row p c) i * dst (make eq t) (538602+17*i+l) := by
  rw [messageFast_eq eq t _ len l hl]
  let v := make eq t
  let r := row p c
  have full := msg_full v r (fun i hi => digits16 (p.take 8) r.page 128 27 i hi)
    (fun i hi => digits16 (FaceTwist.applyTwist t dualCoordinates.2.1 ::
      ((eq.alphas.toList.map (FaceTwist.applyTwist t)).drop 4).take 7) v.high 35865 480 i hi)
    rfl rfl rfl rfl l hl
  let off := if l < 14 then 246 else 245
  have h : 245 ≤ off ∧ off ≤ 246 := by unfold off; split <;> decide
  have low : dotGFArr r.digits v.streamLow off (11*l+(off-245)) (256-off) =
      ∑ j ∈ range (256-off), r.digit (off+j) * v.low (234+17*(off+j)+l) := by
    rw [show r.digits = prepareGather 256 r.digit by rfl,
      show v.streamLow = prepareGather (17*11) (fun j => v.low (234+17*(245+j%11)+j/11)) by rfl,
      gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show (11*l+(off-245)+j)/11 = l by omega,
      show 245+(11*l+(off-245)+j)%11 = off+j by omega]
  let f := fun i => src r i * dst v (538602+17*i+l)
  have cut := sum_range_add f (1792+off) (256-off)
  rw [show 1792+off+(256-off)=2048 by omega] at cut
  change streamSum v r l - m2B (m2B (r.page 7) (v.high (2103+17+17*7)))
    (dotGFArr r.digits v.streamLow off (11*l+(off-245)) (256-off)) =
    ∑ i ∈ range (if l < 14 then 2038 else 2037), f i
  rw [show (if l < 14 then 2038 else 2037) = 1792+off by unfold off; split <;> decide,
    m2B_mul,m2B_mul,low,msg_part v r (fun i => low_periodic eq t i len) l hl,
    sub_eq_iff_eq_add,full]
  exact cut
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
def many (n : Nat) (f : Nat → List Bridge.Term) := (List.range n).flatMap f
def times (s : FE2) (ts : List Bridge.Term) := ts.map (fun t => (t.1,s*t.2))
def emit (word : Nat) (a b : FE2) : List Bridge.Term := [(2*word,a),(2*word+1,b)]
theorem aggregate_append (f : Nat → FE2) (xs ys : List Bridge.Term) :
    aggregate f (xs ++ ys) = aggregate f xs + aggregate f ys := by
  induction xs with
  | nil => simp [aggregate]
  | cons x xs ih => rw [List.cons_append,aggregate_cons,aggregate_cons,ih,add_assoc]
theorem aggregate_many (f : Nat → FE2) (n : Nat) (g : Nat → List Bridge.Term) :
    aggregate f (many n g) = ∑ j ∈ range n, aggregate f (g j) := by
  induction n with
  | zero => simp [many,aggregate]
  | succ n ih =>
    rw [many,List.range_succ,List.flatMap_append,aggregate_append,sum_range_succ,← ih]
    simp [many]
theorem aggregate_times (f : Nat → FE2) (s : FE2) (ts : List Bridge.Term) :
    aggregate f (times s ts) = s * aggregate f ts := by
  induction ts with
  | nil => simp [aggregate,times]
  | cons x xs ih =>
    rw [times,List.map_cons,aggregate_cons,aggregate_cons,mul_add]
    unfold times at ih
    rw [ih,mul_assoc]
def mix (v : View) (a b : FE2) := v.d0 * a + v.d1 * b
theorem emit_eq (eq : Equation) (t n word : Nat) (a b : FE2)
    (len : eq.alphas.size = 12) (h : n < 2*live)
    (parity : n%2 = word%2) (hr : Bridge.route (word/2) = some (Bridge.slot (n/2))) :
    aggregate (Bridge.bank eq t).read (emit word a b) =
      mix (make eq t) a b * dst (make eq t) n := by
  have zero : aggregate (Bridge.bank eq t).read [] = 0 := rfl
  rw [emit,aggregate_cons,aggregate_cons,zero,add_zero]
  dsimp only
  rw [← Nat.add_zero (2*word),← limb_bank eq t n word 0 len h (by decide) parity hr,
      Nat.add_zero,← limb_bank eq t n word 1 len h (by decide) parity hr]
  simp only [limb,Nat.one_ne_zero,↓reduceIte,dst,mix]
  rw [low_periodic eq t n len]
  ring
def stateTerms (r : Row) (l : Nat) (a b : FE2) :=
  many 3712 fun i => times (src r i) (emit (2560*l + min i 2559) a b)
theorem state_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 150) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (stateTerms (row p c) l a b) =
      mix (make eq t) a b * (state (make eq t) (row p c)).read l := by
  rw [stateTerms,aggregate_many,state_eq _ _ _ _ _ hl,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : min i 2559 < 2560 := by omega
  rw [aggregate_times,emit_eq eq t _ _ _ _ len (by unfold live; omega) rfl (state_route l _ hl h)]
  ac_rfl
def parentTerms76 (r : Row) (w : Array (FE2 × FE2)) :=
  times (r.col.seg.getD 0 0 * src r 2487) (many 8 fun j =>
    let pair := w.getD j (0,0)
    emit (2560*(125+j%4)+(2485+j/4)) pair.1 pair.2)
theorem parent_eq (eq : Equation) (t : Nat) (r : Row) (w : Array (FE2 × FE2))
    (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (parentTerms76 r w) =
      parent (make eq t) r w := by
  have hr : src r 2487 = r.page 9 * r.digit 183 := by
    rw [show (2487:Nat) = 183+256*9 by decide,src_tile _ _ _ (by decide),mul_comm]
  simp only [parentTerms76,aggregate_times,aggregate_many,parent,m2B_mul,sumRangeFE2_eq,hr]
  refine congrArg (fun x => r.col.seg.getD 0 0 * (r.page 9 * r.digit 183) * x) ?_
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have hs := state_route (125+j%4) (2485+j/4) (by omega) (by omega)
  rw [emit_eq eq t (2560*(125+j%4)+(2485+j/4)) _ _ _ len (by unfold live; omega) rfl hs,
    show 2560*(125+j%4)+(2485+j/4)=181+j/4+256*(1259+10*(j%4)) by omega,
    dst_tile _ _ _ (by omega),mix,mul_comm (make eq t).d0,mul_comm (make eq t).d1]
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
def prevTerms (r : Row) (l : Nat) (a b : FE2) :=
  (many 2037 fun i => times (src r (1+i)) (emit (2560*(125+l)+i) a b)) ++
  (many 31 fun i => times (src r (2438+i)) (emit (2560*(125+l)+2437+i) a b))
def msgTerms (r : Row) (l : Nat) (a b : FE2) :=
  many (if l < 14 then 2038 else 2037) fun i =>
    times (src r i) (emit (950272+17*i+l) a b)
def xTerms (r : Row) (l : Nat) (a b : FE2) :=
  many 449 fun i => times (src r (2038+i)) (emit (1015868+512*l+i) a b)
theorem prev_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 25) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (prevTerms (row p c) l a b) =
      mix (make eq t) a b * (previous (make eq t) (row p c)).read l := by
  rw [prevTerms,aggregate_append,aggregate_many,aggregate_many,
    previous_eq _ _ rfl rfl (table_eq _) (table_eq _) rfl _ hl,mul_add (mix (make eq t) a b),mul_sum,mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hr := state_route (125+l) i (by omega) (by omega)
    rw [aggregate_times,emit_eq eq t (2560*(125+l)+i) _ _ _ len (by unfold live; omega) rfl hr]
    ac_rfl
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hr := state_route (125+l) (2437+i) (by omega) (by omega)
    rw [Nat.add_assoc (2560*(125+l)) 2437 i,aggregate_times,
      emit_eq eq t (2560*(125+l)+(2437+i)) _ _ _ len (by unfold live; omega) rfl hr]
    ac_rfl
theorem msg_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 17) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (msgTerms (row p c) l a b) =
      mix (make eq t) a b * (messageFast (make eq t) (row p c)).read l := by
  rw [msgTerms,aggregate_many,
    message_eq eq t p c len l hl,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : 17*i+l < 34643 := by
    have hh := mem_range.mp hi
    split at hh <;> omega
  rw [aggregate_times,
    emit_eq eq t (538602+17*i+l) _ _ _ len (by unfold live; omega) (by omega) (stream_route l i hl h)]
  ac_rfl
theorem x_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 17) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (xTerms (row p c) l a b) =
      mix (make eq t) a b * inputX (make eq t) (row p c) l := by
  rw [xTerms,aggregate_many,input_eq _ _ _ _ _ len hl,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [aggregate_times,
    emit_eq eq t (573842+450*l+i) _ _ _ len (by unfold live; omega) (by omega) (input_route l i hl h)]
  ac_rfl
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
namespace Sponge
def layerTerms (r : Row) (top : Bool) :=
  let start := if top then 0 else 1
  many 25 fun l =>
    let a := r.col.left.getD l 0
    let b := r.col.right.getD l 0
    let states := many (6-start) fun m =>
      times (r.col.seg.getD (m+start) 0) (stateTerms r (25*m+l) a b)
    let carry := if top then [] else
      times (r.col.seg.getD 0 0) (prevTerms r l a b ++
        if l < 17 then msgTerms r l a b ++ xTerms r l a b else [])
    states ++ carry
theorem layer_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow) (top : Bool)
    (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (layerTerms (row p c) top) =
      layer (make eq t) (row p c) top := by
  let v := make eq t
  let r := row p c
  let start := if top then 0 else 1
  have st (l : Nat) (hl : l < 25) (a b : FE2) :
      aggregate (Bridge.bank eq t).read (many (6-start) fun m =>
        times (r.col.seg.getD (m+start) 0) (stateTerms r (25*m+l) a b)) =
      mix v a b * sumRangeFE2 (6-start) (fun m =>
        m2B (r.col.seg.getD (m+start) 0) ((state v r).read (25*m+l))) := by
    rw [aggregate_many,sumRangeFE2_eq,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have := mem_range.mp hm
    unfold r v
    rw [aggregate_times,state_terms_eq _ _ _ _ _ _ _ (by omega) len,m2B_mul]
    ac_rfl
  have nil : aggregate (Bridge.bank eq t).read [] = 0 := rfl
  rw [layer_spec]
  simp only [laneSum,layerTerms,laneCoefficient_eq]
  rw [aggregate_many,sumRangeFE2_eq]
  refine sum_congr rfl fun l hl => ?_
  have h := mem_range.mp hl
  unfold r v start at st
  rw [aggregate_append,st l h,laneState_eq _ _ _ _ _ h,m2B_mul,mul_add]
  cases top
  · simp only [Bool.false_eq_true,↓reduceIte,aggregate_times,aggregate_append,
      prev_terms_eq _ _ _ _ _ _ _ h len,m2B_mul,mix]
    by_cases small : l < 17
    · simp only [small,ite_true,aggregate_append,msg_terms_eq _ _ _ _ _ _ _ small len,
        x_terms_eq _ _ _ _ _ _ _ small len,mix]
      ring
    · simp only [small,↓reduceIte,nil,add_zero]
      ring
  · simp only [↓reduceIte,nil,mix,m2B_mul,mul_zero]
def partTerms (e : EndpointPair) :=
  times e.scale (layerTerms e.bottom false ++ parentTerms76 e.bottom e.parentWeights ++
    times e.mu (layerTerms e.top true))
theorem part_eq (eq : Equation) (t : Nat) (e : EndpointPair)
    (bot : ∃ p c, e.bottom = row p c) (top : ∃ p c, e.top = row p c)
    (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (partTerms e) = part (make eq t) e := by
  obtain ⟨p,c,h⟩ := bot
  obtain ⟨q,d,g⟩ := top
  simp only [partTerms,part,aggregate_times,aggregate_append,m2B_mul,h,g,
    layer_eq _ _ _ _ _ len,parent_eq _ _ _ _ len]
theorem endpoints_rows (r : Result) (k : Nat) :
    let e := (endpoints r).read k
    (∃ p c, e.bottom = row p c) ∧ (∃ p c, e.top = row p c) := by
  simp only [endpoints,endpointsWith,Array.getElem_ofFn]
  exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩
end Sponge
def spongeTerms (r : Result) :=
  Sponge.many 32 fun k => Sponge.partTerms ((Sponge.endpoints r).read k)
theorem sponge_eq (r : Result) (eq : Equation) (len : eq.alphas.size = 12) :
    sponge r eq = Bridge.project eq (spongeTerms r) := by
  rw [← Bridge.fastProject_eq]
  simp only [sponge,fastProject,FaceTwist.applyTwist_eq]
  refine congrArg (fun f => sumFour f eq.lambda dualCoordinates.2.2) (funext fun t => ?_)
  rw [spongeTerms,Sponge.aggregate_many,sumRangeFE2_eq]
  refine congrArg (twist ((4-t)%4)) (sum_congr rfl fun k _ => ?_)
  exact (Sponge.part_eq _ _ _ (Sponge.endpoints_rows r k).1 (Sponge.endpoints_rows r k).2 len).symm
end
end Trial.Entry.Capture
end
end
section
namespace Trial.Entry.Capture.Tile
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
theorem digit_page (u : Split) (w j i : Nat) (h : i < w) :
    atIndex u w (i+w*j) = u.digit i * u.page j := by
  rw [atIndex,m2B_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
      Nat.add_mul_div_left _ _ (by omega : 0 < w),Nat.div_eq_of_lt h,Nat.zero_add]
theorem rect_eq (u v : Split) (w d pages m : Nat) (hw : 0 < w) (hm : w ≤ m) :
    rect u v (prepareGather w u.digit) (prepareGather m v.digit) w d pages =
      ∑ i ∈ range (w*pages), atIndex u w i * atIndex v w (d+i) := by
  have hoff := Nat.mod_lt d hw
  have hd := Nat.mod_add_div d w
  rw [sum_range_mulW]
  dsimp only [rect]
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  simp only [m2B_mul,sumRangeFE2_eq,Nat.zero_add]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => lhs; arg 1; rw [show w = (w-d%w)+d%w by omega]
  rw [sum_range_add,mul_add,sum_mul,sum_mul,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [digit_page u w j i (by omega),show d+(i+w*j)=d%w+i+w*(d/w+j) by
      rw [Nat.mul_add]; omega,digit_page v w _ _ (by omega)]
    ac_rfl
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [digit_page u w j _ (by omega),show d+(w-d%w+i+w*j)=i+w*(d/w+j+1) by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega,digit_page v w _ _ (by omega)]
    ac_rfl
set_option maxHeartbeats 550000 in
theorem segment_eq (u : Split) (v : Sponge.View) (s d n : Nat)
    (hp : ∀ i, v.low i = v.low (i%256))
    (hv : v.mirror = prepareGather 512 v.low) :
    segment (scalarRow u) v s d n =
      ∑ i ∈ range n, atIndex u 256 (s+i) * atIndex ⟨v.low,v.high⟩ 256 (d+i) := by
  have run (a b k : Nat) (hk : a%256+k ≤ 256) :
      Sponge.shifted v (scalarRow u) a b k =
      ∑ i ∈ range k, atIndex u 256 (a+i) * atIndex ⟨v.low,v.high⟩ 256 (b+i) := by
    rw [Sponge.shifted_eq v _ hp hv rfl _ _ _ hk]
    simp only [Sponge.src,Sponge.dst,atIndex,m2B_mul,scalarRow]
  let a := min n ((256-s%256)%256)
  let m := (n-a)/256
  have ha : a ≤ n := min_le_left _ _
  have hm : a + 256*m ≤ n := by unfold m; omega
  conv_rhs => lhs; arg 1; rw [show n = a+256*m+(n-(a+256*m)) by omega]
  rw [sum_range_add,sum_range_add]
  simp only [segment,Nat.mul_comm _ 256]
  rw [run s d a (by unfold a; omega),
    run (s+(a+256*m)) (d+(a+256*m)) (n-(a+256*m)) (by unfold m a; omega)]
  apply congrArg₂ (· + ·)
  congr 1
  by_cases h : m = 0
  · simp [show (n-min n ((256-s%256)%256))/256 = 0 from h,h]
  · have align : (s+a)%256 = 0 := by unfold m a at *; omega
    dsimp only [scalarRow]
    rw [ite_eq_right h,hv,rect_eq _ ⟨v.low,v.high⟩ 256 _ _ 512 (by decide) (by decide)]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_assoc d,← Nat.add_assoc s]
    simp only [atIndex,Nat.add_mod (s+a) i,align,Nat.zero_add,Nat.mod_mod,
      show (s+a+i)/256=(s+a)/256+i/256 by omega]
    rfl
  simp only [Nat.add_assoc]
theorem point_eq (x : List FE2) (b : Nat) (h : b ≤ x.length) (i : Nat) :
    atIndex (splitPoint b x) (2^b) i = eqAtFB x i := by
  have hw : (x.take b).length = b := by simp [h]
  have hs := eqAtF_append (x.take b) (x.drop b) i
  rw [List.take_append_drop,eqAtF_mod (x.take b),hw] at hs
  simp only [atIndex,splitPoint,Bridge.lookup_eq,m2B_mul,eqAtFB_eq]
  exact hs.symm
theorem spans_sum (f : Nat → FE2) (x : List FE2) (ss : List Span) :
    aggregate f (ss.flatMap (termsAt (source x).read)) =
      (ss.map fun s => aggregate f (termsAt (source x).read s)).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.flatMap_cons,Sponge.aggregate_append,ih,List.map_cons,List.sum_cons]
set_option maxHeartbeats 550000
theorem scale_sum (a : FE2) (l : List FE2) : a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.sum_cons,List.map_cons,mul_add,ih]
theorem read_rebase (x : List FE2) (s : Nat) (hs : s%256 = 60) (i : Nat) :
    let u := scalarRow (splitPoint 8 x)
    Sponge.read16 (rebase (scalarGroups x u) s) (2048+i) = Sponge.src u (s+4+i) := by
  let u := scalarRow (splitPoint 8 x)
  have he : Sponge.read16 (rebase (scalarGroups x u) s) (2048+i) =
      Sponge.read16 (scalarGroups x u) (s+4+i) := by
    simp only [Sponge.read16,rebase,
      show (2048+i)%16 = (s+4+i)%16 by omega,
      show (s+4)/16+((2048+i)/16-128) = (s+4+i)/16 by omega]
  dsimp only
  rw [he,scalarGroups,Sponge.read16_eq]
  simp only [Sponge.src,u,scalarRow,splitPoint,Bridge.lookup_eq]
set_option maxHeartbeats 850000 in
theorem shortSegment_eq (eq : Equation) (t : Nat) (x : List FE2) (len : eq.alphas.size = 12)
    (s d n : Nat) :
    let u := scalarRow (splitPoint 8 x)
    let v := Sponge.make eq t
    shortSegment u (scalarGroups x u) v s d n = segment u v s d n := by
  let u := scalarRow (splitPoint 8 x)
  let v := Sponge.make eq t
  dsimp only [shortSegment]
  split
  · next h =>
      have hp := fun i => Sponge.low_periodic eq t i len
      have hm := Sponge.aligned_eq (rebase (scalarGroups x u) s) v.input rfl rfl rfl rfl
        (d+4) h.2.2.1 h.2.2.2
      simp only [read_rebase x s h.2.1,Sponge.dest16,u,v] at hm
      rw [segment_eq _ _ _ _ _ hp rfl,
        Sponge.shifted_eq _ _ hp rfl rfl _ _ _ (by omega),hm,
        Sponge.shifted_eq _ _ hp rfl rfl _ _ _ (by omega)]
      conv_rhs => lhs; arg 1; rw [show n = 4+432+13 by omega]
      rw [sum_range_add,sum_range_add]
      simp only [Sponge.src,Sponge.dst,scalarRow,atIndex,m2B_mul,show (436:Nat)=4+432 by decide,Nat.add_assoc]
  · rfl
theorem scalars_eq (eq : Equation) (t : Nat) (x : List FE2) (hx : 8 ≤ x.length)
    (len : eq.alphas.size = 12) (ok : regular = true) :
    scalars (scalarRow (splitPoint 8 x)) (scalarGroups x (scalarRow (splitPoint 8 x))) (Sponge.make eq t) =
      aggregate (Bridge.bank eq t).read (typedTerms x) := by
  rw [typedTerms,spans_sum,scalars,m2B_mul,scale_sum]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro s hs
  have good := List.all_eq_true.mp ok s hs
  dsimp only [Function.comp_def]
  rw [shortSegment_eq eq t x len,segment_eq _ _ _ _ _ (fun i => Sponge.low_periodic eq t i len) rfl,mul_sum,termsAt,← Sponge.many,Sponge.aggregate_many]
  refine sum_congr rfl fun j hj => ?_
  have h := of_decide_eq_true (List.all_eq_true.mp good j (List.mem_range.mpr (mem_range.mp hj)))
  rw [show (256:Nat) = 2^8 by decide,point_eq _ _ hx,source_eq,wordTerms,← Sponge.emit,
    Sponge.emit_eq eq t (start s+j) _ _ _ len h.1 h.2.1 h.2.2]
  simp only [atIndex,m2B_mul,Sponge.mix,Sponge.dst]
  ring
theorem plane_bank (eq : Equation) (t i : Nat) (len : eq.alphas.size = 12) (hi : i < 16384) :
    let v := Sponge.make eq t
    atIndex ⟨fun j => (if j%2 = 0 then v.d0 else v.d1) * (v.low (j/2)),v.high⟩
      512 (4*290746+i) = (Bridge.bank eq t).read (planeStart+i) := by
  let n := 2*290746+i/2
  have route : Bridge.route ((planeStart/2+i/2)/2) = some (Bridge.slot (n/2)) := by
    rw [show (planeStart/2+i/2)/2 = (planeStart+i)/4 by unfold planeStart; omega,
      plane_route hi,show n/2=290746+i/4 by unfold n;omega]
  have h := Sponge.limb_bank eq t n (planeStart/2+i/2) (i%2) len
    (by unfold n live;omega) (by omega) (by unfold n planeStart;omega) route
  rw [show 2*(planeStart/2+i/2)+i%2 = planeStart+i by unfold planeStart;omega] at h
  dsimp only
  simp only [← h,Sponge.limb,atIndex,m2B_mul,Sponge.low_periodic eq t n len]
  rw [show (4*290746+i)%512%2=i%2 by omega,show (4*290746+i)%512/2=n%256 by unfold n;omega,
     show (4*290746+i)/512=n/256 by unfold n;omega,mul_assoc]
theorem plane_sum (f : Nat → FE2) (g : Nat → FE2) (n : Nat) :
    aggregate f ((List.range n).map fun i => (planeStart+i,g i)) =
      ∑ i ∈ range n, g i * f (planeStart+i) := by
  induction n with
  | zero => simp [aggregate]
  | succ n ih =>
    rw [List.range_succ,List.map_append,Sponge.aggregate_append,ih,sum_range_succ]
    simp only [List.map_cons,List.map_nil,aggregate_cons,show aggregate f [] = 0 by rfl,add_zero]
set_option maxHeartbeats 850000 in
theorem planeBlock (v : Sponge.View) (a : List FE2) (ha : 9 ≤ a.length)
    (hd : v.d0 = 1+v.d1) (hl : v.low = eqAtFB v.stateLow)
    (j : Nat) :
    let b := v.d1 :: v.stateLow
    digitPair 3 a b *
      (atIndex (splitPoint 6 (a.drop 3)) 64 j *
       atIndex ⟨(Sponge.table (b.drop 3)).read,v.high⟩ 64 (145373+j)) =
    ∑ i ∈ range 8, eqAtFB a (i+8*j) *
      atIndex ⟨fun z => (if z%2 = 0 then v.d0 else v.d1) * (v.low (z/2)),v.high⟩
        512 (4*290746+(i+8*j)) := by
  let b := v.d1 :: v.stateLow
  have hw : 6 ≤ (a.drop 3).length := by simp; omega
  have h := Placement.lowPair_eq id (fun _ _ => rfl) 3 j ((145373+j)%64) a b
  simp only [id_eq,show (2:Nat)^3=8 by decide] at h
  dsimp only
  rw [digitPair_eq,show (64:Nat) = 2^6 by decide,point_eq _ _ hw]
  simp only [atIndex,m2B_mul,Sponge.table_eq,eqAtFB_eq,← mul_assoc,show (2:Nat)^6=64 by decide]
  rw [← mul_assoc] at h
  rw [← h,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  let n := 4*290746+(i+8*j)
  have he : n%512 = i+8*((145373+j)%64) := by unfold n;omega
  have hm : n/512 = (145373+j)/64 := by unfold n;omega
  rw [he,hm,hl,eqAtFB_eq,show b = v.d1 :: v.stateLow by rfl,eqAtF_succ,hd]
  by_cases e : (i+8*((145373+j)%64))%2 = 1
  · rw [ite_eq_left e,ite_eq_right (by omega : ¬(i+8*((145373+j)%64))%2 = 0)]
    ac_rfl
  · rw [ite_eq_right e,ite_eq_left (by omega : (i+8*((145373+j)%64))%2 = 0)]
    ac_rfl
set_option maxHeartbeats 850000 in
theorem planeRect_eq (u v : Split) :
    planeRect (prepareGather 64 u.digit) (prepareGather 64 v.digit)
      (prepareGather 32 u.page) (prepareGather 33 fun i => v.page (145373/64+i)) =
    rect u v (prepareGather 64 u.digit) (prepareGather 64 v.digit) 64 145373 32 := by
  dsimp only [planeRect,rect]
  rw [gather_sum 32 33 _ _ 0 0 32 (by decide) (by decide),
      gather_sum 32 33 _ _ 0 1 32 (by decide) (by decide)]
  simp only [sumRangeFE2_eq,m2B_mul,mul_sum,← sum_add_distrib,Nat.zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [show 145373/64+(1+i) = 145373/64+i+1 by omega]
  ring
set_option maxHeartbeats 550000 in
theorem bitPlanes_eq (eq : Equation) (t : Nat) (r : Result) (hx : 9 ≤ r.core.wire.ry.length)
    (len : eq.alphas.size = 12) :
    bitPlanes (rows r) (planeDigits (rows r)).read (Sponge.make eq t) =
      aggregate (Bridge.bank eq t).read (planeTerms r) := by
  simp only [bitPlanes,planeDigits,Array.getElem_ofFn]
  rw [planeTerms_eq,plane_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hw : 9 ≤ ((r.core.wire.ry.take 14).map (invFrobFE2 k.val)).length := by simp [hx]
  have low : (Sponge.make eq t).low = eqAtFB (Sponge.make eq t).stateLow := by
    simp only [Sponge.make,Sponge.table_eq]
  let v := Sponge.make eq t
  let dst : Split := ⟨(Sponge.table ((v.d1 :: v.stateLow).drop 3)).read,v.high⟩
  rw [planeRect_eq ((rows r).getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩)).2.2 dst]
  simp only [m2B_mul,rect_eq _ _ _ _ _ 64 (by decide : 0 < 64) (by decide)]
  generalize he : (rows r).getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩) = u
  rw [Array.getD_eq_getD_getElem?,rows,Array.getElem?_ofFn,dite_eq_left k.isLt] at he
  rw [← he]
  simp only [
    Option.getD_some,powerRows_eq,Array.map_ofFn,Function.comp_def,planeWeight_eq,Array.toList_map,
    m2B_mul,planeFactor]
  conv_rhs => rw [show (16384:Nat) = 8*(64*32) by decide,sum_range_mulW]
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [mul_assoc,planeBlock _ _ hw rfl low,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [plane_bank _ _ _ len (by omega)]
  simp only [mul_assoc]
theorem linkBank_eq (eq : Equation) (t : Nat) (len : eq.alphas.size = 12) :
    linkBank (Sponge.make eq t) = (Bridge.bank eq t).read := by
  funext n
  unfold linkBank
  cases h : Bridge.rank (n/4) with
  | none => simp [Bridge.bank,Bridge.route,h]
  | some i =>
    have hi := (Bridge.physical_rank h).1
    let j := 2*i+n/2%2
    have hr : Bridge.route ((n/2)/2) = some (Bridge.slot (j/2)) := by
      rw [show (n/2)/2=n/4 by omega,Bridge.route,h,show j/2=i by unfold j;omega]
      rfl
    have hx := Sponge.limb_bank eq t j (n/2) (n%2) len (by unfold j;omega)
      (by omega) (by unfold j;omega) hr
    rw [show 2*(n/2)+n%2=n by omega] at hx
    simp only [m2B_mul]
    exact hx
open Lvm6.Balanced
attribute [local irreducible] blocks
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
def unpackPairs (ts : PairBatch) :=
  ts.toList.foldl (fun out t => emitPair out t.1 t.2) #[]
theorem unpack_push (ts : PairBatch) (a : Nat) (w : FE2) :
    unpackPairs (ts.push (a,w)) = emitPair (unpackPairs ts) a w := by
  simp only [unpackPairs,Array.toList_push,List.foldl_append,List.foldl_cons,List.foldl_nil]
theorem unpack_pack (b : LinkFold.B) (cs : Array FE2) (scale : FE2)
    (ts : PairBatch) (ms : List Nat) :
    unpackPairs (packPairs b cs scale ts ms) =
      LinkFold.appendPairs b cs scale (unpackPairs ts) ms := by
  induction ms generalizing ts with
  | nil => rfl
  | cons m ms ih =>
    change unpackPairs (packPairs b cs scale (ts.push (moved76 b.addr[m]!,m2B scale cs[m]!)) ms) = _
    rw [ih,unpack_push,m2B_mul]
    rfl
theorem unpack_steps (l : Link) (rho : FE2) (ts : PairFrame) (bs : List LinkFold.B) :
    let s := bs.foldl (packStep l rho) ts
    (unpackPairs s.1,s.2) =
      bs.foldl (LinkFold.step l rho) (unpackPairs ts.1,ts.2) := by
  induction bs generalizing ts with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    dsimp only [packStep]
    rw [unpack_pack]
    rfl
theorem finish_eq (rho : FE2) (out : Array Bridge.Term) (s : Array Bridge.Term × FE2)
    (is : List Nat) :
    let t := is.foldl (packFinish rho) s
    (out ++ t.1,t.2) = is.foldl (LinkFold.finish rho) (out ++ s.1,s.2) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [packFinish,LinkFold.finish,emitWord,Array.append_push]
theorem unpack_link (l : Link) (rho : FE2) :
    linkTerms l rho = unpackPairs (packLink l rho).1 ++ (packLink l rho).2 := by
  rw [LinkFold.normalize]
  let s := blocks.toList.foldl (packStep l rho) (#[],1,rho)
  have he : (unpackPairs s.1,s.2) = LinkFold.frame l rho blocks.toList :=
    unpack_steps l rho (#[],1,rho) blocks.toList
  rw [← he]
  dsimp only [packLink]
  rw [unpack_push]
  have h := finish_eq rho (emitPair (unpackPairs s.1) (moved76 (accStart+88)) (rho*s.2.1))
    (#[],s.2.2) (List.range' 0 [:4].size)
  rw [Array.append_empty] at h
  exact (congrArg Prod.fst h).symm
theorem pair_weight (v : Sponge.View) (a : Nat) (hp : ∀ i, v.low i = v.low (i%256)) :
    pairWeight v (pairDigit v) a = wordWeight v a + yUnit * wordWeight v (a+1) := by
  unfold pairWeight
  dsimp only
  split
  · rename_i h
    have r (i : Nat) (lo : 393216 ≤ i) (hi : i < 547818) :
        wordWeight v i = v.low (i-9216) * v.high ((i-9216)/256) := by
      have hr : Bridge.rank (i/2) = some (192000+(i/2-196608)) := by
        rw [Bridge.rank,ite_eq_right (by omega),ite_eq_left (by omega)]
      simp only [wordWeight,hr,show 2*(192000+(i/2-196608))+i%2=i-9216 by omega,m2B_mul]
    rw [r a (by omega) (by omega),r (a+1) (by omega) (by omega),
      hp (a-9216),hp (a+1-9216),show (a+1-9216)%256=(a-9216)%256+1 by omega,
      show (a+1-9216)/256=(a-9216)/256 by omega]
    simp only [pairDigit,m2B_mul,add_mul,mul_assoc]
  · rw [m2B_mul]
theorem emit_word_value (v : Sponge.View) (ts : Array Bridge.Term) (a : Nat) (w : FE2) :
    aggregate (linkBank v) (emitWord ts a w).toList =
      aggregate (linkBank v) ts.toList +
        (v.d0 + FE2.ofK FK.x * v.d1) * (w * wordWeight v a) := by
  simp only [emitWord,Array.toList_push,Sponge.aggregate_append,aggregate_cons,
    show aggregate (linkBank v) [] = 0 by rfl,add_zero,linkBank,wordWeight,
    show 2*a/4=a/2 by omega,show (2*a+1)/4=a/2 by omega,
    show 2*a/2=a by omega,show (2*a+1)/2=a by omega,
    show 2*a%2=0 by omega,show (2*a+1)%2=1 by omega,↓reduceIte,Nat.one_ne_zero]
  cases h : Bridge.rank (a/2) <;> simp only [m2B_mul] <;> ring
theorem pair_induct {motive : PairBatch → Prop} (ts : PairBatch) (empty : motive #[])
    (push : ∀ ts t, motive ts → motive (ts.push t)) : motive ts := by
  obtain ⟨xs⟩ := ts
  induction xs using List.reverseRecOn with
  | nil => exact empty
  | append_singleton xs t ih =>
    rw [show (⟨xs ++ [t]⟩ : PairBatch) = (⟨xs⟩ : PairBatch).push t from
      Array.ext' (Array.toList_push (xs := (⟨xs⟩ : PairBatch)) (x := t)).symm]
    exact push ⟨xs⟩ t ih
theorem packed_sum (v : Sponge.View) (hp : ∀ i, v.low i = v.low (i%256)) (ts : PairBatch) :
    (v.d0 + FE2.ofK FK.x * v.d1) *
      ts.foldl (fun acc t => acc + t.2 * pairWeight v (pairDigit v) t.1) 0 =
      aggregate (linkBank v) (unpackPairs ts).toList := by
  induction ts using pair_induct with
  | empty => simp [unpackPairs,aggregate]
  | push ts t ih =>
    obtain ⟨a,w⟩ := t
    rw [Array.foldl_push,mul_add,ih,unpack_push,emitPair,emit_word_value,emit_word_value,
      pair_weight v a hp]
    ring
theorem packedLinkValue_eq (eq : Equation) (t : Nat) (len : eq.alphas.size = 12)
    (l : Link) (rho : FE2) :
    packedLinkValue (Sponge.make eq t) (packLink l rho) =
      aggregate (Bridge.bank eq t).read (linkTerms l rho).toList := by
  rw [unpack_link,Array.toList_append,Sponge.aggregate_append]
  simp only [packedLinkValue,Sponge.cache_eq,m2B_mul,
    packed_sum _ (fun i => Sponge.low_periodic eq t i len),linkBank_eq eq t len]
theorem sumFour_add (f g : Nat → FE2) (x y : FE2) :
    sumFour f x y + sumFour g x y = sumFour (fun k => f k + g k) x y := by
  apply FE2.toE2_injective
  simp only [FE2.toE2_add,sumFour_eq,mul_add,sum_add_distrib]
theorem lowerRow_eq : Sponge.lowerRow = Sponge.row := by
  funext x c
  simp only [Sponge.row,← Sponge.upperPadding_eq]
  rfl
theorem combined_eq (r : Result) (eq : Equation) :
    combined r eq = sponge r eq + Bridge.fastProject eq (physicalTerms r) := by
  unfold combined
  dsimp only
  split
  · rename_i h
    simp only [sponge,Sponge.joinedEndpoints_eq,lowerRow_eq,Sponge.edgePart_eq,Sponge.windowPart_eq eq _ h.1,Sponge.upperPart_eq,fastProject,physicalTerms,Sponge.aggregate_append,FaceTwist.applyTwist_eq,packedLinkValue_eq eq _ h.1,sumFour_add]
    refine congrArg (fun f => sumFour f eq.lambda dualCoordinates.2.2) (funext fun t => ?_)
    rw [scalars_eq _ _ _ (by have := h.2.1; omega) h.1 h.2.2,bitPlanes_eq _ _ _ h.2.1 h.1]
  · rfl
end Trial.Entry.Capture.Tile
namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
theorem projection_eq (r : Result) (eq : Equation) :
    projection r eq = withLink (fun x e => sponge x e + typed x e + planes x e) r eq := by
  simp only [projection,Tile.combined_eq,physicalTerms,withLink,typed,planes,Bridge.fastProject_eq,project_append,
    add_assoc]
end Trial.Entry.Capture
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Inner4Ary Packed674
open Trial.Entry.Opening
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
noncomputable def allTerms (r : Capture.Result) :=
  Capture.spongeTerms r ++ Capture.physicalTerms r
theorem projection_all (r : Capture.Result) (eq : Equation) (len : eq.alphas.size = 12) :
    Capture.projection r eq = Bridge.project eq (allTerms r) := by
  rw [Capture.projection,Capture.Tile.combined_eq,Capture.sponge_eq r eq len,Bridge.fastProject_eq,allTerms,
    Capture.project_append]
theorem stack_all (z : Idx → LeanVM.Parameters.E2) (r : Capture.Result) :
    BEEP.stackValue z (Bridge.placed (allTerms r)) =
      BEEP.stackValue z (Bridge.placed (Capture.spongeTerms r)) + Capture.physicalValue z r := by
  rw [allTerms,Capture.stack_append,Capture.stack_physical]
theorem accepted {template : DynamicMatrix.Template} {vk stmt : Digest}
    {pi : Proof} {L : Log} (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (verify template vk stmt pi).runLog L = some true) :
    ∃ o p s f t r v d tag a b, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      Unified.Terminal.Grid.Compact.CoefficientOk (DynamicMatrix.entries76 template p.left p.right)
        (DynamicMatrix.evaluate template p.left p.right) ∧
      Capture.shared (DynamicMatrix.evaluate template p.left p.right) f t.acc.reverse =
        some (r,[]) ∧ Capture.shape r ∧
      Opening.Trace.Run L (Capture.target stmt f r) (s.cap,s.samples)
        (initialCursor o t.st) v d a b ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ x ∈ v.samples, terminalCheck x (Columns14.Reader.tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      (rows v d tag (fun e => e.alphas.size == 12 && e.poly.size == 128 &&
        Capture.projection r e == e.required)).runLog L = some true ∧
      BEEP.frontWeight (Bridge.placed (allTerms r))
        v.eq.lambda.toE2 (Opening.Trace.view a b v) = v.eq.required.toE2 := by
  rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final] at ok
  obtain ⟨o,p,s,f,t,r,v,d,tag,ho,hp,hf,tr,hr,good,hs,len,n,high,tests,mem,same,rows,sz,_,he⟩ :=
    Capture.accepted (m := DynamicMatrix.evaluate template) (proj := Capture.projection) ok
  obtain ⟨a,b,run⟩ := Opening.Trace.run (v:=v) (target:=Capture.target stmt f r)
    (initial:=(s.cap,s.samples)) (c:=initialCursor o t.st) hs
  refine ⟨o,p,s,f,t,r,v,d,tag,a,b,ho,hp,hf,tr,DynamicMatrix.evaluate_ok template p.left p.right,
    hr,good,run,len,n,high,tests,mem,same,rows,?_⟩
  rw [← he,projection_all r v.eq sz,run.front]
end Trial.Entry.Public
end
