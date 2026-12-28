import SparsePack018
import PackedClaim
import Subfield32TwinVTwBFast

section ScopeUnifiedDot
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev Projection := List FE2 → List FE2 → Array FE2 → FE2

def projectDot (f : List FE2 → FE2) : Projection :=
  fun lo hi vs => sumRangeFE2 128 fun j =>
    f (lo ++ cubePtF 7 j ++ hi) * vs.getD j 0

theorem projectDot_eq (f : List FE2 → FE2) (lo hi : List FE2) (vs : Array FE2) :
    projectDot f lo hi vs = dot7 f lo hi vs.toList := by
  simp only [projectDot,sumRangeFE2_eq,dot7,sumR_eq_sum',Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD,Array.getElem?_toList]

theorem dot7_add (a b : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => a x + b x) lo hi s = dot7 a lo hi s + dot7 b lo hi s := by
  simp only [dot7,sumR_eq_sum',add_mul,sum_add_distrib]

theorem dot7_scale (t : FE2) (a : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => t * a x) lo hi s = t * dot7 a lo hi s := by
  simp only [dot7,sumR_eq_sum',mul_sum,mul_assoc]

private theorem pair_at (a b : FClaim) (r : FE2) (pt : List FE2) :
    (batchF r [a,b]).f pt = a.f pt + r * b.f pt := by
  change 0 + 1 * a.f pt + (1 * r) * b.f pt = _
  rw [zero_add,one_mul,one_mul]

private theorem ring_dot (fb : FrobBundleF32) (f g lo hi s : List FE2) :
    dot7 (frobCombineF fb f g).f lo hi s =
      ∑ i : Fin 4, ∑ j : Fin 8, f.getD i.val 0 * g.getD j.val 0 *
        dot7 (fb.claims ⟨8*i.val+j.val, by omega⟩).f lo hi s := by
  simp only [dot7,sumR_eq_sum',frobCombineF,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- Construct the 32 conjugate projections once, outside both the seven-bit
    cube and the four projection twists. Each closure can retain its own
    transformed point and lane table, independent of the evaluation point. -/
def batchDot (scalar : Projection) (parts : Fin 32 → Projection)
    (out : (List FE2 × List FE2) × FE2) : Dot7 :=
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, parts k)
  fun lo hi _ vs =>
    scalar lo hi vs + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 lo hi vs)

theorem batchDot_eq (sc : FClaim) (fb : FrobBundleF32)
    (out : (List FE2 × List FE2) × FE2)
    (scalar : Projection) (parts : Fin 32 → Projection)
    (lo hi : List FE2) (vs : Array FE2)
    (hs : scalar lo hi vs = dot7 sc.f lo hi vs.toList)
    (hp : ∀ k, parts k lo hi vs = dot7 (fb.claims k).f lo hi vs.toList) :
    batchDot scalar parts out lo hi vs.toList vs =
      dot7 (claimOfBHF fb [sc] out).f lo hi vs.toList := by
  have pair : (claimOfBHF fb [sc] out).f =
      fun x => sc.f x + out.2 * (frobCombineF fb out.1.1 out.1.2).f x := by
    funext x
    exact pair_at _ _ _ _
  rw [pair,dot7_add,dot7_scale,ring_dot]
  simp only [batchDot,Array.getElem_ofFn,hs,hp]
  refine congrArg (_ + ·) (congrArg (_ * ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  rw [show (8*i.val+j.val)/8 = i.val by omega,show (8*i.val+j.val)%8 = j.val by omega]

def dotOpt (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) : Dot7 :=
  let fb := bundleOpt sp o μ ts
  batchDot (projectDot (scalarOpt x o).f) (fun k => projectDot (fb.claims k).f) (ringOutB1F ds)

theorem dotOpt_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (_hlo : lo.length = 8) (_hhi : hi.length = 6) :
    dotOpt x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList :=
  batchDot_eq (scalarOpt x o) (bundleOpt sp o μ ts) (ringOutB1F ds)
    (projectDot (scalarOpt x o).f)
    (fun k => projectDot ((bundleOpt sp o μ ts).claims k).f)
    lo hi vs (projectDot_eq _ lo hi vs) (fun _ => projectDot_eq _ lo hi vs)

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDot

section ScopeUnifiedDotState
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem cube_bits : ∀ (k j : Nat), cubePtF k j = (bitsF j k : List FE2)
  | 0, _ => rfl
  | k+1, j => by
    rw [cubePtF,List.ofFn_succ,bitsF]
    congr 1
    · simp only [Fin.val_zero,Nat.testBit_zero]
      by_cases h : j%2 = 1 <;> simp [h]
    · rw [← cube_bits k (j/2),cubePtF]
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Fin.val_succ,Nat.testBit_succ]

/-- The seven middle Boolean address bits select exactly one entry of
    the terminal polynomial. This works even for a short coefficient array. -/
theorem dot_at (lo hi : List FE2) (vs : Array FE2) (a : Nat) :
    dot7 (fun p => eqAtF p a) lo hi vs.toList =
      eqAtF lo a * eqAtF hi (a/2^lo.length/128) * vs.getD (a/2^lo.length%128) 0 := by
  let q := a/2^lo.length
  have he (j : Nat) (hj : j < 128) :
      eqAtF (lo ++ cubePtF 7 j ++ hi) a = eqAtF lo a *
        ((if q%128 = j then 1 else 0)*eqAtF hi (q/128)) := by
    rw [List.append_assoc,cube_bits,eqAtF_append,eqAtF_append,bitsF_length,
      eqAtF_mod (bitsF j 7) _,bitsF_length,
      eqAtF_bitsF_lt (m:=7) hj (Nat.mod_lt _ (by decide : 0 < 2^7)),show (2:Nat)^7 = 128 by decide]
  rw [dot7,sumR_eq_sum',sum_eq_single (q%128)]
  · rw [he _ (Nat.mod_lt _ (by decide)),ite_eq_left rfl,one_mul]
    simp only [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,Array.getElem?_toList,q]
  · intro j hj hn
    rw [he _ (mem_range.mp hj),ite_eq_right (Ne.symm hn),zero_mul,mul_zero,zero_mul]
  · exact fun hn => absurd (mem_range.mpr (Nat.mod_lt q (by decide : 0 < 128))) hn

def pageDot (hi : List FE2) (vs : Array FE2) (page : Nat) :=
  eqAtFB hi (page/128) * vs.getD (page%128) 0

def stateDot (r lo hi : List FE2) (vs : Array FE2) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := repeated r * eqAtFB lo 127
  let rh := r.drop 7
  fun l =>
    low * sumRangeFE2 20 (fun j => eqAtFB rh j * pageDot hi vs (20*l+j)) +
    tail * pageDot hi vs (20*l+19)

theorem dot_sum (n : Nat) (f : Nat → List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun p => ∑ i ∈ range n, f i p) lo hi s =
      ∑ i ∈ range n, dot7 (f i) lo hi s := by
  simp only [dot7,sumR_eq_sum',sum_mul]
  rw [sum_comm]

theorem dot_page (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 7)
    (u page : Nat) (hu : u < 128) :
    dot7 (fun p => eqAtF p (u+128*page)) lo hi vs.toList =
      eqAtF lo u * pageDot hi vs page := by
  rw [dot_at,eqAtF_mod lo (u+128*page),hlo,show (2:Nat)^7 = 128 by decide,
    show (u+128*page)%128 = u by omega,show (u+128*page)/128 = page by omega,
    pageDot, eqAtFB_eq,mul_assoc]

theorem stateDot_eq (r lo hi : List FE2) (vs : Array FE2) (l : Nat) (hlo : lo.length = 7) :
    stateDot r lo hi vs l = dot7 (fun p => stateLane r p l) lo hi vs.toList := by
  have blocksDot : dot7 (fun p => blocks r p l) lo hi vs.toList =
      lowPair id 7 r lo * sumRangeFE2 20 (fun j => eqAtFB (r.drop 7) j * pageDot hi vs (20*l+j)) := by
    simp only [blocks_eq,eqAtFB_eq]
    rw [dot_sum 2560 (fun x p => eqAtF r x * eqAtF p (l*rows+x)),
      show 2560 = 2^7*20 by decide,sum_range_mulW,sumRangeFE2_eq,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h := lowPair_eq id (fun _ _ => rfl) 7 j 0 r lo
    simp only [id_eq,Nat.mul_zero,add_zero, List.drop_eq_nil_of_le (le_of_eq hlo),
      eqAtF_nil,mul_one] at h
    rw [← mul_assoc, ← h, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [dot7_scale,show l*rows+(u+2^7*j) = u+128*(20*l+j) by unfold rows; omega,
      dot_page _ _ _ hlo _ _ (mem_range.mp hu),mul_assoc]
  simp only [stateLane,eqAtFB_eq]
  rw [dot7_add,blocksDot,dot7_scale,
    show l*rows+2559 = 127+128*(20*l+19) by unfold rows; omega,
    dot_page _ _ _ hlo _ _ (by decide)]
  simp only [stateDot,eqAtFB_eq,mul_assoc]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotState

section ScopeUnifiedDotInput
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000


/-- The carry out of a seven-bit digit has at most step+1 possible
    values. Cache the contribution of the high digit for each carry. -/
def strideDot (r lo hi : List FE2) (vs : Array FE2) (a step : Nat) : FE2 :=
  let rh := r.drop 7
  let rl := r.take 7
  let carries := Array.ofFn fun q : Fin (step+1) =>
    sumRangeFE2 16 fun t => eqAtFB rh t * pageDot hi vs (a/128+q.val+step*t)
  sumRangeFE2 128 fun u =>
    let w := a+step*u
    eqAtFB rl u * eqAtFB lo (w%128) * carries.getD (w/128-a/128) 0

theorem strideDot_eq (r lo hi : List FE2) (vs : Array FE2) (a step : Nat)
    (hr : 7 ≤ r.length) (hlo : lo.length = 7) :
    strideDot r lo hi vs a step =
      dot7 (fun p => stride r p a step 11) lo hi vs.toList := by
  simp only [stride_eq, strideDot, sumRangeFE2_eq,eqAtFB_eq]
  rw [dot_sum (2^11) (fun x p => eqAtF r x * eqAtF p (a+step*x)),
    show (2:Nat)^11 = 128*16 by decide,sum_range_mulW,sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have h := mem_range.mp hu
  have hm := Nat.mul_le_mul_left step (show u ≤ 127 by omega)
  have hc : (a+step*u)/128-a/128 < step+1 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn, dite_eq_left hc,Option.getD_some,
    show a/128+((a+step*u)/128-a/128) = (a+step*u)/128 by omega,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have ha : a+step*(u+128*t) = (a+step*u)%128+128*((a+step*u)/128+step*t) := by
    rw [mul_add 128,← add_assoc, Nat.mod_add_div]
    ring
  rw [dot7_scale,← eq_ysplit r 7 (u+128*t) hr,show (2:Nat)^7 = 128 by decide,
    show (u+128*t)%128=u by omega,show (u+128*t)/128=t by omega,ha,
    dot_page _ _ _ hlo _ _ (Nat.mod_lt _ (by decide))]
  ac_rfl

/-- All 17 signature lanes share the same four low-address windows. -/
def sigDot (r lo hi : List FE2) (vs : Array FE2) : Nat → FE2 :=
  let cache := Array.ofFn fun q : Fin 4 =>
    sumRangeFE2 449 fun i => if (60+i)/128 = q.val then
      eqAtFB r (2052+i) * eqAtFB lo ((60+i)%128) else 0
  fun l => ∑ q : Fin 4, cache[q.val]'(by simp [cache]) * pageDot hi vs (7936+4*l+q.val)

theorem sigDot_eq (r lo hi : List FE2) (vs : Array FE2) (l : Nat) (hlo : lo.length = 7) :
    sigDot r lo hi vs l = dot7 (fun p => pairedRun 32 r p 2052 (xAddr 0 l) 449) lo hi vs.toList := by
  simp only [pairedRun_eq]
  change sigDot r lo hi vs l =
    dot7 (fun p => sumRangeFE2 449 (fun i => eqAtFB r (2052+i)*eqAtFB p (xAddr 0 l+i))) lo hi vs.toList
  simp only [sigDot,sumRangeFE2_eq,eqAtFB_eq,Array.getElem_ofFn,sum_mul]
  rw [sum_comm,dot_sum 449 (fun i p => eqAtF r (2052+i)*eqAtF p (xAddr 0 l+i))]
  refine sum_congr rfl fun i hi' => ?_
  have h := mem_range.mp hi'
  rw [sum_eq_single (⟨(60+i)/128,by omega⟩ : Fin 4)]
  · simp only [↓reduceIte]
    rw [dot7_scale,show xAddr 0 l+i = (60+i)%128 + 128*(7936+4*l+(60+i)/128) by
      unfold xAddr xBase; omega, dot_page _ _ _ hlo _ _ (Nat.mod_lt _ (by decide)),mul_assoc]
  · intro j _ hn
    rw [ite_eq_right (show (60+i)/128 ≠ j.val from fun he => hn (Fin.ext he.symm)),zero_mul]
  · simp

def gather (lo hi : List FE2) (vs : Array FE2) (a : Nat) :=
  eqAtFB lo a * pageDot hi vs (a/128)

theorem gather_eq (lo hi : List FE2) (vs : Array FE2) (a : Nat) (hlo : lo.length = 7) :
    gather lo hi vs a = dot7 (fun p => eqAtFB p a) lo hi vs.toList := by
  simp only [gather,pageDot,eqAtFB_eq,dot_at,hlo,mul_assoc]
  rfl

def readDot (lo hi : List FE2) (vs : Array FE2) : Read → FE2
  | .tap i => gather lo hi vs i
  | .const _ => 0
  | .add a b => readDot lo hi vs a + readDot lo hi vs b

theorem readDot_eq (lo hi : List FE2) (vs : Array FE2) (a : Read) (hlo : lo.length = 7) :
    readDot lo hi vs a = dot7 (fun p => a.linear p) lo hi vs.toList := by
  induction a with
  | tap i => exact gather_eq lo hi vs i hlo
  | const _ => simp [readDot,Read.linear,dot7,sumR_eq_sum']
  | add a b ha hb => simp only [readDot,Read.linear,ha,hb,dot7_add]

theorem dot7_sub (a b : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => a x - b x) lo hi s = dot7 a lo hi s - dot7 b lo hi s := by
  simp only [dot7,sumR_eq_sum',sub_mul,sum_sub_distrib]

def inputDot (r lo hi : List FE2) (vs : Array FE2) : Nat → FE2 :=
  let sig := sigDot r lo hi vs
  fun l =>
    let a := yAddr 0 l - 1
    strideDot r lo hi vs a 1 - eqAtFB r 0 * gather lo hi vs a +
      sumRangeFE2 4 (fun i => eqAtFB r (2048+i) * gather lo hi vs (a+(2048+i))) +
      sumRangeFE2 31 (fun i => eqAtFB r (2452+i) * gather lo hi vs (a+(2452+i))) +
      if l < 17 then
        strideDot r lo hi vs (streamBase+l) 17 +
          sumRangeFE2 4 (fun i => eqAtFB r (2048+i) * readDot lo hi vs (messageRead (2048+i) l)) +
          sig l
      else 0

theorem inputDot_eq (r lo hi : List FE2) (vs : Array FE2) (l : Nat)
    (hr : 7 ≤ r.length) (hlo : lo.length = 7) :
    inputDot r lo hi vs l = dot7 (fun p => inputOpt r p l) lo hi vs.toList := by
  have hzero : dot7 (fun _ => 0) lo hi vs.toList = 0 := by simp [dot7,sumR_eq_sum']
  by_cases hl : l < 17 <;>
    simp only [inputDot,inputOpt,continuationOpt,messageOpt,hl,↓reduceIte,dot7_add,dot7_sub,
      dot7_scale,hzero,strideDot_eq _ _ _ _ _ _ hr hlo,gather_eq _ _ _ _ hlo,
      readDot_eq _ _ _ _ hlo,sigDot_eq _ _ _ _ _ hlo,sumRangeFE2_eq,dot_sum]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotInput
