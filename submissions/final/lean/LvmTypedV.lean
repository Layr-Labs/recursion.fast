import LvmKeccakSymAdj
import LvmFieldCorrect
import LvmDecide
import LvmTypedLayout
import LvmDecideM3Real

-- LvmKeccakSymCorr.lean
section
set_option autoImplicit false
namespace Lvm
def corrTab (q p:List FE):Array (FE × FE × FE) :=
  ((List.range 6).map fun k =>
    let qk:=q.getD k 0
    let pk:=p.getD k 0
    ((1 + qk) * pk,qk * (1 + pk),(1 + qk) * (1 + pk) + qk * pk)).toArray
def corrA (t:Array (FE × FE × FE)) (r:Nat):FE:=Id.run do
  let mut v0:FE:=1
  let mut v1:FE:=0
  for k in [:6] do
    let (m01,m10,d):=t.getD k (0,0,0)
    if (r >>> k) % 2 == 0 then
      (v0,v1):=(v0 * d + v1 * m01,v1 * m10)
    else
      (v0,v1):=(v0 * m01,v0 * m10 + v1 * d)
  return v0 + v1
open Finset
private theorem eqKernelA_snoc (l:List FE) (x:FE) :
    eqKernelA (l ++ [x])=(eqKernelA l).map (· * (1 + x)) ++ (eqKernelA l).map (· * x):=by
  simp only [eqKernelA,List.foldl_append,List.foldl_cons,List.foldl_nil]
private theorem size_eqKernelA' (l:List FE):(eqKernelA l).size=2 ^ l.length:=by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [eqKernelA_snoc,Array.size_append,Array.size_map,Array.size_map,ih]
    simp [pow_succ,mul_two]
private def eqB (x:FE) (b:Nat):FE:=if b=0 then 1 + x else x
private theorem getD_snoc (l:List FE) (x:FE) {n e o:Nat} (hn:l.length=n) (he:e < 2 ^ n)
    (ho:o < 2):(eqKernelA (l ++ [x])).getD (e + 2 ^ n * o) 0=(eqKernelA l).getD e 0 * eqB x o:=by
  have hs:=size_eqKernelA' l
  rw [hn] at hs
  rw [eqKernelA_snoc]
  rcases (by (clear * - ho; omega):o=0∨o=1) with rfl | rfl
  · simp [eqB,Array.getElem?_append_left,hs,he]
  · simp [eqB,hs,he]
private def S (qs ps:List FE) (ρ c:Nat):FE :=
  ∑ z∈range (2 ^ qs.length),if (z + ρ) / 2 ^ qs.length=c then
    (eqKernelA qs).getD z 0 * (eqKernelA ps).getD ((z + ρ) % 2 ^ qs.length) 0 else 0
private def T (x y:FE) (rk c c':Nat):FE :=
  ∑ b∈range 2,if (c + b + rk) / 2=c' then eqB x b * eqB y ((c + b + rk) % 2) else 0
private theorem idx {N w m:Nat} (hN:0 < N) :
    (w + N * m) / (2 * N)=(w / N + m) / 2∧(w + N * m) % (2 * N)=w % N + N * ((w / N + m) % 2):=by
  rw [Nat.div_mod_unique (by omega)]
  have h1:=Nat.div_add_mod w N
  have h2:=Nat.div_add_mod (w / N + m) 2
  have h3:=Nat.mod_lt w hN
  have h4:=Nat.mod_lt (w / N + m) (by (clear * -; omega):0 < 2)
  constructor
  · calc w % N + N * ((w / N + m) % 2) + 2 * N * ((w / N + m) / 2)
        = w % N + N * (2 * ((w / N + m) / 2) + (w / N + m) % 2):=by ring
      _=w + N * m:=by rw [h2,mul_add]; (clear * - h1; omega)
  · have:N * ((w / N + m) % 2)≤N * 1:=Nat.mul_le_mul_left _ (by (clear * -; omega))
    (clear * - h3 this; omega)
private theorem S_step (qs ps:List FE) (x y:FE) {n:Nat} (hq:qs.length=n) (hp:ps.length=n)
    {ρ rk:Nat} (hρ:ρ < 2 ^ n) (hrk:rk < 2) (c':Nat) :
    S (qs ++ [x]) (ps ++ [y]) (ρ + 2 ^ n * rk) c' =
      S qs ps ρ 0 * T x y rk 0 c' + S qs ps ρ 1 * T x y rk 1 c':=by
  have hl:(qs ++ [x]).length=n + 1:=by simp [hq]
  unfold S
  rw [hl,hq,pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz:=mem_range.mp hz
  have hN:0 < 2 ^ n:=Nat.two_pow_pos n
  have key : ∀ b,b < 2→(if (z + 2 ^ n * b + (ρ + 2 ^ n * rk)) / (2 ^ n + 2 ^ n)=c' then
      (eqKernelA (qs ++ [x])).getD (z + 2 ^ n * b) 0 *
        (eqKernelA (ps ++ [y])).getD ((z + 2 ^ n * b + (ρ + 2 ^ n * rk)) % (2 ^ n + 2 ^ n)) 0 else 0) =
      if ((z + ρ) / 2 ^ n + (b + rk)) / 2=c' then
        (eqKernelA qs).getD z 0 * eqB x b *
          ((eqKernelA ps).getD ((z + ρ) % 2 ^ n) 0 * eqB y (((z + ρ) / 2 ^ n + (b + rk)) % 2)) else 0:=by
    intro b hb
    have he:z + 2 ^ n * b + (ρ + 2 ^ n * rk)=(z + ρ) + 2 ^ n * (b + rk):=by ring
    obtain ⟨i1,i2⟩:=idx (w:=z + ρ) (m:=b + rk) hN
    rw [he,← two_mul,i1,i2,getD_snoc qs x hq hz hb,
      getD_snoc ps y hp (Nat.mod_lt _ hN) (Nat.mod_lt _ (by (clear * -; omega)))]
  have k0:=key 0 (by (clear * -; omega))
  have k1:=key 1 (by (clear * -; omega))
  simp only [mul_zero,add_zero] at k0
  rw [show 2 ^ n + z=z + 2 ^ n * 1 by ring,k0,k1]
  have hc:(z + ρ) / 2 ^ n < 2:=by
    rw [Nat.div_lt_iff_lt_mul hN]; (clear * - hρ hz; omega)
  generalize (z + ρ) / 2 ^ n=c at *
  generalize (eqKernelA qs).getD z 0=B
  generalize (eqKernelA ps).getD ((z + ρ) % 2 ^ n) 0=A
  unfold T
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  clear key k0 k1
  rcases (by (clear * - hc; omega):c=0∨c=1) with rfl | rfl <;> rcases (by (clear * - hrk; omega):rk=0∨rk=1) with rfl | rfl <;>
    rcases c' with _ | _ | c' <;> simp [eqB] <;> ring
private def stepA (t:Array (FE × FE × FE)) (r:Nat) (v:FE × FE) (k:Nat):FE × FE :=
  let (m01,m10,d):=t.getD k (0,0,0)
  if (r >>> k) % 2 == 0 then (v.1 * d + v.2 * m01,v.2 * m10) else (v.1 * m01,v.1 * m10 + v.2 * d)
private theorem ite_pure_yield {β:Type} (c:Prop) [Decidable c] (a b:β) :
    (if c then (pure (ForInStep.yield a):Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)):=by
  split <;> rfl
private theorem corrA_foldl (t:Array (FE × FE × FE)) (r:Nat) :
    corrA t r=((List.range 6).foldl (stepA t r) (1,0)).1 + ((List.range 6).foldl (stepA t r) (1,0)).2:=by
  simp only [corrA,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',ite_pure_yield,List.forIn_pure_yield_eq_foldl]
  rfl
private theorem corrTab_getD (q p:List FE) {k:Nat} (hk:k < 6) :
    (corrTab q p).getD k (0,0,0)=((1 + q.getD k 0) * p.getD k 0,q.getD k 0 * (1 + p.getD k 0),
      (1 + q.getD k 0) * (1 + p.getD k 0) + q.getD k 0 * p.getD k 0):=by
  simp [corrTab,hk]
private theorem take_succ' (l:List FE) {k:Nat} (hk:k < l.length) :
    l.take (k + 1)=l.take k ++ [l.getD k 0]:=by
  rw [List.take_add_one,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  rfl
private theorem inv (q p:List FE) (hq:q.length=6) (hp:p.length=6) (r:Nat) :
    ∀ k,k≤6→(List.range k).foldl (stepA (corrTab q p) r) (1,0) =
      (S (q.take k) (p.take k) (r % 2 ^ k) 0,S (q.take k) (p.take k) (r % 2 ^ k) 1)
  | 0,_ => by simp [S,eqKernelA,Nat.mod_one]
  | k + 1,hk => by
    rw [List.range_succ,List.foldl_append,inv q p hq hp r k (by (clear * - hk; omega))]
    simp only [List.foldl_cons,List.foldl_nil]
    have hlq:(q.take k).length=k:=by simp [hq]; (clear * - hk; omega)
    have hlp:(p.take k).length=k:=by simp [hp]; (clear * - hk hlq; omega)
    have hρ:r % 2 ^ k < 2 ^ k:=Nat.mod_lt _ (Nat.two_pow_pos k)
    have hrk:r / 2 ^ k % 2 < 2:=Nat.mod_lt _ (by (clear * -; omega))
    rw [take_succ' q (by (clear * - hq hk hlq hlp; omega)),take_succ' p (by (clear * - hp hk hlq hlp; omega)),Nat.mod_pow_succ,
      S_step _ _ _ _ hlq hlp hρ hrk,S_step _ _ _ _ hlq hlp hρ hrk]
    unfold stepA
    rw [corrTab_getD q p (by (clear * - hk hlq hlp; omega)),Nat.shiftRight_eq_div_pow]
    generalize r / 2 ^ k % 2=rk at *
    generalize S (q.take k) (p.take k) (r % 2 ^ k) 0=v0
    generalize S (q.take k) (p.take k) (r % 2 ^ k) 1=v1
    generalize q.getD k 0=x
    generalize p.getD k 0=y
    unfold T
    rcases (by (clear * - hrk; omega):rk=0∨rk=1) with rfl | rfl <;>
      simp [Finset.sum_range_succ,eqB]
private theorem list_sum_range (f:Nat→FE) :
    ∀ n,((List.range n).map f).sum = ∑ i∈Finset.range n,f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ,List.map_append,List.sum_append,list_sum_range f n,Finset.sum_range_succ]
    simp
private theorem sumE_sum (l:List FE):sumE l=l.sum:=by
  suffices h : ∀ a:FE,l.foldl (· + ·) a=a + l.sum by rw [sumE,h,zero_add]
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; rw [List.foldl_cons,ih,List.sum_cons,add_assoc]
theorem corrA_eq (q p:List FE) (hq:q.length=6) (hp:p.length=6) (r:Nat) :
    corrA (corrTab q p) r=corrG (eqKernelA p) (eqKernelA q) r:=by
  rw [corrA_foldl,inv q p hq hp r 6 le_rfl,List.take_of_length_le (by (clear * - hq; omega)),
    List.take_of_length_le (by (clear * - hp; omega))]
  simp only
  unfold S corrG
  rw [hq,show (2:Nat) ^ 6=64 from rfl,← Finset.sum_add_distrib,sumE_sum,list_sum_range]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz:=mem_range.mp hz
  have hm:(z + r % 64) % 64=(z + r) % 64:=by (clear * -; omega)
  have hc:(z + r % 64) / 64 < 2:=by (clear * - hz hm; omega)
  rw [hm]
  rcases (by (clear * - hz hm hc; omega):(z + r % 64) / 64=0∨(z + r % 64) / 64=1) with h | h <;> simp [h]
end Lvm
end

-- LvmTypedV.lean
section
section
set_option autoImplicit false
namespace Lvm
open DM
inductive LWts where
  | mat (w:List FE)
  | outer (p:List FE) (laneW:Array FE)
  deriving Inhabited
def LWts.toList:LWts→List FE
  | .mat w => w
  | .outer p laneW => keccakLinearTranspose (outerUG (eqKernelA p) laneW)
structure SClaim where
  value:FE
  mu:List FE
  point:List FE
  weights:LWts
  deriving Inhabited
def SClaim.toClaim (c:SClaim):KeccakClaim:=⟨c.value,c.mu,c.point,c.weights.toList⟩
def SClaim.ofClaim (c:KeccakClaim):SClaim:=⟨c.value,c.mu,c.point,.mat c.weights⟩
def weightedS (q:List FE) (eqL:Array FE):LWts→FE
  | .mat w => weightedRef (eqKernelA q) eqL w
  | .outer p laneW =>
    if q.length == 6 && p.length == 6 then weightedC (corrA (corrTab q p)) eqL laneW
    else weightedRef (eqKernelA q) eqL (LWts.outer p laneW).toList
def rcSum (lw:LWts) (rc:UInt64):FE :=
  match lw with
  | .mat w => rcRef w rc
  | .outer p laneW => rcOuter (eqKernelA p) laneW rc
def verifyKeccakLayerGS (depth segs logSteps step:Nat) (claim:SClaim):DM SClaim:=do
  let packLog:=logSteps - 4
  let product ← readEs productBits
  let projected:=sumE ((List.range productBits).map fun c =>
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m,mask) =>
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments:=eqKernel (claim.point.drop packLog)
  let iota:=sumE ((List.range segs).map fun segment =>
    let constant:=keccakRC.getD (depth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * rcSum claim.weights constant)
  require (projected + iota * sumE claim.mu == claim.value)
  let s ← sampleE
  let mu:=keccakInstanceWeights s
  let kappa:=sumE mu
  let (value,scale,point) ← keccakPackRounds claim.point (polyEval product s) 1
  let (localPoint,value) ← sumcheck value 4 (List.replicate localBits none)
  let t ← readEs 3
  let eqL:=eqKernelA (localPoint.drop 6)
  let t0:=t.getD 0 0
  let t1:=t.getD 1 0
  let t2:=t.getD 2 0
  let weighted:=weightedS (localPoint.take 6) eqL claim.weights
  require (scale * weighted * (kappa * t0 + (kappa + t1) * t2) == value)
  let beta ← sampleE
  let laneW:=((List.range 25).map fun l => eqL.getD l 0 + beta *
    (eqL.getD (keccakAlong (64 * l) 4 / 64) 0 + beta * eqL.getD (keccakAlong (64 * l) 3 / 64) 0)).toArray
  pure ⟨t0 + beta * (t1 + beta * t2),mu,point,.outer (localPoint.take 6) laneW⟩
def keccakLayersGS (depth segs logSteps:Nat):List Nat→SClaim→DM SClaim
  | [],claim => pure claim
  | step :: steps,claim => do
    let claim ← verifyKeccakLayerGS depth segs logSteps step claim
    keccakLayersGS depth segs logSteps steps claim
def tapeGkrFS (logSteps:Nat) (inst output:List FE):DM (List FE × KeccakClaim):=do
  let lanePt ← samples laneBits
  let claim ← keccakLayersGS tapeDepth 1 logSteps (List.range tapeDepth)
    (SClaim.ofClaim (tapeFirstClaimF inst lanePt output))
  pure (lanePt,claim.toClaim)
def dTapeS (logN:Nat):DM TapeRes:=do
  let r ← samples logN
  let v ← readEs lanes
  let (lanePt,claim) ← tapeGkrFS logN r v
  pure ⟨r,v,lanePt,claim⟩
def verifyKeccakS (logSteps:Nat) (inst output:List FE):DM KeccakOut:=do
  let packLog:=logSteps - 4
  let rLow:=inst.take 4
  let segment ← samples segmentBits
  let lanePoint ← samples laneBits
  let committed ← readE
  let first:=keccakFirstClaim inst segment lanePoint output committed
  let claimS ← keccakLayersGS gkrDepth gkrSegments logSteps (List.range gkrDepth) (SClaim.ofClaim first)
  let claim:=claimS.toClaim
  let (slot,weights,value) ← keccakOpen logSteps first 1 (gkrSegments - 1) committed
  let word ← readE
  require (weights.headD 0 * word == value)
  let (low,value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot',weights',value) ← keccakOpen logSteps claim 0 gkrSegments value
  let slices ← readEs kBits
  require (multilinearEval claim.mu low * dot weights' slices == value)
  pure ⟨rLow ++ inst.drop 4 ++ slot,word,low ++ claim.point.take packLog ++ slot',slices⟩
end Lvm
end
set_option autoImplicit false
namespace Lvm.TypedV
open Lvm DM
open Lvm.Typed (YSrc xVars yVars)
structure NReg where
  base:Nat
  log:Nat
  src:YSrc
  dst:Nat
  deriving DecidableEq,Repr,Inhabited
structure TNat where
  regs:List NReg
  phi:List FE→FE
  mbT:List Lvm.M3.Tab
abbrev sLanes:Nat:=recStreamCols
abbrev relayRoundsN:Nat:=19
abbrev posBits:Nat:=19
abbrev recRowBits:Nat:=14
abbrev phiVarsN:Nat:=2 + xVars + yVars
abbrev sPos:Nat:=sLanes * 2 ^ recRowBits
def sflatWord (p:Nat):Nat:=if p < sPos then p % sLanes * 2 ^ recRowBits + p / sLanes else p
def TNat.regsOf (N:TNat) (s:YSrc):List NReg:=N.regs.filter (·.src == s)
def TNat.okB (N:TNat) (nuMain nuRec:Nat):Bool :=
  N.regs.all (fun r => r.base % 2 ^ r.log == 0 && decide (r.base + 2 ^ r.log≤2 ^ yVars) &&
    match r.src with
    | .com | .ks => r.dst % 2 ^ r.log == 0 && decide (2 ^ 22≤r.dst) &&
        decide (r.dst + 2 ^ r.log≤min (2 ^ nuMain) (7 * 2 ^ 20))
    | .sigma => r.dst % 2 ^ r.log == 0 && decide (2 ^ 22≤r.dst) &&
        decide (r.dst + 2 ^ r.log≤min (2 ^ nuMain) (7 * 2 ^ 20))
    | .sflat => r.dst % 2 ^ r.log == 0 && decide (r.dst + 2 ^ r.log≤2 ^ posBits)
    | .pub => r.log == 10 && r.dst == 0
    | .one => r.log == 0
    | .qlt => false) &&
  (N.regsOf .sflat).length == 1 && (N.regsOf .sflat).all (fun r => r.log == posBits && r.dst == 0) &&
  (N.regsOf .pub).length == 1 && (N.regsOf .one).length == 1 &&
  (N.regs.zip N.regs.tail).all fun (a,b) => decide (a.base + 2 ^ a.log≤b.base)
@[inline] def eq1 (a:FE) (b:Bool):FE:=if b then a else 1 + a
def hiW (r:List FE) (log base:Nat):FE:=eqAtF (r.drop log) (base >>> log)
def affW (N:TNat) (s:YSrc) (r:List FE):List FE→FE :=
  let terms:=(N.regsOf s).map fun g => (hiW r g.log g.base,r.take g.log,g.log,g.dst >>> g.log)
  fun X => terms.foldl (fun acc t => acc + t.1 * eqEval t.2.1 (X.take t.2.2.1) * eqAtF (X.drop t.2.2.1) t.2.2.2) 0
def divKern (p0 log:Nat) (ρ rlo rhi:List FE):FE :=
  let ρa:=ρ.toArray
  let ra:=rlo.toArray
  let step (V:Array FE) (k:Nat):Array FE :=
    let free:=decide (k < log)
    let bits:List Bool:=if free then [false,true] else [p0.testBit k]
    let fac (b q:Bool):FE :=
      (if free then eq1 (ρa.getD k 0) b else 1) * (if k < recRowBits then eq1 (ra.getD k 0) q else if q then 0 else 1)
    let f00:=fac false false
    let f01:=fac false true
    let f10:=fac true false
    let f11:=fac true true
    (List.range sLanes).foldl (fun W rem =>
      let v:=V.getD rem 0
      bits.foldl (fun W b =>
        let t:=2 * rem + (if b then 1 else 0)
        let q:=decide (sLanes≤t)
        let f:=if b then (if q then f11 else f10) else (if q then f01 else f00)
        W.modify (if q then t - sLanes else t) (· + v * f)) W) (Array.replicate sLanes 0)
  let V:=(List.range posBits).reverse.foldl step ((Array.replicate sLanes (0:FE)).set! 0 1)
  (List.range sLanes).foldl (fun acc rem => acc + V.getD rem 0 * eqAtF rhi rem) 0
def geKern (c log:Nat) (ρ r:List FE):FE :=
  let ρa:=ρ.toArray
  let ra:=r.toArray
  let t (k:Nat) (b:Bool):FE:=eq1 (ρa.getD k 0) b * eq1 (ra.getD k 0) b
  let st:=(List.range log).reverse.foldl (fun (st:FE × FE) k =>
    let full:=t k false + t k true
    if c.testBit k then (st.1 * t k true,st.2 * full) else (st.1 * t k false,st.2 * full + st.1 * t k true))
    ((1:FE),(0:FE))
  st.1 + st.2
def relayKernF (N:TNat) (ry r:List FE):FE :=
  (N.regsOf .sflat).foldl (fun acc g =>
    let ρ:=ry.take g.log
    let idp:FE:=if g.dst + 2 ^ g.log≤sPos then 0
      else eqAtF (r.drop g.log) (g.dst >>> g.log) * geKern (sPos - min sPos g.dst) g.log ρ (r.take g.log)
    acc + hiW ry g.log g.base * (divKern g.dst g.log ρ (r.take recRowBits) (r.drop recRowBits) + idp)) 0
def mleK (log:Nat) (v:Nat→FK) (pt:List FE):FE :=
  let k:=eqKernelA (pt.take log)
  (List.range (2 ^ log)).foldl (fun acc i => acc + FE.smulBase (v i) (k.getD i 0)) 0
def virtEF (N:TNat) (pub:Pub) (ry:List FE):FE :=
  let hdr:=pub.hdrLanes.toArray
  N.regs.foldl (fun acc g => match g.src with
    | .pub => acc + hiW ry g.log g.base * mleK g.log (fun i => hdr.getD (g.dst + i) 0) ry
    | .one => acc + hiW ry g.log g.base
    | _ => acc) 0
def dZeroT:DM (List FE × FE × FE × FE):=do
  let tau ← samples xVars
  let rf ← sumcheck 0 3 (tau.map some)
  let abc ← readEs 3
  let a:=abc.getD 0 0
  let b:=abc.getD 1 0
  let c:=abc.getD 2 0
  require (rf.2 == a * b + c)
  pure (rf.1,a,b,c)
def dWiringT (N:TNat) (pub:Pub) (abc:FE × FE × FE):DM (List FE × List FE × List FE):=do
  let g ← sampleE
  let rf ← sumcheck (abc.1 + g * abc.2.1 + g * g * abc.2.2) 3 (List.replicate yVars none)
  let vs ← readEs 4
  let rv ← readEs 4
  require (rf.2 == (vs.getD 0 0 + g * vs.getD 1 0 + g * g * (vs.getD 2 0 + vs.getD 3 0)) *
    (sumE rv + virtEF N pub rf.1))
  pure (rf.1,vs,rv)
def dRelayT (N:TNat) (ry:List FE) (vS:FE):DM (List FE × FE):=do
  let rf ← sumcheck vS 3 (List.replicate relayRoundsN none)
  let vR ← readE
  require (rf.2 == relayKernF N ry rf.1 * vR)
  pure (rf.1,vR)
def dAccT (pub:Pub) (rxy vs:List FE):DM Acc:=do
  let kappa ← samples 2
  let h ← readEs (phiVarsN + 1)
  let t ← sampleE
  let z ← readE
  require (h.headD 0 == pub.accIn.y)
  require (sumE h == dot (eqKernel kappa) vs)
  require (z == 0)
  pure ⟨accLine pub.accIn.pt (kappa ++ rxy) t,polyEval h t⟩
def TNat.m3 (N:TNat) (p:Params):M3:=M3.real p fun _ => N.mbT
def dMiniT (p:Params) (m:M3) (tabs:List Lvm.M3.Tab) (pub:Pub):DM (List (List FE × List FE)):=do
  let alphas ← samples busBits
  let beta ← sampleE
  let (countRoot,point,values) ← verifyGkrGrandProducts p.busDepth
  require (countRoot != 0)
  let leafdec ← readEs p.leafdecReads
  let bus:=m.busFinal ⟨alphas,beta,countRoot,point,values,leafdec,pub⟩
  require bus.ok
  let xi ← sampleE
  let tables:=m.tables pub
  let nC:=(tables.map (·.nConstraints)).sum
  let xiPowers:=powers xi (nC + 3)
  let formPowers:=xiPowers.drop nC
  let evals ← tableSumcheck p.tableRounds tables bus.forms (xiPowers.take nC) formPowers
    point (dot formPowers bus.totals)
  require (Lvm.M3.tableCheckR (Lvm.M3.sumcheckTabs tabs) evals)
  pure evals
def fitsMiniB (p:Params) (tabs:List Lvm.M3.Tab):Bool :=
  let st:=Lvm.M3.sumcheckTabs tabs
  p.leafdecReads == 1 && p.busDepth == log2Ceil (Lvm.M3.pushLeavesR tabs) && decide (1≤p.busDepth) &&
    decide (p.busDepth≤22) && p.tableRounds == (st.map (·.τ)).foldl max 0 &&
    p.tableEvals == (st.map (·.w)).sum && Lvm.M3.colsFitB p tabs && Lvm.M3.colsHiB tabs &&
    tabs.all fun t => t.cols.all fun c => match c with
      | .com rec off => rec || decide (off + 2 ^ t.τ≤7 * 2 ^ 20)
      | .fix _ _ => true
def typedClaimsN (N:TNat) (p:Params) (ry rv rr:List FE) (vR:FE):List (Com × BlockClaim × FE) :=
  [(.main,BlockClaim.point ⟨p.nuRec,(layout0 p).s⟩ rr vR,0),
   (.main,⟨⟨p.nuMain,0⟩,affW N .sigma ry,rv.getD 2 0⟩,0),
   (.main,⟨⟨p.nuMain,0⟩,affW N .com ry,rv.getD 0 0⟩,0),
   (.main,⟨⟨p.nuMain,0⟩,affW N .ks ry,rv.getD 3 0⟩,0)]
def regionsN (nu:Nat):List (Nat × Nat × Nat) :=
  ((List.range 4).map fun l => (18,l * 2 ^ 20,l * 2 ^ 18)) ++
    ((List.range (2 ^ (nu - 21) - 1)).map fun j => (20,(4 + j) * 2 ^ 20,(1 + j) * 2 ^ 20))
def relocN (nu:Nat) (x:List FE) (r:Nat × Nat × Nat):List FE :=
  (x.tail ++ List.replicate (nu - 1) 0).take r.1 ++ selectorPoint (r.2.1 >>> r.1) (nu - r.1)
def onStackZBN (nu:Nat) (c:BlockClaim) (t:FE):StackClaim :=
  (fun x => (1 - x.headD 0) * (((regionsN nu).filter (Shape.meets c.block)).map fun r =>
      (⟨r.1,r.2.2⟩:Placement).eqAbove x.tail * c.onStack.1 (relocN nu x r)).sum,
    c.value - t)
theorem regionsN_23:regionsN 23=Shape.regions:=rfl
theorem relocN_23:relocN 23=Shape.relocF:=rfl
abbrev nuT:Nat:=23
def smallT (p:Params) (pub:Pub):Bool :=
  p.logN == 20 && p.nuMain == nuT && decide (pub.n≤2 ^ 18)
def dOpenT (p:Params) (s:Bool) (claims:List (Com × BlockClaim × FE)):DM Unit:=do
  require (claims.all (·.1 == .main))
  let cm:=(claims.filter (·.1 == .main)).map (·.2)
  verifyStackedOpening p.mainLevels p.nuMain
    (if s then cm.map fun e => onStackZBN p.nuMain e.1 e.2 else cm.map (·.1.onStack)) false p.grind p.mainOod
def dTypedT (p:Params) (N:TNat) (m:M3) (pub:Pub) :
    DM (Acc × List (Com × BlockClaim × FE) × List (List FE × List FE)):=do
  let z ← dZeroT
  let w ← dWiringT N pub z.2
  let r ← dRelayT N w.1 (w.2.2.getD 1 0)
  let acc ← dAccT pub (z.1 ++ w.1) w.2.1
  let evals ← dMiniT p m N.mbT pub
  pure (acc,typedClaimsN N p w.1 w.2.2 r.1 r.2,evals)
def decideProgT (p:Params) (N:TNat) (vk c:Vector UInt8 32):DM Acc:=do
  let sig ← read
  let pub:=pubOf vk c sig
  let m:=N.m3 p
  skip (nodeBytes * 2 ^ (p.level ⟨.main,0⟩).cap)
  let (acc,tcl,evals) ← dTypedT p N m pub
  let tp ← dTape p.logN
  dRange p pub
  let (wo,rcs) ← Shape.dWireC p pub tp.claim
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccak p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  let ksClaims:=keccakClaims m.ksBlock kko kring
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  let (okK,kLinkClaims):=m.ksLink ⟨kchal,kshift,kvals,rk,pub⟩
  require okK
  dOpenT p (smallT p pub) (tcl ++ Shape.dClaimsZ m p pub [] evals tp wo rcs rk vks ksClaims kLinkClaims)
  pure acc
def decideProgTS (p:Params) (N:TNat) (vk c:Vector UInt8 32):DM Acc:=do
  let sig ← read
  let pub:=pubOf vk c sig
  let m:=N.m3 p
  skip (nodeBytes * 2 ^ (p.level ⟨.main,0⟩).cap)
  let (acc,tcl,evals) ← dTypedT p N m pub
  let tp ← dTapeS p.logN
  dRange p pub
  let (wo,rcs) ← Shape.dWireC p pub tp.claim
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccakS p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  let ksClaims:=keccakClaims m.ksBlock kko kring
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  let (okK,kLinkClaims):=m.ksLink ⟨kchal,kshift,kvals,rk,pub⟩
  require okK
  dOpenT p (smallT p pub) (tcl ++ Shape.dClaimsZ m p pub [] evals tp wo rcs rk vks ksClaims kLinkClaims)
  pure acc
def decideCoreT (p:Params) (N:TNat) (vk c:Vector UInt8 32) (sig:ByteArray):Bool :=
  let (_,s):=(decideProgT p N vk c).runOn sig
  s.ok && s.ent == sig.size && s.msg == 0
def decideFT (p:Params) (N:TNat) (vk c:Vector UInt8 32) (sig:ByteArray):Bool :=
  let (a,s):=(decideProgTS p N vk c).runOn sig
  (s.ok && s.ent == sig.size && s.msg == 0) && N.phi a.pt == a.y
end Lvm.TypedV
end
