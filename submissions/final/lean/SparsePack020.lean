import SparsePack019

section ScopeUnifiedDotPlane
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem cut_pair (f : FE2 → FE2) (n : Nat) (r p : List FE2) :
    lowPair f n (r.take n) p = lowPair f n r p := by
  induction n generalizing r p with
  | zero => rfl
  | succ n ih =>
    cases r with
    | nil => simp
    | cons a r =>
      rw [List.take_succ_cons,lowPair,lowPair]
      simp only [List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,ih]

private theorem inv_mul (k : Nat) (a b : FE2) :
    invFrobFE2 k (a*b) = invFrobFE2 k a * invFrobFE2 k b := by
  apply FE2.toE2_injective
  simp only [toE2_invFrobFE2, toE2_mul', invFrobE2_mul]

private theorem inv_one (k : Nat) : invFrobFE2 k 1 = 1 := by
  apply FE2.toE2_injective
  simp [toE2_invFrobFE2,invFrobE2_one]

/-- Boolean address bits 8..13 are the only unfixed middle digits
    in the final bit-plane page. Its top middle digit is always set. -/
def planeDot (r : List FE2) (k : Fin 32) : Projection :=
  let fixed := sumRangeFE2 128 (planePage k (r.drop 14))
  let f := invFrobFE2 k.val
  let rl := r.take 14
  let weights := Array.ofFn fun i : Fin 64 => f (eqAtFB (rl.drop 8) i.val)
  fun lo hi vs =>
    lowPair f 8 rl lo * eqAtFB hi 63 * fixed *
      sumRangeFE2 64 (fun i => weights.getD i 0 * vs.getD (i+64) 0)

private theorem plane_expand (r p : List FE2) (k : Fin 32) :
    planeOpt r k p =
      (∑ i ∈ range (2^14), invFrobFE2 k.val (eqAtF (r.take 14) i) * eqAtF p (i+2^14*127)) *
        sumRangeFE2 128 (planePage k (r.drop 14)) := by
  have h := lowPair_eq (invFrobFE2 k.val) (inv_mul _) 14 0 127 (r.take 14) p
  simp only [Nat.mul_zero,add_zero,cut_pair,
    List.drop_eq_nil_of_le (show (r.take 14).length ≤ 14 by simp),eqAtF_nil,inv_one,one_mul] at h
  rw [h,planeOpt,eqAtFB_eq]

theorem planeDot_eq (r : List FE2) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) :
    planeDot r k lo hi vs = dot7 (planeOpt r k) lo hi vs.toList := by
  have right (f : List FE2 → FE2) (v : FE2) :
      dot7 (fun p => f p * v) lo hi vs.toList = dot7 f lo hi vs.toList * v := by
    simp only [dot7,sumR_eq_sum',sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  conv_rhs => arg 1; ext p; rw [plane_expand]
  rw [right,dot_sum (2^14) (fun i p => invFrobFE2 k.val (eqAtF (r.take 14) i) *
    eqAtF p (i+2^14*127)),show (2:Nat)^14 = 2^8*64 by decide,sum_range_mulW,sum_mul]
  simp only [planeDot,sumRangeFE2_eq,eqAtFB_eq]
  rw [mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  have hi'' := mem_range.mp hi'
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi'',Option.getD_some]
  have h := lowPair_eq (invFrobFE2 k.val) (inv_mul _) 8 i 0 (r.take 14) lo
  simp only [Nat.mul_zero,add_zero,List.drop_eq_nil_of_le (le_of_eq hlo),eqAtF_nil,mul_one] at h
  rw [show ∀ (a b c d e : FE2), a*b*c*(d*e) = (a*d)*(b*e)*c by intros; ring,
    ← h,sum_mul]
  refine congrArg (· * _) ?_
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [dot7_scale,dot_at,hlo,eqAtF_mod lo (j+2^8*i+2^8*64*127),hlo,
    show (j+2^8*i+2^8*64*127)%2^8=j by omega,
    show (j+2^8*i+2^8*64*127)/2^8/128=63 by omega,
    show (j+2^8*i+2^8*64*127)/2^8%128=i+64 by omega]
  ac_rfl

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotPlane

section ScopeUnifiedDotFast
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000


def physicalDot (top : Bool) (claim : KClaimF) (k : Fin 32) : Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    let col := coeffCol claim k
    fun lo hi vs =>
      let state := stateDot r lo.tail hi vs
      let eval := if top then state else
        let input := inputDot r lo.tail hi vs
        fun l => if l < 25 then input l else state (l-25)
      sumRangeFE2 150 fun l => laneScale col lo l * eval l
  else projectDot (physicalOpt inputOpt top claim k)

private theorem lane_dot (top : Bool) (r lo hi : List FE2) (vs : Array FE2) (l : Nat)
    (hr : 7 ≤ r.length) (hlo : lo.length = 7) :
    (if top then stateDot r lo hi vs l else if l < 25 then inputDot r lo hi vs l else
      stateDot r lo hi vs (l-25)) =
      dot7 (fun p => laneFn inputOpt top r p l) lo hi vs.toList := by
  cases top
  · by_cases hl : l < 25
    · simp only [laneFn,Bool.false_eq_true,↓reduceIte,hl,inputDot_eq _ _ _ _ _ hr hlo]
    · simp only [laneFn,Bool.false_eq_true,↓reduceIte,hl]
      exact stateDot_eq _ _ _ _ _ hlo
  · exact stateDot_eq _ _ _ _ _ hlo

private theorem pieces (lo hi : List FE2) (j : Nat) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    (lo ++ cubePtF 7 j ++ hi).take 1 = lo.take 1 ∧
    ((lo ++ cubePtF 7 j ++ hi).take 21).drop 1 = lo.tail ++ cubePtF 7 j ++ hi := by
  rw [List.take_of_length_le (show (lo ++ cubePtF 7 j ++ hi).length ≤ 21 by
    simp [cubePtF,hlo,hhi])]
  cases lo with
  | nil => simp at hlo
  | cons _ _ => exact ⟨rfl,rfl⟩

theorem physicalDot_eq (top : Bool) (claim : KClaimF) (k : Fin 32) (lo hi : List FE2)
    (vs : Array FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    physicalDot top claim k lo hi vs =
      dot7 (physicalOpt inputOpt top claim k) lo hi vs.toList := by
  by_cases hc : claim.point.length = 15
  · have hr := coeffRow_length claim k hc
    have hl : lo.tail.length = 7 := by simp [hlo]
    simp only [physicalDot,physicalOpt,hc,↓reduceIte,sumRangeFE2_eq,dot7,sumR_eq_sum',sum_mul]
    rw [sum_comm (s := range 128)]
    refine sum_congr rfl fun l _ => ?_
    have h := lane_dot top (coeffRow claim k) lo.tail hi vs l (by omega) hl
    rw [ite_apply]
    rw [h,dot7,sumR_eq_sum',mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [laneScale,(pieces lo hi j hlo hhi).1,(pieces lo hi j hlo hhi).2,mul_assoc]
  · rw [physicalDot,ite_eq_right hc,projectDot_eq]

def partDot (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) : Projection :=
  let b := physicalDot false sp.1 k
  let t := physicalDot true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun lo hi vs => b lo hi vs + a * t lo hi vs + c * plane lo hi vs

theorem partDot_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2)
    (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    partDot sp o μ k lo hi vs = dot7 ((bundleOpt sp o μ ts).claims k).f lo hi vs.toList := by
  simp only [partDot,bundleOpt,dot7_add,dot7_scale,physicalDot_eq _ _ _ _ _ _ hlo hhi,planeDot_eq _ _ _ _ _ hlo]

def dotFast (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) : Dot7 :=
  batchDot (projectDot (scalarOpt x o).f) (partDot sp o μ) (ringOutB1F ds)

theorem dotFast_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotFast x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList :=
  batchDot_eq (scalarOpt x o) (bundleOpt sp o μ ts) (ringOutB1F ds)
    (projectDot (scalarOpt x o).f) (partDot sp o μ)
    lo hi vs (projectDot_eq _ lo hi vs) (fun k => partDot_eq sp o μ ts k lo hi vs hlo hhi)

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotFast

section ScopeUnifiedDotCache
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Cache small Boolean equality tables. Preserve the usual cyclic indexing
    and avoid allocating exponentially large tables on malformed inputs. -/
def cacheEq (p : List FE2) : Nat → FE2 :=
  if p.length ≤ 7 then
    let a := eqKernelAFB p
    let n := 2^p.length
    fun i => a.getD (i%n) 0
  else eqAtFB p

theorem cacheEq_eq (p : List FE2) : cacheEq p = eqAtFB p := by
  funext i
  rw [cacheEq]
  split
  · dsimp only
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
      eqAtFB_eq,← eqAtF_mod]
  · rfl

def splitEq (p : List FE2) : Nat → FE2 :=
  let u := cacheEq (p.take 7)
  let v := cacheEq (p.drop 7)
  let n := 2^(p.take 7).length
  fun i => u i * v (i/n)

theorem splitEq_eq (p : List FE2) : splitEq p = eqAtFB p := by
  funext i
  simp only [splitEq,cacheEq_eq,eqAtFB_eq,← eqAtF_append,List.take_append_drop]

structure DotContext where
  low : Nat → FE2
  page : Nat → FE2

/-- All 32 conjugates and both sponge endpoints address the same 8192 pages. -/
def dotContext (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  let high := cacheEq hi
  let pages := Array.ofFn fun i : Fin 8192 => high (i.val/128) * vs.getD (i.val%128) 0
  ⟨cacheEq lo, fun i => if h : i < 8192 then pages[i]'(by simp [pages,h]) else pageDot hi vs i⟩

theorem dotContext_eq (lo hi : List FE2) (vs : Array FE2) :
    dotContext lo hi vs = ⟨eqAtFB lo,pageDot hi vs⟩ := by
  simp only [dotContext,cacheEq_eq,Array.getElem_ofFn]
  congr 1
  funext i
  split <;> rfl

def stateCache (r lo : List FE2) (ctx : DotContext) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := repeated r * ctx.low 127
  let rh := cacheEq (r.drop 7)
  fun l =>
    low * sumRangeFE2 20 (fun j => rh j * ctx.page (20*l+j)) +
    tail * ctx.page (20*l+19)

theorem stateCache_eq (r lo hi : List FE2) (vs : Array FE2) :
    stateCache r lo (dotContext lo hi vs) = stateDot r lo hi vs := by
  simp only [stateCache,dotContext_eq,cacheEq_eq,stateDot]

def strideCache (u v : Nat → FE2) (ctx : DotContext) (step base : Nat) : Nat → FE2 :=
  let carries := Array.ofFn fun q : Fin (step+1) =>
    sumRangeFE2 16 fun t => v t * ctx.page (base+q.val+step*t)
  fun a => sumRangeFE2 128 fun i =>
    let w := a+step*i
    u i * ctx.low (w%128) * carries.getD (w/128-base) 0

theorem strideCache_eq (r lo hi : List FE2) (vs : Array FE2) (a step : Nat) :
    strideCache (cacheEq (r.take 7)) (cacheEq (r.drop 7)) (dotContext lo hi vs) step (a/128) a =
      strideDot r lo hi vs a step := by
  simp only [strideCache,cacheEq_eq,dotContext_eq,strideDot]

def sigCache (w : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let cache := Array.ofFn fun q : Fin 4 =>
    sumRangeFE2 449 fun i => if (60+i)/128 = q.val then
      w (2052+i) * ctx.low ((60+i)%128) else 0
  fun l => ∑ q : Fin 4, cache[q.val]'(by simp [cache]) * ctx.page (7936+4*l+q.val)

theorem sigCache_eq (r lo hi : List FE2) (vs : Array FE2) :
    sigCache (splitEq r) (dotContext lo hi vs) = sigDot r lo hi vs := by
  simp only [sigCache,splitEq_eq,dotContext_eq,sigDot]

def inputCache (r lo hi : List FE2) (vs : Array FE2) (ctx : DotContext) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w ctx
  let msg := strideCache u v ctx 17 (streamBase/128)
  let get := fun a => ctx.low a * ctx.page (a/128)
  fun l =>
    let a := yAddr 0 l - 1
    strideCache u v ctx 1 (a/128) a - w 0 * get a +
      sumRangeFE2 4 (fun i => w (2048+i) * get (a+(2048+i))) +
      sumRangeFE2 31 (fun i => w (2452+i) * get (a+(2452+i))) +
      if l < 17 then
        msg (streamBase+l) +
          sumRangeFE2 4 (fun i => w (2048+i) * readDot lo hi vs (messageRead (2048+i) l)) +
          sig l
      else 0

theorem inputCache_eq (r lo hi : List FE2) (vs : Array FE2) :
    inputCache r lo hi vs (dotContext lo hi vs) = inputDot r lo hi vs := by
  funext l
  by_cases hl : l < 17
  · have hb : (streamBase+l)/128 = streamBase/128 := by unfold streamBase; omega
    simp only [inputCache,inputDot,hl,↓reduceIte,strideCache,cacheEq_eq,dotContext_eq,
      strideDot,hb,splitEq_eq,gather,sigCache,sigDot]
  · simp only [inputCache,inputDot,hl,↓reduceIte,strideCache,cacheEq_eq,dotContext_eq,
      strideDot,splitEq_eq,gather]

def physicalCache (top : Bool) (claim : KClaimF) (k : Fin 32) : DotContext → Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    let col := coeffCol claim k
    fun ctx lo hi vs =>
      let state := stateCache r lo.tail ctx
      let eval := if top then state else
        let input := inputCache r lo.tail hi vs ctx
        fun l => if l < 25 then input l else state (l-25)
      sumRangeFE2 150 fun l => laneScale col lo l * eval l
  else fun _ => projectDot (physicalOpt inputOpt top claim k)

theorem physicalCache_eq (top : Bool) (c : KClaimF) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) :
    physicalCache top c k (dotContext lo.tail hi vs) lo hi vs = physicalDot top c k lo hi vs := by
  by_cases h : c.point.length = 15 <;>
    simp only [physicalCache,physicalDot,h,↓reduceIte,stateCache_eq,inputCache_eq]

def partCache (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    DotContext → Projection :=
  let b := physicalCache false sp.1 k
  let t := physicalCache true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun ctx lo hi vs => b ctx lo hi vs + a * t ctx lo hi vs + c * plane lo hi vs

theorem partCache_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32)
    (lo hi : List FE2) (vs : Array FE2) :
    partCache sp o μ k (dotContext lo.tail hi vs) lo hi vs = partDot sp o μ k lo hi vs := by
  simp only [partCache,partDot,physicalCache_eq]

def dotCached (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) : Dot7 :=
  let scalar := projectDot (scalarOpt x o).f
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partCache sp o μ k)
  fun lo hi _ vs =>
    let ctx := dotContext lo.tail hi vs
    scalar lo hi vs + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotCached_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotCached x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [← dotFast_eq x sp o μ ts ds lo hi vs hlo hhi]
  simp only [dotCached,dotFast,batchDot,Array.getElem_ofFn,partCache_eq]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotCache

section ScopeUnifiedDotScalar
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def tripleEq (r : List FE2) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := splitEq (r.drop 7)
  let n := 2^(r.take 7).length
  fun i => u i * v (i/n)

theorem tripleEq_eq (r : List FE2) : tripleEq r = eqAtFB r := by
  funext i
  simp only [tripleEq,splitEq_eq,cacheEq_eq,eqAtFB_eq,← eqAtF_append,List.take_append_drop]

def pairCache (r lo : List FE2) (ctx : DotContext) : Nat → Nat → Nat → FE2 :=
  let w := tripleEq r
  let upper := splitEq (r.drop 7)
  let low := lowPair id 7 r lo
  let cell := fun a b => w a * (ctx.low b * ctx.page (b/128))
  fun a b n =>
    if a%128 = 0 ∧ b%128 = 0 then
      low * sumRangeFE2 (n/128) (fun i => upper (a/128+i) * ctx.page (b/128+i)) +
        sumRangeFE2 (n%128) (fun j => cell (a+(128*(n/128)+j)) (b+(128*(n/128)+j)))
    else sumRangeFE2 n fun i => cell (a+i) (b+i)

private theorem full_block (r lo hi : List FE2) (vs : Array FE2) (a b : Nat)
    (hlo : lo.length = 7) :
    lowPair id 7 r lo * (eqAtFB (r.drop 7) a * pageDot hi vs b) =
      ∑ i ∈ range 128, eqAtFB r (i+128*a) * gather lo hi vs (i+128*b) := by
  have h := lowPair_eq id (fun _ _ => rfl) 7 a 0 r lo
  simp only [id_eq,Nat.mul_zero,add_zero,List.drop_eq_nil_of_le (le_of_eq hlo),
    eqAtF_nil,mul_one,show (2:Nat)^7 = 128 by decide] at h
  rw [← mul_assoc,eqAtFB_eq,← h,sum_mul]
  refine sum_congr rfl fun i hi' => ?_
  rw [gather_eq _ _ _ _ hlo]
  simp only [eqAtFB_eq,dot_page _ _ _ hlo i b (mem_range.mp hi'),mul_assoc]

theorem pairCache_eq (r lo hi : List FE2) (vs : Array FE2) (a b n : Nat)
    (hlo : lo.length = 7) :
    pairCache r lo (dotContext lo hi vs) a b n =
      dot7 (fun p => pairedRun 32 r p a b n) lo hi vs.toList := by
  simp only [pairedRun_eq]
  change _ = dot7 (fun p => sumRangeFE2 n (fun i => eqAtFB r (a+i) * eqAtFB p (b+i))) lo hi vs.toList
  simp only [sumRangeFE2_eq,dot_sum,dot7_scale,← gather_eq _ _ _ _ hlo]
  simp only [pairCache,tripleEq_eq,splitEq_eq,dotContext_eq,sumRangeFE2_eq]
  split
  next h =>
    conv_rhs => rw [show n = 128*(n/128)+n%128 by omega,sum_range_add,sum_range_mulW]
    rw [mul_sum]
    refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
    rw [full_block _ _ _ _ _ _ hlo]
    refine sum_congr rfl fun i _ => ?_
    rw [show i+128*(a/128+j)=a+(i+128*j) by omega,
      show i+128*(b/128+j)=b+(i+128*j) by omega]
  · rfl

def typedCache (r lo : List FE2) (ctx : DotContext) : FE2 :=
  let run := pairCache r lo ctx
  let slot := fun i => eqAtFB r i * (address i).elim 0 (fun j => ctx.low j * ctx.page (j/128))
  run 0 (24*page) (17*page) +
  (run (48*page) (41*page) (5*page) +
  (run trY streamBase 34875 +
  (run sigY sigBase 597 +
  (sumRangeFE2 17 (fun l => run (xsY+512*l+60) (xAddr 0 l) 449) +
  (sumRangeFE2 4 (fun l => run (ysY+512*l+60) (yAddr 2052 l) 449) +
    sumRangeFE2 4 (fun i => slot (mdY+i)))))))

theorem typedCache_eq (r lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 7) :
    typedCache r lo (dotContext lo hi vs) = dot7 (typedOpt r) lo hi vs.toList := by
  have slot (i : Nat) :
      eqAtFB r i * (address i).elim 0 (fun j => (dotContext lo hi vs).low j *
        (dotContext lo hi vs).page (j/128)) =
      dot7 (fun p => eqAtFB r i * (address i).elim 0 (fun j => eqAtFB p j)) lo hi vs.toList := by
    cases address i with
    | none => simp [dot7,sumR_eq_sum']
    | some j =>
      simp only [dotContext_eq,Option.elim,dot7_scale]
      exact congrArg (_ * ·) (gather_eq lo hi vs j hlo)
  change _ = dot7 (fun p =>
    pairedRun 32 r p 0 (24*page) (17*page) +
    (pairedRun 32 r p (48*page) (41*page) (5*page) +
    (pairedRun 32 r p trY streamBase 34875 +
    (pairedRun 32 r p sigY sigBase 597 +
    (sumRangeFE2 17 (fun l => pairedRun 32 r p (xsY+512*l+60) (xAddr 0 l) 449) +
    (sumRangeFE2 4 (fun l => pairedRun 32 r p (ysY+512*l+60) (yAddr 2052 l) 449) +
      sumRangeFE2 4 (fun i => eqAtFB r (mdY+i) *
        (address (mdY+i)).elim 0 (fun j => eqAtFB p j)))))))) lo hi vs.toList
  simp only [typedCache,sumRangeFE2_eq,dot7_add,dot_sum,pairCache_eq _ _ _ _ _ _ _ hlo,slot]

def scalarCache (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :=
  if o.coeff = 0 then 0 else
    (1+betaFE2+lo.headD 0) * typedCache o.ry lo.tail ctx

theorem scalarCache_eq (x : Hdr) (o : Wire.FastResult) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) :
    scalarCache o (dotContext lo.tail hi vs) lo = projectDot (scalarOpt x o).f lo hi vs := by
  rw [projectDot_eq]
  by_cases hc : o.coeff = 0
  · simp [scalarCache,scalarOpt,hc,dot7,sumR_eq_sum']
  · have hl : lo.tail.length = 7 := by simp [hlo]
    simp only [scalarCache,scalarOpt,hc,↓reduceIte,liftTowerF,typedCache_eq _ _ _ _ hl,
      dot7,sumR_eq_sum',mul_sum]
    cases lo with
    | nil => simp at hlo
    | cons a t =>
      refine sum_congr rfl fun j _ => ?_
      exact (mul_assoc _ _ _).symm

def dotShared (_x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) : Dot7 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partCache sp o μ k)
  fun lo hi _ vs =>
    let ctx := dotContext lo.tail hi vs
    scalarCache o ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotShared_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotShared x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [← dotCached_eq x sp o μ ts ds lo hi vs hlo hhi]
  simp only [dotShared,dotCached,scalarCache_eq x o lo hi vs hlo]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotScalar

section ScopeUnifiedDotRuns
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- For continuation lanes the first address ends in seven one bits.
    The two low-digit buckets are independent of lane number. -/
def continueRuns (u v : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let bucket := fun q => sumRangeFE2 128 fun i =>
    if (127+i)/128 = q then m2B (u i) (ctx.low ((127+i)%128)) else 0
  let c0 := bucket 0
  let c1 := bucket 1
  fun a =>
    let carry := fun q => sumRangeFE2 16 fun t => m2B (v t) (ctx.page (a/128+q+t))
    m2B c0 (carry 0) + m2B c1 (carry 1)

theorem continueRuns_eq (u v : Nat → FE2) (ctx : DotContext) (l : Nat) :
    continueRuns u v ctx (yAddr 0 l - 1) =
      strideCache u v ctx 1 ((yAddr 0 l - 1)/128) (yAddr 0 l - 1) := by
  let a := yAddr 0 l - 1
  have ha : a%128 = 127 := by unfold a yAddr states rows; omega
  simp only [continueRuns,strideCache,sumRangeFE2_eq,m2B_mul,one_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have hx : (a+i)/128-a/128 < 1+1 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hx,Option.getD_some]
  dsimp only
  rw [show (a+i)%128=(127+i)%128 by omega,show (a+i)/128-a/128=(127+i)/128 by omega]
  by_cases he : (127+i)/128=0
  · simp [he]
  · simp [show (127+i)/128=1 by omega]

def messageRuns (u v : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let base := streamBase/128
  let carries := Array.ofFn fun q : Fin 18 =>
    sumRangeFE2 16 fun t => m2B (v t) (ctx.page (base+q.val+17*t))
  fun a => sumRangeFE2 128 fun i =>
    let w := a+17*i
    m2B (m2B (u i) (ctx.low (w%128))) (carries.getD (w/128-base) 0)

theorem messageRuns_eq (u v : Nat → FE2) (ctx : DotContext) :
    messageRuns u v ctx = strideCache u v ctx 17 (streamBase/128) := by
  simp only [messageRuns,strideCache,m2B_mul]

def stateRuns (r lo : List FE2) (ctx : DotContext) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := m2B (repeated r) (ctx.low 127)
  let rh := cacheEq (r.drop 7)
  fun l =>
    m2B low (sumRangeFE2 20 (fun j => m2B (rh j) (ctx.page (20*l+j)))) +
    m2B tail (ctx.page (20*l+19))

theorem stateRuns_eq (r lo : List FE2) (ctx : DotContext) :
    stateRuns r lo ctx = stateCache r lo ctx := by
  simp only [stateRuns,stateCache,m2B_mul]

def inputRuns (r lo hi : List FE2) (vs : Array FE2) (ctx : DotContext) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w ctx
  let msg := messageRuns u v ctx
  let cont := continueRuns u v ctx
  let get := fun a => m2B (ctx.low a) (ctx.page (a/128))
  fun l =>
    let a := yAddr 0 l - 1
    cont a - m2B (w 0) (get a) +
      sumRangeFE2 4 (fun i => m2B (w (2048+i)) (get (a+(2048+i)))) +
      sumRangeFE2 31 (fun i => m2B (w (2452+i)) (get (a+(2452+i)))) +
      if l < 17 then
        msg (streamBase+l) +
          sumRangeFE2 4 (fun i => m2B (w (2048+i)) (readDot lo hi vs (messageRead (2048+i) l))) +
          sig l
      else 0

theorem inputRuns_eq (r lo hi : List FE2) (vs : Array FE2) (ctx : DotContext) :
    inputRuns r lo hi vs ctx = inputCache r lo hi vs ctx := by
  funext l
  simp only [inputRuns,inputCache,messageRuns_eq,continueRuns_eq,m2B_mul]

def dotRunsContext (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  let high := cacheEq hi
  let pages := Array.ofFn fun i : Fin 8192 => m2B (high (i.val/128)) (vs.getD (i.val%128) 0)
  ⟨cacheEq lo, fun i => if h : i < 8192 then pages[i]'(by simp [pages,h]) else pageDot hi vs i⟩

theorem dotRunsContext_eq (lo hi : List FE2) (vs : Array FE2) :
    dotRunsContext lo hi vs = dotContext lo hi vs := by
  simp only [dotRunsContext,dotContext,m2B_mul]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotRuns

section ScopeUnifiedDotBank
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

open Lvm6.KBB Lvm6.Ring32 Lvm6.Ring

private theorem nextFrob (a : Nat) (x : FE2) :
    FE2.sq (frobFE2 a x) = frobFE2 (a+1) x := by
  induction a generalizing x with
  | zero => rfl
  | succ a h => exact h (FE2.sq x)

private def ladder : Nat → Array FE2 → List (Array FE2)
  | 0, _ => []
  | n+1, w => w :: ladder n (w.map FE2.sq)

private theorem ladder_eq (n : Nat) (w : Array FE2) (a i : Nat) (hi : i < n) :
    (ladder n (w.map (frobFE2 a))).getD i #[] = w.map (frobFE2 (a+i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (ladder n ((w.map (frobFE2 a)).map FE2.sq)).getD i #[] = _
      rw [Array.map_map,show FE2.sq ∘ frobFE2 a = frobFE2 (a+1) by exact funext (nextFrob a),
        ih _ _ (by omega),show a+1+i = a+(i+1) by omega]

/-- At exponent 97 the first inverse conjugate is k=31. Subsequent
    squarings yield k=30 down to k=1, with k=0 supplied by the input. -/
def conjugates (w : Array FE2) : Fin 32 → Array FE2 :=
  let seq := ladder 31 (w.map (frobFE2 97))
  fun k => if k.val = 0 then w else seq.getD (31-k.val) #[]

theorem conjugates_eq (w : Array FE2) (k : Fin 32) :
    conjugates w k = w.map (invFrobFE2 k.val) := by
  by_cases hk : k.val = 0
  · have h : invFrobFE2 0 = id := by rfl
    simp only [conjugates,hk,↓reduceIte,h,Array.map_id]
  · simp only [conjugates,hk,↓reduceIte]
    rw [ladder_eq _ _ _ _ (by omega)]
    unfold invFrobFE2
    rw [show 97+(31-k.val) = (128-k.val%128)%128 by omega]

abbrev ColFn := Nat → Nat → FE2
abbrev Columns := Fin 32 → ColFn × ColFn

private def laneWeights (w : Array FE2) (c : Nat) : Array FE2 :=
  Array.ofFn (n := 25) fun l =>
    sumRangeFE2 64 fun z => FE2.mulK (w.getD (64*l.val+z) 0) (sigma32FK c z)

def columnSet (claim : KClaimF) : Fin 32 → ColFn :=
  let conj := conjugates claim.weights
  fun k =>
    let w := conj k
    let a := laneWeights w 0
    let b := laneWeights w 1
    let seg := cacheEq ((claim.point.map (invFrobFE2 k.val)).drop 12)
    fun c o => if o < 150 then seg (o/25) *
      (if c = 0 then a else b).getD (o%25) 0 else 0

theorem columnSet_eq (claim : KClaimF) (k : Fin 32) :
    columnSet claim k = coeffCol claim k := by
  simp only [columnSet,conjugates_eq,cacheEq_eq]
  rfl

def bank (sp : KClaimF × KClaimF) : Columns :=
  let bot := columnSet sp.1
  let top := columnSet sp.2
  let cols := Array.ofFn fun k : Fin 32 => (bot k, top k)
  fun k => cols[k.val]'(by simp [cols])

theorem bank_eq (sp : KClaimF × KClaimF) (k : Fin 32) :
    bank sp k = (coeffCol sp.1 k, coeffCol sp.2 k) := by
  simp only [bank,Array.getElem_ofFn,columnSet_eq]

def scaleRuns (col : ColFn) (lo : List FE2) : Nat → FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  fun l => m2B (col 0 l) a + m2B (col 1 l) b

theorem scaleRuns_eq (col : ColFn) (lo : List FE2) : scaleRuns col lo = laneScale col lo := by
  funext l
  simp only [scaleRuns,laneScale,m2B_mul]

def bankWeight (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : List FE2 → FE2 :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    fun p =>
      let eval := laneFn inputOpt top r ((p.take 21).drop 1)
      let scale := scaleRuns col p
      sumRangeFE2 150 fun l => m2B (scale l) (eval l)
  else physicalF top claim k

def bundleBank (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) (cols : Columns) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjustedOpt false sp.1 + μ * adjustedOpt true sp.2 + (μ * μ) * o.wEval +
        ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else ts.getD (k.1 - 1) 0
  ⟨fun k =>
    let bot := bankWeight (cols k).1 false sp.1 k
    let top := bankWeight (cols k).2 true sp.2 k
    let a := invFrobFE2 k.1 μ
    let b := invFrobFE2 k.1 (μ * μ)
    ⟨fun pt => bot pt + a * top pt + b * planeOpt o.ry k pt, tK k⟩⟩

theorem bundleBank_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) :
    bundleBank sp o μ ts (bank sp) = bundleOpt sp o μ ts := by
  simp only [bundleBank,bankWeight,bank_eq,bundleOpt,physicalOpt,scaleRuns_eq,m2B_mul]

def bankPhysical (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : DotContext → Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    fun ctx lo hi vs =>
      let state := stateRuns r lo.tail ctx
      let eval := if top then state else
        let input := inputRuns r lo.tail hi vs ctx
        fun l => if l < 25 then input l else state (l-25)
      let scale := scaleRuns col lo
      sumRangeFE2 150 fun l => m2B (scale l) (eval l)
  else fun _ => projectDot (physicalOpt inputOpt top claim k)

def partBank (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    DotContext → Projection :=
  let b := bankPhysical (cols k).1 false sp.1 k
  let t := bankPhysical (cols k).2 true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun ctx lo hi vs => b ctx lo hi vs + a * t ctx lo hi vs + c * plane lo hi vs

theorem partBank_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    partBank (bank sp) sp o μ k = partCache sp o μ k := by
  simp only [partBank,bankPhysical,bank_eq,partCache,physicalCache,
    stateRuns_eq,inputRuns_eq,scaleRuns_eq,m2B_mul]

def dotBank (_x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partBank cols sp o μ k)
  fun lo hi _ vs =>
    let ctx := dotRunsContext lo.tail hi vs
    scalarCache o ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotBank_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotBank x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [bundleBank_eq,← dotShared_eq x sp o μ ts ds lo hi vs hlo hhi]
  simp only [dotBank,dotShared,partBank_eq,dotRunsContext_eq]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotBank
