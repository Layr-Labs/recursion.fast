import SparsePack020
import SparsePages

section ScopeUnifiedDotGather
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem list_range_sum (f : Nat → FE2) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

private theorem prep_read (n : Nat) (f : Nat → FE2) (i : Nat) (h : i < n) :
    (prepareGather n f).getD i gf0 = prepareGatherFactor (f i) := by
  rw [prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left h,Option.getD_some]

theorem gather_sum (n m : Nat) (f g : Nat → FE2) (a b k : Nat) (ha : a+k ≤ n) (hb : b+k ≤ m) :
    dotGFArr (prepareGather n f) (prepareGather m g) a b k =
      ∑ i ∈ range k, f (a+i)*g (b+i) := by
  rw [dotGFArr_eq,sumU_eq,Nat.sub_zero,← List.range_eq_range',list_range_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [prep_read _ _ _ (by omega),prep_read _ _ _ (by omega),multiplyGatherFactors_eq,
    fin_m2U_eq]

/-- The state rows form a rectangular 150 by 20 window. The physical page
    table is shared by all conjugates and the two sponge endpoints. -/
def stateGather (r lo : List FE2) (ctx : DotContext) (pages : Array GatherFactor) : Nat → FE2 :=
  let low := lowPair id 7 r lo
  let tail := m2B (repeated r) (ctx.low 127)
  let weights := prepareGather 20 (cacheEq (r.drop 7))
  fun l => if l < 150 then
    m2B low (dotGFArr weights pages 0 (20*l) 20) + m2B tail (ctx.page (20*l+19))
  else stateRuns r lo ctx l

theorem stateGather_eq (r lo : List FE2) (ctx : DotContext) :
    stateGather r lo ctx (prepareGather 3000 ctx.page) = stateRuns r lo ctx := by
  funext l
  by_cases h : l < 150
  · simp only [stateGather,h,↓reduceIte,stateRuns,sumRangeFE2_eq,m2B_mul]
    rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
    simp only [Nat.zero_add]
  · simp only [stateGather,h,↓reduceIte]

/-- For i in the low 7-bit cube, the ordering t = 17*i mod 128
    has inverse i = 113*t mod 128. For lane l the last l elements
    overflow into the next page. Only the last 16 spill weights are needed. -/
def messageGather (u v : Nat → FE2) (ctx : DotContext) (low : Array GatherFactor) : Nat → FE2 :=
  let base := streamBase/128
  let carries := Array.ofFn fun q : Fin 18 =>
    sumRangeFE2 16 fun t => m2B (v t) (ctx.page (base+q.val+17*t))
  let wt := fun t extra =>
    let i := 113*t%128
    m2B (u i) (carries.getD (17*i/128+extra) 0)
  let direct := prepareGather 128 fun t => wt t 0
  let spill := prepareGather 16 fun t => wt (112+t) 1
  fun l => if l < 17 then
    dotGFArr direct low 0 l (128-l) + dotGFArr spill low (16-l) 0 l
  else messageRuns u v ctx (streamBase+l)

private theorem message_reorder (f : Nat → FE2) :
    ∑ t ∈ range 128, f (113*t%128) = ∑ i ∈ range 128, f i := by
  refine sum_bij (fun t _ => 113*t%128) (fun _ _ => mem_range.mpr (by omega)) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    have := mem_range.mp ha
    have := mem_range.mp hb
    have h1 : 17*(113*a%128)%128 = a := by omega
    have h2 : 17*(113*b%128)%128 = b := by omega
    omega
  · intro i hi
    have := mem_range.mp hi
    exact ⟨17*i%128,mem_range.mpr (by omega),by omega⟩

theorem messageGather_eq (u v : Nat → FE2) (ctx : DotContext) (l : Nat) :
    messageGather u v ctx (prepareGather 128 ctx.low) l = messageRuns u v ctx (streamBase+l) := by
  by_cases hl : l < 17
  · simp only [messageGather,hl,↓reduceIte,messageRuns]
    rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
      gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sumRangeFE2_eq,← message_reorder]
    conv_rhs => arg 1; arg 1; rw [show 128 = (128-l)+l by omega]
    rw [sum_range_add]
    refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
    · have h := mem_range.mp ht
      simp only [Nat.zero_add,Nat.add_zero,m2B_mul]
      let i := 113*t%128
      have hm : 17*i%128 = t := by unfold i; omega
      rw [show (streamBase+l+17*i)%128 = l+t by unfold streamBase; omega,
        show (streamBase+l+17*i)/128-streamBase/128 = 17*i/128 by unfold streamBase; omega]
      exact mul_right_comm _ _ _
    · have h := mem_range.mp ht
      simp only [Nat.zero_add,m2B_mul]
      rw [show 112+(16-l+t) = 128-l+t by omega]
      let i := 113*(128-l+t)%128
      have hm : 17*i%128 = 128-l+t := by unfold i; omega
      rw [show (streamBase+l+17*i)%128 = t by unfold streamBase; omega,
        show (streamBase+l+17*i)/128-streamBase/128 = 17*i/128+1 by unfold streamBase; omega]
      exact mul_right_comm _ _ _
  · simp only [messageGather,hl,↓reduceIte]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotGather

section ScopeUnifiedDotPrepared
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- The fixed-offset continuation suffix touches three pages. Its 35
    low-address products are independent of the requested lane. -/
def suffixGather (w : Nat → FE2) (ctx : DotContext) : Nat → FE2 :=
  let v0 := m2B (w 2048) (ctx.low 127)
  let v1 := sumRangeFE2 3 fun i => m2B (w (2049+i)) (ctx.low i)
  let v2 := sumRangeFE2 31 fun i => m2B (w (2452+i)) (ctx.low (19+i))
  fun a =>
    m2B v0 (ctx.page (a/128+16)) + m2B v1 (ctx.page (a/128+17)) + m2B v2 (ctx.page (a/128+20))

theorem suffixGather_eq (w : Nat → FE2) (ctx : DotContext) (l : Nat)
    (periodic : ∀ i, ctx.low i = ctx.low (i%128)) :
    let a := yAddr 0 l - 1
    let get := fun i => m2B (ctx.low i) (ctx.page (i/128))
    suffixGather w ctx a =
      sumRangeFE2 4 (fun i => m2B (w (2048+i)) (get (a+(2048+i)))) +
      sumRangeFE2 31 (fun i => m2B (w (2452+i)) (get (a+(2452+i)))) := by
  intro a get
  have ha : a%128 = 127 := by unfold a yAddr states rows; omega
  simp only [suffixGather,get,m2B_mul,sumRangeFE2_eq,sum_mul]
  conv_rhs => lhs; rw [show 4 = 3+1 by decide,sum_range_succ',add_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_))
    (sum_congr rfl fun i hi => ?_)
  · simp only [Nat.add_zero]
    rw [periodic (a+2048),show (a+2048)%128=127 by omega,
      show (a+2048)/128=a/128+16 by omega,mul_assoc]
  · have := mem_range.mp hi
    rw [show 2048+(i+1) = 2049+i by omega,periodic (a+(2049+i)),
      show (a+(2049+i))%128=i by omega,show (a+(2049+i))/128=a/128+17 by omega,mul_assoc]
  · have := mem_range.mp hi
    rw [periodic (a+(2452+i)),show (a+(2452+i))%128=19+i by omega,
      show (a+(2452+i))/128=a/128+20 by omega,mul_assoc]

structure Prepared where
  ctx : DotContext
  rows : Array GatherFactor
  digits : Array GatherFactor

def prepared (lo hi : List FE2) (vs : Array FE2) : Prepared :=
  let ctx := dotRunsContext lo hi vs
  ⟨ctx,prepareGather 3000 ctx.page,prepareGather 128 ctx.low⟩

def inputPrepared (r lo hi : List FE2) (vs : Array FE2) (g : Prepared) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w g.ctx
  let msg := messageGather u v g.ctx g.digits
  let cont := continueRuns u v g.ctx
  let tails := suffixGather w g.ctx
  fun l =>
    let a := yAddr 0 l - 1
    cont a - m2B (w 0) (m2B (g.ctx.low a) (g.ctx.page (a/128))) + tails a +
      if l < 17 then
        msg l +
          sumRangeFE2 4 (fun i => m2B (w (2048+i)) (readDot lo hi vs (messageRead (2048+i) l))) +
          sig l
      else 0

theorem inputPrepared_eq (r lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 7) :
    inputPrepared r lo hi vs (prepared lo hi vs) = inputRuns r lo hi vs (dotRunsContext lo hi vs) := by
  have hp (i : Nat) : (dotRunsContext lo hi vs).low i = (dotRunsContext lo hi vs).low (i%128) := by
    simp only [dotRunsContext_eq,dotContext_eq,eqAtFB_eq]
    exact (by simpa only [hlo,show (2:Nat)^7 = 128 by decide] using eqAtF_mod lo i)
  funext l
  simp only [inputPrepared,inputRuns,prepared,messageGather_eq,suffixGather_eq _ _ _ hp,add_assoc]

def physicalPrepared (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : Prepared → Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    fun ctx lo hi vs =>
      let state := stateGather r lo.tail ctx.ctx ctx.rows
      let eval := if top then state else
        let input := inputPrepared r lo.tail hi vs ctx
        fun l => if l < 25 then input l else state (l-25)
      let scale := scaleRuns col lo
      sumRangeFE2 150 fun l => m2B (scale l) (eval l)
  else fun _ => projectDot (physicalOpt inputOpt top claim k)

theorem physicalPrepared_eq (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32)
    (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 8) :
    physicalPrepared col top claim k (prepared lo.tail hi vs) lo hi vs =
      bankPhysical col top claim k (dotRunsContext lo.tail hi vs) lo hi vs := by
  have h := inputPrepared_eq (coeffRow claim k) lo.tail hi vs (by simp [hlo])
  simp only [prepared] at h
  by_cases hc : claim.point.length = 15 <;>
    simp only [physicalPrepared,bankPhysical,hc,↓reduceIte,prepared,stateGather_eq,h]

def partPrepared (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    Prepared → Projection :=
  let b := physicalPrepared (cols k).1 false sp.1 k
  let t := physicalPrepared (cols k).2 true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun ctx lo hi vs => b ctx lo hi vs + a * t ctx lo hi vs + c * plane lo hi vs

theorem partPrepared_eq (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult)
    (μ : FE2) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 8) :
    partPrepared cols sp o μ k (prepared lo.tail hi vs) lo hi vs =
      partBank cols sp o μ k (dotRunsContext lo.tail hi vs) lo hi vs := by
  simp only [partPrepared,partBank,physicalPrepared_eq _ _ _ _ lo hi vs hlo]

def dotPrepared (_x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partPrepared cols sp o μ k)
  fun lo hi _ vs =>
    let ctx := prepared lo.tail hi vs
    scalarCache o ctx.ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotPrepared_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotPrepared x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [← dotBank_eq x sp o μ ts ds lo hi vs hlo hhi]
  have hctx : (prepared lo.tail hi vs).ctx = dotRunsContext lo.tail hi vs := rfl
  simp only [dotPrepared,dotBank,Array.getElem_ofFn,partPrepared_eq _ _ _ _ _ lo hi vs hlo,hctx]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedDotPrepared

section ScopeSparseWeight
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Keep each page's low coordinates and interpolate the page values at
    their new physical addresses. -/
def reindex (f : List FE2 → FE2) (p : List FE2) :=
  ∑ d ∈ range 256, eqAtFB (p.drop 13) (SparsePages.dst d) * f (p.take 13 ++ bitsF d 8)

theorem sparse_bits (i : Nat) : ∀ a b : Nat, (bitsF i (a+b) : List FE2) =
    bitsF i a ++ bitsF (i / 2^a) b := by
  intro a
  induction a generalizing i with
  | zero => intro; simp [bitsF]
  | succ a ih =>
    intro b
    rw [show a+1+b=a+b+1 by omega,bitsF,bitsF,ih (i/2) b,
      Nat.div_div_eq_div_mul,← pow_succ']
    rfl

theorem sparse_shift : ∀ m n a : Nat, (bitsF (n+2^m*a) m : List FE2) = bitsF n m
  | 0, _, _ => rfl
  | m+1,n,a => by
    have e : 2^(m+1)*a = 2*(2^m*a) := by ring
    rw [bitsF,bitsF,show (n+2^(m+1)*a)%2=n%2 by omega,
      show (n+2^(m+1)*a)/2=n/2+2^m*a by omega,sparse_shift m (n/2) a]

theorem reindex_cube (f : List FE2 → FE2) (i : Nat) (hi : i < 2^21) :
    reindex f (bitsF i 21) = f (bitsF (SparsePages.move SparsePages.src 8192 i) 21) := by
  let a := i/8192
  have ha : a < 256 := by unfold a; omega
  have hs : SparsePages.src a < 256 := (SparsePages.pages ⟨a,ha⟩).2.1
  have he : SparsePages.dst (SparsePages.src a) = a := (SparsePages.pages ⟨a,ha⟩).2.2.2.1
  have h (d : Nat) (hd : d < 256) :
      eqAtFB ((bitsF i 21).drop 13) (SparsePages.dst d) =
        if SparsePages.dst d = a then 1 else 0 := by
    rw [sparse_bits i 13 8,List.drop_left' (bitsF_length i 13),eqAtFB_eq]
    exact eqAtF_bitsF_lt (m:=8) ha (SparsePages.pages ⟨d,hd⟩).1
  rw [reindex,sum_eq_single (SparsePages.src a)]
  · rw [h _ hs,ite_eq_left he,one_mul,sparse_bits i 13 8,List.take_left' (bitsF_length i 13),
      sparse_bits (SparsePages.move _ _ i) 13 8]
    change f (bitsF i 13 ++ bitsF (SparsePages.src a) 8) =
      f (bitsF (SparsePages.src a * 8192+i%8192) 13 ++ bitsF ((SparsePages.src a * 8192+i%8192)/8192) 8)
    rw [show (SparsePages.src a * 8192+i%8192)/8192=SparsePages.src a by omega,
      show SparsePages.src a * 8192+i%8192=i%8192+2^13*SparsePages.src a by omega,
      sparse_shift,← sparse_shift 13 (i%8192) (i/8192),
      show i%8192+2^13*(i/8192)=i by omega]
  · intro d hd hn
    have hu : SparsePages.src (SparsePages.dst d) = d := (SparsePages.pages ⟨d,mem_range.mp hd⟩).2.2.1
    rw [h d (mem_range.mp hd),ite_eq_right (fun e => hn (hu.symm.trans (congrArg _ e))),zero_mul]
  · exact fun hn => absurd (mem_range.mpr hs) hn

end Packed674.Unified.Terminal.Grid
end ScopeSparseWeight

section ScopeSparseClaim
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

def physical (c : FClaim) : FClaim := ⟨reindex c.f,c.v⟩

private theorem ma_sum {n : Nat} {α : Type} (s : Finset α) (f : α → List E2 → E2)
    (h : ∀ i, IsMA n (f i)) : IsMA n (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMA_const 0 n
  | @insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

private theorem from_mle {n : Nat} {c : StackClaim6} (h : Ring.Claim.Mle n c) :
    IsMA n c.1 := by
  have hm := (multiaffine_iff_mle n c).mpr h
  refine (ma_sum univ (fun i : Fin (2^n) => fun p => c.1 (boolPt n i) * eqPt (boolPt n i) p)
    (fun i => (isMA_eqPt _ n).smul _)).congr ?_
  exact fun p hp => (hm p hp).symm

private theorem freeze {m : Nat} (s : List E2) :
    ∀ {f : List E2 → E2}, IsMA (m+s.length) f → IsMA m (fun p => f (p ++ s)) := by
  induction m with
  | zero => intro f _; trivial
  | succ m ih =>
    intro f h
    rw [show m+1+s.length=m+s.length+1 by omega] at h
    exact ⟨fun t p hp => h.1 t (p ++ s) (by rw [List.length_append,hp]),ih h.2.1,ih h.2.2⟩

theorem cube_map (n d : Nat) :
    (boolPt n d).map FE2.ofE2 = bitsF d n := by
  rw [Ty.boolPt_eq_bitsF,← map_bitsF tE d n]
  exact map_ofE2_toE2 _

theorem physical_cube (c : FClaim) (i : Nat) (hi : i < 2^21) :
    (physical c).dec.1 (boolPt 21 i) =
      c.dec.1 (boolPt 21 (SparsePages.move SparsePages.src 8192 i)) := by
  simp only [physical,FClaim.dec,cube_map,reindex_cube _ _ hi]

attribute [local irreducible] IsMA

set_option maxHeartbeats 55000 in
private theorem mixed (k m : Nat) (t : List E2) (ht : t.length = m)
    (g : List E2 → E2) (h : IsMA (k+m) g) (d : Nat) :
    IsMA (k+m) (fun p => g (p.take k ++ t) * eqAtF (p.drop k) d) := by
  subst m
  exact (isMA_eqAtF t.length d).mul_split k (f := fun a => g (a ++ t)) (freeze (m := k) t (f := g) h)

set_option maxHeartbeats 90000 in
theorem physical_mle (c : FClaim) (h : Ring.Claim.Mle 21 c.dec) :
    Ring.Claim.Mle 21 (physical c).dec := by
  have hc := from_mle h
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  let f := fun d : Nat => fun p : List E2 =>
    c.dec.1 (p.take 13 ++ boolPt 8 d) * eqAtF (p.drop 13) (SparsePages.dst d)
  have aff (d : Nat) : IsMA 21 (f d) := by
    exact mixed 13 8 (boolPt 8 d) (by simp [boolPt]) c.dec.1 hc (SparsePages.dst d)
  refine (ma_sum (range 256) f aff).congr ?_
  intro p _
  simp only [physical,FClaim.dec,reindex,← coe_tE,map_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [f,FClaim.dec,coe_tE,toE2_mul',eqAtFB_eq,toE2_eqAtF,
    ← List.map_drop,← List.map_take,List.map_append,cube_map,map_toE2_ofE2,mul_comm]

end Packed674.Unified.Terminal.Grid
end ScopeSparseClaim
