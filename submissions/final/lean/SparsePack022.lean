import SparseFusion

section ScopeSparseComponents
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def pageRead (ctx : DotContext) : Read → FE2
  | .tap i => m2B (ctx.low i) (ctx.page (i/128))
  | .const _ => 0
  | .add a b => pageRead ctx a + pageRead ctx b

theorem pageRead_eq (lo hi : List FE2) (vs : Array FE2) (r : Read) :
    pageRead (dotRunsContext lo hi vs) r = readDot lo hi vs r := by
  induction r with
  | tap i => simp only [pageRead,readDot,dotRunsContext_eq,dotContext_eq,gather,m2B_mul]
  | const _ => rfl
  | add a b ha hb => rw [pageRead,readDot,ha,hb]

theorem Fuses.read (low : Pages) (r : Read) : Fuses (fun p => pageRead ⟨low,p⟩ r) := by
  induction r with
  | tap i => simp only [pageRead,m2B_mul]; exact scale _ (cell _)
  | const _ => exact zero
  | add a b ha hb => exact add ha hb

def prepPages (ctx : DotContext) : Prepared :=
  ⟨ctx,prepareGather 3000 ctx.page,prepareGather 128 ctx.low⟩

def inputPages (r : List FE2) (g : Prepared) : Nat → FE2 :=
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
          sumRangeFE2 4 (fun i => m2B (w (2048+i)) (pageRead g.ctx (messageRead (2048+i) l))) +
          sig l
      else 0

theorem inputPages_eq (r lo hi : List FE2) (vs : Array FE2) :
    inputPages r (prepared lo hi vs) = inputPrepared r lo hi vs (prepared lo hi vs) := by
  simp only [inputPages,inputPrepared,prepared,pageRead_eq]

theorem Fuses.suffix (w low : Pages) (a : Nat) :
    Fuses (fun p => suffixGather w ⟨low,p⟩ a) := by
  simp only [suffixGather,m2B_mul]
  exact add (add (scale _ (cell _)) (scale _ (cell _))) (scale _ (cell _))

theorem Fuses.input (r : List FE2) (low : Pages) (l : Nat) :
    Fuses (fun p => inputPages r (prepPages ⟨low,p⟩) l) := by
  have hm (u v p : Pages) : messageGather u v ⟨low,p⟩ (prepareGather 128 low) l =
      messageRuns u v ⟨low,p⟩ (streamBase+l) := messageGather_eq u v ⟨low,p⟩ l
  simp only [inputPages,prepPages,hm,continueRuns_eq,messageRuns_eq,m2B_mul]
  refine add (add (sub (stride _ _ _ _ _ _) (scale _ (scale _ (cell _)))) (suffix _ _ _)) ?_
  by_cases h : l < 17
  · simp only [h,↓reduceIte]
    refine add (add (stride _ _ _ _ _ _) ?_) (sig _ _ _)
    exact run _ (fun i p => splitEq r (2048+i) * pageRead ⟨low,p⟩ (messageRead (2048+i) l))
      (fun i => scale _ (read _ _))
  · simp only [h,↓reduceIte]; exact zero

def physicalPages (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) :
    Prepared → List FE2 → FE2 :=
  let r := coeffRow claim k
  fun ctx lo =>
    let state := stateGather r lo.tail ctx.ctx ctx.rows
    let eval := if top then state else
      let input := inputPages r ctx
      fun l => if l < 25 then input l else state (l-25)
    let scale := scaleRuns col lo
    sumRangeFE2 150 fun l => m2B (scale l) (eval l)

theorem physicalPages_eq (col : ColFn) (top : Bool) (c : KClaimF) (k : Fin 32)
    (lo hi : List FE2) (vs : Array FE2) (h : c.point.length = 15) :
    physicalPages col top c k (prepared lo.tail hi vs) lo =
      physicalPrepared col top c k (prepared lo.tail hi vs) lo hi vs := by
  simp only [physicalPages,physicalPrepared,h,↓reduceIte,inputPages_eq]

theorem Fuses.physical (col : ColFn) (top : Bool) (c : KClaimF) (k : Fin 32)
    (lo : List FE2) (low : Pages) :
    Fuses (fun p => physicalPages col top c k (prepPages ⟨low,p⟩) lo) := by
  let r := coeffRow c k
  let eval := fun l (p : Pages) => if top then stateRuns r lo.tail ⟨low,p⟩ l else
    if l < 25 then inputPages r (prepPages ⟨low,p⟩) l else stateRuns r lo.tail ⟨low,p⟩ (l-25)
  have he (l : Nat) : Fuses (eval l) := by
    cases top
    · by_cases h : l < 25
      · simp only [eval,h,Bool.false_eq_true,↓reduceIte]; exact input _ _ _
      · simp only [eval,h,Bool.false_eq_true,↓reduceIte]; exact state _ _ _ _
    · exact state _ _ _ _
  have hs (r : List FE2) (p : Pages) :
      stateGather r lo.tail ⟨low,p⟩ (prepareGather 3000 p) = stateRuns r lo.tail ⟨low,p⟩ :=
    stateGather_eq r lo.tail ⟨low,p⟩
  simp only [physicalPages,prepPages,hs,m2B_mul,ite_apply]
  exact run _ (fun l p => scaleRuns col lo l * eval l p) (fun l => scale _ (he l))

end Packed674.Unified.Terminal.Grid
end ScopeSparseComponents

section ScopeSparsePlanes
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def planePages (r : List FE2) (k : Fin 32) : Pages → List FE2 → FE2 :=
  let fixed := sumRangeFE2 128 (planePage k (r.drop 14))
  let f := invFrobFE2 k.val
  let rl := r.take 14
  let weights := Array.ofFn fun i : Fin 64 => f (eqAtFB (rl.drop 8) i.val)
  fun p lo => m2B (m2B (lowPair f 8 rl lo) fixed)
    (sumRangeFE2 64 (fun i => m2B (weights.getD i 0) (p (8128+i))))

private theorem factor (a b : FE2) (w : Array FE2) (hi : List FE2) (vs : Array FE2) :
    a * b * sumRangeFE2 64 (fun i => w.getD i 0 * pageDot hi vs (8128+i)) =
    a * eqAtFB hi 63 * b * sumRangeFE2 64 (fun i => w.getD i 0 * vs.getD (i+64) 0) := by
  simp only [sumRangeFE2_eq,mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  have h := mem_range.mp hi'
  rw [pageDot,show (8128+i)/128=63 by omega,show (8128+i)%128=i+64 by omega]
  ac_rfl

theorem planePages_eq (r : List FE2) (k : Fin 32) (lo hi : List FE2) (vs : Array FE2) :
    planePages r k (pageDot hi vs) lo = planeDot r k lo hi vs := by
  simp only [planePages,planeDot,m2B_mul]
  exact factor _ _ _ _ _

theorem Fuses.plane (r : List FE2) (k : Fin 32) (lo : List FE2) :
    Fuses (fun p => planePages r k p lo) := by
  intro rows
  simp only [planePages,m2B_mul,sumRangeFE2_eq,mul_sum]
  exact sum_comm

def partPages (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) : Prepared → List FE2 → FE2 :=
  let b := physicalPages (cols k).1 false sp.1 k
  let t := physicalPages (cols k).2 true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planePages o.ry k
  fun ctx lo => b ctx lo + a * t ctx lo + c * plane ctx.ctx.page lo

theorem partPages_eq (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) (lo hi : List FE2) (vs : Array FE2)
    (hb : sp.1.point.length = 15) (ht : sp.2.point.length = 15) :
    partPages cols sp o μ k (prepared lo.tail hi vs) lo =
      partPrepared cols sp o μ k (prepared lo.tail hi vs) lo hi vs := by
  have hp : (prepared lo.tail hi vs).ctx.page = pageDot hi vs := by
    simp only [prepared,dotRunsContext_eq,dotContext_eq]
  simp only [partPages,partPrepared,physicalPages_eq _ _ _ _ _ _ _ hb,
    physicalPages_eq _ _ _ _ _ _ _ ht,hp,planePages_eq]

theorem Fuses.part (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) (lo : List FE2) (low : Pages) :
    Fuses (fun p => partPages cols sp o μ k (prepPages ⟨low,p⟩) lo) := by
  simp only [partPages]
  exact add (add (physical _ _ _ _ _ _) (scale _ (physical _ _ _ _ _ _))) (scale _ (plane _ _ _))

end Packed674.Unified.Terminal.Grid
end ScopeSparsePlanes

section ScopeSparsePrepared
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def sparseContext (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  let base := dotRunsContext lo hi vs
  ⟨base.low,fun j => base.page (SparsePages.move SparsePages.dst 32 (j%8192))⟩

theorem sparseContext_eq (lo hi : List FE2) (vs : Array FE2) :
    sparseContext lo hi vs = ⟨eqAtFB lo,sparsePage hi vs⟩ := by
  simp only [sparseContext,dotRunsContext_eq,dotContext_eq]
  rfl

theorem sparsePage_eq (hi : List FE2) (vs : Array FE2) (j : Nat) :
    sparsePage hi vs j =
      ∑ q ∈ range 64, pageDot (bitsF q 6) (sparseRow hi vs q) j := by
  let k := j/128%64
  have hk : k < 64 := Nat.mod_lt _ (by decide)
  have he (q : Nat) (hq : q < 64) :
      eqAtFB (bitsF q 6) (j/128) = if k=q then 1 else 0 := by
    rw [eqAtFB_eq,eqAtF_mod (bitsF q 6) (j/128),bitsF_length]
    exact eqAtF_bitsF_lt hq hk (m:=6)
  simp only [pageDot]
  rw [sum_eq_single k]
  · rw [he _ hk,ite_eq_left rfl,one_mul]
    have h := sparseRow_get hi vs k (j%128) (Nat.mod_lt _ (by decide))
    simp only [List.getD_eq_getElem?_getD,Array.getElem?_toList] at h
    rw [Array.getD_eq_getD_getElem?,h,show j%128+128*k=j%8192 by unfold k; omega]
    simp only [sparsePage,Nat.mod_mod]
  · intro q hq hn
    rw [he _ (mem_range.mp hq),ite_eq_right (Ne.symm hn),zero_mul]
  · exact fun hn => absurd (mem_range.mpr hk) hn

def byPages (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) : DotContext → List FE2 → FE2 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partPages cols sp o μ k)
  fun ctx lo =>
    let g := prepPages ctx
    scalarCache o ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 g lo)

theorem byPages_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns)
    (lo hi : List FE2) (vs : Array FE2) (hb : sp.1.point.length = 15) (ht : sp.2.point.length = 15) :
    byPages sp o μ ds cols ⟨eqAtFB lo.tail,pageDot hi vs⟩ lo =
      dotPrepared x sp o μ ts ds cols lo hi vs.toList vs := by
  rw [← dotContext_eq,← dotRunsContext_eq]
  have hp : prepPages (dotRunsContext lo.tail hi vs) = prepared lo.tail hi vs := rfl
  have hctx : (prepared lo.tail hi vs).ctx = dotRunsContext lo.tail hi vs := rfl
  simp only [byPages,dotPrepared,Array.getElem_ofFn,hp,hctx,partPages_eq _ _ _ _ _ _ _ _ hb ht]

end Packed674.Unified.Terminal.Grid
end ScopeSparsePrepared

section ScopeSparseFused
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem Fuses.byPages (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) (lo : List FE2) (low : Pages) :
    Fuses (fun p => Grid.byPages sp o μ ds cols ⟨low,p⟩ lo) := by
  intro rows
  simp only [Grid.byPages,Array.getElem_ofFn]
  have h := scalar o lo low rows
  dsimp only at h
  rw [h,sum_add_distrib,← mul_sum]
  refine congrArg (_ + ·) (congrArg (_ * ·) ?_)
  rw [sum_comm (s := range 64)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range 64)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  exact congrArg (_ * ·) (part cols sp o μ ⟨8*i.val+j.val,by omega⟩ lo low rows)

/-- Fuse the 64 basis evaluations using one remapped page table for
    every component. Keep the basis formula for unshaped sponge claims. -/
def dotFused (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    let eval := byPages sp o μ ds cols
    fun lo hi _ vs => eval (sparseContext lo.tail hi vs) lo
  else dotBasis x sp o μ ts ds cols

theorem dotFused_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotFused x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (reindex (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f)
        lo hi vs.toList := by
  rw [← dotBasis_eq x sp o μ ts ds lo hi vs hlo hhi,dotFused]
  split
  next h =>
    let rows := fun q => pageDot (bitsF q 6) (sparseRow hi vs q)
    have hp : sparsePage hi vs = fun j => ∑ q ∈ range 64, rows q j := funext (sparsePage_eq hi vs)
    simp only [sparseContext_eq,hp,dotBasis,sumRangeFE2_eq]
    exact (Fuses.byPages sp o μ ds (bank sp) lo (eqAtFB lo.tail) rows).trans
      (sum_congr rfl fun q _ => byPages_eq x sp o μ ts ds (bank sp) lo (bitsF q 6)
        (sparseRow hi vs q) h.1 h.2)
  · rfl

end Packed674.Unified.Terminal.Grid
end ScopeSparseFused

section ScopeSparsePeriodic
namespace Packed674.Unified.Terminal.Grid.Periodic
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- On the 3,000 pages occupied by state rows the sparse permutation never
    changes a low digit. A crossing row spans at most two high digits. -/
theorem move (j : Nat) (hj : j < 3000) :
    SparsePages.move SparsePages.dst 32 (j%8192) =
      128 * (SparsePages.dst (4*(j/128))/4) + j%128 := by
  unfold SparsePages.move SparsePages.dst SparsePages.packed SparsePages.transpose
  simp only [ite_eq_left (show j%8192/32 < 94 by omega),ite_eq_left (show 4*(j/128) < 94 by omega)]
  omega

structure Basis where
  high : Pages
  digit : Pages
  digits : Array GatherFactor
  prepared : digits = prepareGather 128 digit

def Supports (b : Basis) (ctx : DotContext) : Prop :=
  ∀ j < 3000, ctx.page j = b.high (j/128) * b.digit (j%128)

def basis (high : Pages) (vs : Array FE2) : Basis :=
  let digit := fun i => vs.getD i 0
  ⟨fun q => high (SparsePages.dst (4*q)/4),digit,prepareGather 128 digit,rfl⟩

theorem supports (lo hi : List FE2) (vs : Array FE2) :
    Supports (basis (eqAtFB hi) vs) (sparseContext lo hi vs) := by
  intro j hj
  rw [sparseContext_eq]
  simp only [sparsePage,pageDot,move j hj,basis]
  rw [Nat.mul_add_div (by decide : 0 < 128),Nat.div_eq_of_lt (by omega : j%128 < 128),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_mod]

def split (w digits : Array GatherFactor) (a : Nat) : FE2 × FE2 :=
  let cut := min 20 (128-a)
  (dotGFArr w digits 0 a cut, dotGFArr w digits cut 0 (20-cut))

def table (w digits : Array GatherFactor) :=
  Array.ofFn fun i : Fin 32 => split w digits (20*i.val%128)

def row (t : Array (FE2 × FE2)) (high : Pages) (l : Nat) : FE2 :=
  let x := t.getD (l%32) (0,0)
  let q := 20*l/128
  m2B (high q) x.1 + m2B (high (q+1)) x.2

theorem row_eq (b : Basis) (ctx : DotContext) (hb : Supports b ctx)
    (w : Pages) (l : Nat) (hl : l < 150) :
    row (table (prepareGather 20 w) b.digits) b.high l =
      ∑ i ∈ range 20, w i * ctx.page (20*l+i) := by
  let a := 20*l%128
  let cut := min 20 (128-a)
  have hc : cut ≤ 20 := min_le_left _ _
  have fit : a+cut ≤ 128 := by unfold cut a; omega
  have ha : 20*(l%32)%128 = a := by unfold a; omega
  simp only [row,table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (show l%32 < 32 by omega),Option.getD_some,ha,split,m2B_mul]
  rw [b.prepared,gather_sum _ _ _ _ _ _ _ (by omega) fit,
      gather_sum _ _ _ _ cut _ _ (by omega) (by omega)]
  have hs (f : Nat → FE2) : (∑ i ∈ range 20, f i) =
      (∑ i ∈ range cut, f i) + ∑ i ∈ range (20-cut), f (cut+i) := by
    simpa only [Nat.add_sub_of_le hc] using sum_range_add f cut (20-cut)
  rw [hs (fun i => w i * ctx.page (20*l+i)),mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [hb _ (by omega),show (20*l+i)/128=20*l/128 by unfold a at fit; omega,
      show (20*l+i)%128=a+i by unfold a at fit ⊢; omega,Nat.zero_add]
    ac_rfl
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hc' : cut = 128-a := by unfold cut at *; omega
    rw [hb _ (by omega),show (20*l+(cut+i))/128=20*l/128+1 by unfold a at hc'; omega,
        show (20*l+(cut+i))%128=i by unfold a at hc'; omega,Nat.zero_add]
    ac_rfl

end Packed674.Unified.Terminal.Grid.Periodic
end ScopeSparsePeriodic

section ScopeSparseStripes
namespace Packed674.Unified.Terminal.Grid.Stripes
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Split the repeated 449-word reads at the page crossings of both tapes. -/
def spansX : List (Nat × Nat) := [(0,68),(68,128),(196,128),(324,125)]
def spansY : List (Nat × Nat) :=
  [(0,68),(68,56),(124,72),(196,56),(252,72),(324,56),(380,69)]

def covers (off : Nat) (i : Nat) : List (Nat × Nat) → Bool
  | [] => i == 449
  | (a,n)::xs => decide (i = a ∧ 0 < n ∧ a+n ≤ 449 ∧
      (60+a)%128+n ≤ 128 ∧ (off+a)%128+n ≤ 128) && covers off (a+n) xs

theorem coversX : covers 60 0 spansX = true := by decide
theorem coversY : covers 4 0 spansY = true := by decide

def prepare (u low : Pages) (off : Nat) (xs : List (Nat × Nat)) :=
  xs.map fun (a,n) =>
    (a,sumRangeFE2 n fun i => m2B (u ((60+a)%128+i)) (low ((off+a)%128+i)))

def apply (weights : List (Nat × FE2)) (v page : Pages) (a b : Nat) : FE2 :=
  (weights.map fun (s,x) => m2B x (m2B (v ((a+s)/128)) (page ((b+s)/128)))).sum

def Period (f : Pages) := ∀ j, f j = f (j%128)

theorem eq_period (p : List FE2) (hp : p.length = 7) : Period (eqAtFB p) := by
  intro j
  rw [eqAtFB_eq,eqAtFB_eq,eqAtF_mod p j,hp]
  rfl

theorem valid (u low v page : Pages) (hu : Period u) (hl : Period low)
    (a b off : Nat) (ha : a%128 = 60) (hb : b%128 = off)
    (xs : List (Nat × Nat)) (j : Nat) (hx : covers off j xs = true) :
    apply (prepare u low off xs) v page a b =
      ∑ i ∈ range (449-j), u (a+(j+i)) * v ((a+(j+i))/128) *
        (low (b+(j+i)) * page ((b+(j+i))/128)) := by
  induction xs generalizing j with
  | nil =>
    simp only [covers,beq_iff_eq] at hx
    simp [apply,prepare,hx]
  | cons pair xs ih =>
    obtain ⟨s,n⟩ := pair
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨⟨rfl,hn,hle,hu',hl'⟩,ht⟩ := hx
    simp only [prepare,List.map_cons,apply,List.sum_cons,m2B_mul,sumRangeFE2_eq]
    simp only [prepare,apply,m2B_mul,sumRangeFE2_eq] at ih
    rw [ih _ ht,show 449-j=n+(449-(j+n)) by omega,sum_range_add,sum_mul]
    simp only [Nat.add_assoc]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have eq (z r : Nat) (hz : z%128=r) (hf : (r+j)%128+n ≤ 128) :
        (z+(j+i))%128=(r+j)%128+i ∧ (z+(j+i))/128=(z+j)/128 := by omega
    obtain ⟨h1,h2⟩ := eq a 60 ha hu'
    obtain ⟨h3,h4⟩ := eq b off hb hl'
    rw [hu (a+(j+i)),hl (b+(j+i)),h1,h2,h3,h4]
    ac_rfl

theorem block (u low v page : Pages) (hu : Period u) (hl : Period low)
    (a b off : Nat) (ha : a%128 = 60) (hb : b%128 = off)
    (xs : List (Nat × Nat)) (hx : covers off 0 xs = true) :
    apply (prepare u low off xs) v page a b =
      sumRangeFE2 449 fun i => m2B (m2B (u (a+i)) (v ((a+i)/128)))
        (m2B (low (b+i)) (page ((b+i)/128))) := by
  simpa only [sumRangeFE2_eq,Nat.zero_add,Nat.sub_zero,m2B_mul] using
    valid u low v page hu hl a b off ha hb xs 0 hx

def reduce (wx wy : List (Nat × FE2)) (v page : Pages) (last : FE2) :=
  sumRangeFE2 17 (fun l => apply wx v page (xsY+512*l+60) (xAddr 0 l)) +
    (sumRangeFE2 4 (fun l => apply wy v page (ysY+512*l+60) (yAddr 2052 l)) + last)

def full (u low v page : Pages) (n : Nat) (last : FE2) :=
  let cell := fun a b => m2B (m2B (u a) (v (a/n))) (m2B (low b) (page (b/128)))
  sumRangeFE2 17 (fun l => sumRangeFE2 449 fun i => cell (xsY+512*l+60+i) (xAddr 0 l+i)) +
    (sumRangeFE2 4 (fun l => sumRangeFE2 449 fun i => cell (ysY+512*l+60+i) (yAddr 2052 l+i)) + last)

def reads (u low v page : Pages) (n m : Nat) (last : FE2) :=
  if n = 128 ∧ m = 7 then
    reduce (prepare u low 60 spansX) (prepare u low 4 spansY) v page last
  else full u low v page n last

theorem reads_eq (r lo : List FE2) (v page : Pages) (last : FE2) :
    reads (eqAtFB (r.take 7)) (eqAtFB lo) v page (2^(r.take 7).length) lo.length last =
    full (eqAtFB (r.take 7)) (eqAtFB lo) v page (2^(r.take 7).length) last := by
  unfold reads
  split
  next h =>
    have len : (r.take 7).length = 7 := by
      by_contra hn
      have hh : (r.take 7).length < 7 := by simp only [List.length_take] at *; omega
      have le := Nat.pow_le_pow_right (n:=2) (by decide) (show (r.take 7).length ≤ 6 by omega)
      omega
    have hu := eq_period _ len
    have hl := eq_period _ h.2
    have x (l : Nat) := block _ _ v page hu hl (xsY+512*l+60) (xAddr 0 l) 60
      (by unfold xsY pubY sigY trY; omega) (by unfold xAddr xBase; omega) _ coversX
    have y (l : Nat) := block _ _ v page hu hl (ysY+512*l+60) (yAddr 2052 l) 4
      (by unfold ysY xsY pubY sigY trY; omega) (by unfold yAddr states rows; omega) _ coversY
    simp only [reduce,full,h.1,x,y]
  · rfl

/-- Only one contiguous interval contributes to each signature page. -/
def slice (f : Nat → FE2) (q : Fin 4) :=
  let a := 128*q.val-60
  let b := min 449 (128*(q.val+1)-60)
  sumRangeFE2 (b-a) (fun i => f (a+i))

theorem slice_eq (f : Nat → FE2) (q : Fin 4) :
    slice f q = sumRangeFE2 449 fun i => if (60+i)/128 = q.val then f i else 0 := by
  let a := 128*q.val-60
  let b := min 449 (128*(q.val+1)-60)
  let g := fun i : Nat => if (60+i)/128 = q.val then f i else 0
  have ha : a ≤ b := by unfold a b; omega
  have hb : b ≤ 449 := min_le_left _ _
  rw [slice,sumRangeFE2_eq,sumRangeFE2_eq]
  change _ = ∑ i ∈ range 449, g i
  conv_rhs => rw [show 449 = a+((b-a)+(449-b)) by omega,sum_range_add,sum_range_add]
  have before : ∑ i ∈ range a, g i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by unfold a at *; omega)
  have after : ∑ i ∈ range (449-b), g (a+(b-a+i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by unfold b at *; omega)
  rw [before,after,zero_add,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  exact (ite_eq_left (by unfold a b at *; omega)).symm

end Packed674.Unified.Terminal.Grid.Stripes

namespace Packed674.Unified.Terminal.Grid.Periodic
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Absorb the lane-independent scaling and the last repeated row before
    contracting with high page weights. Only four of 32 residues cross. -/
def scaled (w : Array GatherFactor) (b : Basis) (low tail : FE2) :=
  Array.ofFn fun i : Fin 32 =>
    let a := 20*i.val%128
    let x := Periodic.split w b.digits a
    let extra := m2B tail (b.digit ((a+19)%128))
    if a+19 < 128 then (m2B low x.1 + extra,m2B low x.2)
    else (m2B low x.1,m2B low x.2 + extra)

def fastRow (t : Array (FE2 × FE2)) (high : Pages) (l : Nat) : FE2 :=
  let x := t.getD (l%32) (0,0)
  let q := 20*l/128
  let left := m2B (high q) x.1
  if x.2 = 0 then left else left + m2B (high (q+1)) x.2

theorem fastRow_eq (t : Array (FE2 × FE2)) (high : Pages) (l : Nat) :
    fastRow t high l = row t high l := by
  simp only [fastRow,row,m2B_mul]
  split <;> simp_all

theorem scaled_eq (b : Basis) (ctx : DotContext) (hb : Supports b ctx)
    (w : Array GatherFactor) (low tail : FE2) (l : Nat) (hl : l < 150) :
    fastRow (scaled w b low tail) b.high l =
      m2B low (row (table w b.digits) b.high l) + m2B tail (ctx.page (20*l+19)) := by
  rw [fastRow_eq,hb _ (by omega)]
  simp only [row,scaled,table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (show l%32 < 32 by omega),Option.getD_some,
    show 20*(l%32)%128=20*l%128 by omega,
    show (20*l%128+19)%128=(20*l+19)%128 by omega,m2B_mul]
  split
  · rw [show (20*l+19)/128=20*l/128 by omega]
    simp only [mul_add]
    ac_rfl
  · rw [show (20*l+19)/128=20*l/128+1 by omega]
    simp only [mul_add]
    ac_rfl

/- Twenty slots start at a multiple of four. Contract the two low bits of
   their equality polynomial once per digit block, leaving five weights
   for each of the 32 possible starts. This works for arbitrary digits. -/
def blocks (u : Pages) (b : Basis) : Array GatherFactor :=
  let w := prepareGather 4 u
  prepareGather 32 fun j => dotGFArr w b.digits 0 (4*j) 4

def blockRows (u v : Pages) (b : Basis) (low tail : FE2) :=
  let d := blocks u b
  let w := prepareGather 5 (fun j => m2B low (v j))
  Array.ofFn fun i : Fin 32 =>
    let a := 5*i.val%32
    let cut := min 5 (32-a)
    let x := dotGFArr w d 0 a cut
    let extra := m2B tail (b.digit ((4*a+19)%128))
    if cut = 5 then (x + extra, 0)
    else (x, dotGFArr w d cut 0 (5-cut) + extra)

private theorem block_dot (p : List FE2) (hp : 2 ≤ p.length) (b : Basis) (low : FE2)
    (a c n : Nat) (ha : a+n ≤ 5) (hc : c+n ≤ 32) :
    dotGFArr (prepareGather 5 (fun j => m2B low (eqAtFB (p.drop 2) j)))
      (blocks (eqAtFB (p.take 2)) b) a c n =
    m2B low (dotGFArr (prepareGather 20 (eqAtFB p)) b.digits (4*a) (4*c) (4*n)) := by
  rw [blocks,b.prepared,gather_sum _ _ _ _ _ _ _ ha hc,
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sum_range_mulW,m2B_mul,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have ht : (p.take 2).length = 2 := by simp [Nat.min_eq_left hp]
  have hs (k : Nat) : eqAtFB p k = eqAtFB (p.take 2) (k%4) * eqAtFB (p.drop 2) (k/4) := by
    simp only [eqAtFB_eq]
    conv_lhs => rw [← List.take_append_drop 2 p,eqAtF_append,eqAtF_mod (p.take 2),ht]
    rfl
  rw [m2B_mul,Nat.zero_add,hs,show (4*a+(j+4*i))%4=j by omega,
    show (4*a+(j+4*i))/4=a+i by omega,show 4*(c+i)+j=4*c+(j+4*i) by omega]
  ac_rfl

theorem blockRows_eq (p : List FE2) (hp : 2 ≤ p.length) (b : Basis) (low tail : FE2) :
    blockRows (eqAtFB (p.take 2)) (eqAtFB (p.drop 2)) b low tail =
      scaled (prepareGather 20 (eqAtFB p)) b low tail := by
  unfold blockRows scaled
  dsimp only
  congr 1
  funext i
  let a := 5*i.val%32
  let c := min 5 (32-a)
  have hc : c ≤ 5 := min_le_left _ _
  have fit : a+c ≤ 32 := by unfold c a; omega
  rw [show 20*i.val%128=4*a by unfold a; omega]
  rw [Periodic.split,show min 20 (128-4*a) = 4*c by unfold c a; omega,
    block_dot p hp b low 0 a c (by omega) fit,Nat.mul_zero]
  by_cases h : c = 5
  · have h' : 4*a+19 < 128 := by omega
    rw [ite_eq_left h,ite_eq_left h',h]
    rw [b.prepared,gather_sum _ _ _ _ (4*5) 0 (20-4*5) (by omega) (by omega)]
    simp [m2B_mul,a]
  · have h' : ¬ 4*a+19 < 128 := by unfold c at h; omega
    rw [ite_eq_right h,ite_eq_right h',block_dot p hp b low c 0 (5-c) (by omega) (by omega),
      Nat.mul_zero,show 4*(5-c)=20-4*c by omega]

end Packed674.Unified.Terminal.Grid.Periodic
end ScopeSparseStripes

section ScopeSparseMessage
namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8000

/-- The stream stride is 17. Split the seven-bit offset into 4+3 bits.
    All 17 message lanes share the inner eight-term sum at a+carry. -/
def core (u₁ v₁ : Pages) (p : Array FE2) :=
  Array.ofFn fun q : Fin 17 =>
    sumRangeFE2 8 fun b => m2B (m2B (u₁ b) (v₁ ((q.val+b)%8)))
      (p.getD ((q.val+17*b)/8) 0)

def useCore (u₀ v₀ : Pages) (t : Array FE2) (l : Nat) :=
  sumRangeFE2 16 fun a => m2B (m2B (u₀ a) (v₀ ((a+l)%16))) (t.getD (a+(a+l)/16) 0)

theorem split (lo : List FE2) (h : 4 ≤ lo.length) (i : Nat) :
    eqAtFB lo i = eqAtFB (lo.take 4) (i%16) * eqAtFB (lo.drop 4) (i/16) := by
  have ht : (lo.take 4).length = 4 := by simp [Nat.min_eq_left h]
  simp only [eqAtFB_eq]
  conv_lhs => rw [← List.take_append_drop 4 lo,eqAtF_append,eqAtF_mod (lo.take 4),ht]
  rfl

theorem useCore_eq (r lo : List FE2) (hr : 4 ≤ r.length) (h : 4 ≤ lo.length)
    (p : Array FE2) (l : Nat) (hl : l < 17) :
    useCore (eqAtFB (r.take 4)) (eqAtFB (lo.take 4))
        (core (eqAtFB (r.drop 4)) (eqAtFB (lo.drop 4)) p) l =
      sumRangeFE2 128 fun i =>
        let w := streamBase+l+17*i
        m2B (m2B (eqAtFB r i) (eqAtFB lo (w%128))) (p.getD (w/128-streamBase/128) 0) := by
  simp only [useCore,core,sumRangeFE2_eq,m2B_mul]
  conv_rhs => rw [show 128 = 16*8 by decide,sum_range_mulW,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have h₁ := mem_range.mp ha
  have hi : a+(a+l)/16 < 17 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have h₂ := mem_range.mp hb
  rw [split r hr,split lo h,show (a+16*b)%16=a by omega,show (a+16*b)/16=b by omega,
    show (streamBase+l+17*(a+16*b))%128%16 = (a+l)%16 by unfold streamBase; omega,
    show (streamBase+l+17*(a+16*b))%128/16 = (a+(a+l)/16+b)%8 by unfold streamBase; omega,
    show (streamBase+l+17*(a+16*b))/128-streamBase/128 = (a+(a+l)/16+17*b)/8 by
      unfold streamBase; omega]
  dsimp only
  ac_rfl

end Packed674.Unified.Terminal.Grid.Strides

namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 200000

def weights (v : Pages) (c d : FE2) := prepareGather 17 fun i =>
  (if i < 16 then m2B c (v i) else 0) + (if i = 0 then 0 else m2B d (v (i-1)))

def band (ctx : DotContext) := prepareGather 497 fun i => ctx.page (2499+i)

def cont (w p : Array GatherFactor) (v : Pages) (ctx : DotContext) (c d : FE2) (a : Nat) :=
  if 2499 ≤ a ∧ a ≤ 2979 then dotGFArr w p 0 (a-2499) 17
  else m2B c (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+0+i))) +
    m2B d (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+1+i)))

theorem cont_eq (v : Pages) (ctx : DotContext) (c d : FE2) (a : Nat) :
    cont (weights v c d) (band ctx) v ctx c d a =
      m2B c (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+0+i))) +
      m2B d (sumRangeFE2 16 fun i => m2B (v i) (ctx.page (a+1+i))) := by
  unfold cont weights band
  split
  · rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
    simp only [Nat.zero_add,add_mul,sum_add_distrib,sumRangeFE2_eq,m2B_mul,mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_range_succ]
      simp only [lt_self_iff_false,↓reduceIte,zero_mul,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (mem_range.mp hi),show 2499+(a-2499+i)=a+i by omega,mul_assoc]
    · rw [sum_range_succ']
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,zero_mul,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [show 2499+(a-2499+(i+1))=a+1+i by omega,mul_assoc]
  · rfl

end Packed674.Unified.Terminal.Grid.Strides
end ScopeSparseMessage

section ScopeSparseSignBand
namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 240000

def sigBand (u v low : Pages) (a digits : Array GatherFactor) (n : Nat) :=
  if n = 128 then
    let x := dotGFArr a digits 4 60 68
    let y := dotGFArr a digits 72 0 56
    let z := dotGFArr a digits 0 56 72
    let t := dotGFArr a digits 0 56 69
    Array.ofFn fun q : Fin 4 =>
      if q.val = 0 then m2B (v 16) x else
        m2B (v (15+q.val)) y + m2B (v (16+q.val)) (if q.val = 3 then t else z)
  else
    Array.ofFn fun q : Fin 4 =>
      Stripes.slice (fun i => m2B (m2B (u (2052+i)) (v ((2052+i)/n))) (low ((60+i)%128))) q

theorem sigBand_eq (r : List FE2) (v low : Pages) :
    sigBand (cacheEq r) v low (prepareGather 128 (cacheEq r)) (prepareGather 128 low) (2^r.length) =
      Array.ofFn fun q : Fin 4 =>
        Stripes.slice (fun i => m2B (m2B (cacheEq r (2052+i)) (v ((2052+i)/2^r.length)))
          (low ((60+i)%128))) q := by
  unfold sigBand
  split
  next hn =>
    have hr : r.length = 7 := Nat.pow_right_injective (by decide : (1:Nat)<2) hn
    have hu := Stripes.eq_period r hr
    simp only [cacheEq_eq,hn,m2B_mul,Stripes.slice,sumRangeFE2_eq]
    rw [gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
    refine congrArg Array.ofFn (funext fun q => ?_)
    have hq := q.isLt
    by_cases hz : q.val = 0
    · simp only [hz,↓reduceIte,Nat.zero_add,Nat.mul_zero,Nat.zero_sub,mul_sum]
      change (∑ i ∈ range 68, _) = ∑ i ∈ range 68, _
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [hu (2052+i),show (2052+i)%128=4+i by omega,
        show (2052+i)/128=16 by omega,show (60+i)%128=60+i by omega]
      ac_rfl
    · let n := if q.val = 3 then 69 else 72
      have hn' : min 449 (128*(q.val+1)-60)-(128*q.val-60) = 56+n := by unfold n; split <;> omega
      rw [ite_eq_right hz,hn',sum_range_add]
      have ht (f : Nat → FE2) : (if q.val = 3 then ∑ i ∈ range 69, f i else
          ∑ i ∈ range 72, f i) = ∑ i ∈ range n, f i := by unfold n; split <;> rfl
      rw [ht,mul_sum,mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
      · have := mem_range.mp hi
        rw [hu (2052+(128*q.val-60+i)),show (2052+(128*q.val-60+i))%128=72+i by omega,
          show (2052+(128*q.val-60+i))/128=15+q.val by omega,
          show (60+(128*q.val-60+i))%128=0+i by omega]
        ac_rfl
      · have := mem_range.mp hi
        have hb : n ≤ 72 := by unfold n; split <;> decide
        rw [hu (2052+(128*q.val-60+(56+i))),show (2052+(128*q.val-60+(56+i)))%128=0+i by omega,
          show (2052+(128*q.val-60+(56+i)))/128=16+q.val by omega,
          show (60+(128*q.val-60+(56+i)))%128=56+i by omega]
        ac_rfl
  · rfl

end Packed674.Unified.Terminal.Grid.Strides

namespace Packed674.Unified.Terminal.Grid.Strides
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false

theorem bucket0 (u low : Pages) :
    m2B (u 0) (low 127) =
      sumRangeFE2 128 fun i =>
        if (127+i)/128 = 0 then m2B (u i) (low ((127+i)%128)) else 0 := by
  rw [sumRangeFE2_eq,sum_eq_single 0]
  · rfl
  · intro b _ h
    exact ite_eq_right (by omega)
  · simp

theorem bucket1 (u low : Pages) :
    dotGFArr (prepareGather 128 u) (prepareGather 128 low) 1 0 127 =
      sumRangeFE2 128 fun i =>
        if (127+i)/128 = 1 then m2B (u i) (low ((127+i)%128)) else 0 := by
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by decide),sumRangeFE2_eq,sum_range_succ' _ 127]
  simp only [show (127+0)/128 ≠ 1 by decide,↓reduceIte,add_zero,Nat.zero_add]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [ite_eq_left (by omega),show (127+(i+1))%128=i by omega,Nat.add_comm 1 i,m2B_mul]

end Packed674.Unified.Terminal.Grid.Strides
end ScopeSparseSignBand
