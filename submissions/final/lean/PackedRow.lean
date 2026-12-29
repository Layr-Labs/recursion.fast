import PackedMidBase
section SourceSuffixCheckGrow
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1700000
def scratch:Nat:=2^18
def acc:Nat:=2^19
def stream:Nat:=2^20
def product32:List Prim :=
  [.op .clmul 18 17 16] ++ reduction 18
def productBody (small:Bool):List Prim :=
  if small then product32 else mul 18 17 16
def bump:Op :=
  .seq (.store 21 18) <| .seq (.load 25 22) <|
    .seq (.block [.op .xor 25 18 25]) <| .seq (.store 22 25) <|
    .block [.op .add 20 20 cOne,.op .add 21 21 cOne,.op .add 22 22 cOne]
def one (small:Bool):Op :=
  .seq (.load 17 20) <| .seq (.block (productBody small)) bump
def level (small:Bool) (j:Nat):Op :=
  .seq (.load 16 30) <|
    .seq (.block [.op .add 30 30 cOne,.const 20 (toWord scratch),
      .const 21 (toWord (scratch+2^j)),.const 22 (toWord (acc+2^j)),
      .const 23 (toWord (2^j))]) <|
      .repeatK 203 23 (2^j) (one small)
def start:Op :=
  .seq (.load 18 30) <|
    .seq (.block [.op .add 30 30 cOne,.const 21 (toWord scratch),.const 22 (toWord acc)]) bump
def expansion (small:Bool):Nat→Op
  | 0 => start
  | d+1 => .seq (expansion small d) (level small d)
def clearRow (d:Nat):Op :=
  .seq (.block [.const 20 (toWord acc),.const 21 0,.const 23 (toWord (2^d))]) <|
    .repeatK 202 23 (2^d) <| .seq (.store 20 21) (.block [.op .add 20 20 cOne])
def setup (taps:Nat):Op :=
  .block [.const 12 31,.const 13 33,.const 14 0x1a7bf2cb9,
    .const 15 0x1d5971e68,.const 24 (toWord taps),.const 30 (toWord stream)]
def combine (small:Bool) (d taps:Nat):Op :=
  .seq (setup taps) <| .seq (clearRow d) <|
    .repeatK 202 24 taps (expansion small d)
def pack:Op :=
  .seq (.load 18 20) <| .seq (.load 19 21) <|
    .seq (.block [.op .shl 19 19 22,.op .or 18 19 18]) <|
    .seq (.store 31 18) <|
    .block [.op .add 20 20 23,.op .add 21 21 23,.op .add 31 31 cOne]
def copy:Op :=
  .seq (.load 18 20) <| .seq (.store 31 18) <|
    .block [.op .add 20 20 cOne,.op .add 31 31 cOne]
def dump (small:Bool) (d:Nat):Op :=
  let n:=if small then 2^(d-1) else 2^d
  .seq (.block [.const 20 (toWord acc),.const 21 (toWord (acc+1)),.const 22 32,
     .const 23 2,.const 24 (toWord n)]) <|
    .repeatK 202 24 n (if small then pack else copy)
def generate (small:Bool) (d taps:Nat):Op :=
  .seq (combine small d taps) (dump small d)
def outer:=generate true 16 25
def middle:=generate false 12 8
def last:=generate false 8 8
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckGrow
section SourceSuffixCheckGrowProof
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2200000
theorem outer_fixed:Fixed outer.ir outer.fuel 0 outer.size :=
  Op.valid (p:=outer) (by decide +kernel)
theorem middle_fixed:Fixed middle.ir 1337302 0 842 :=
  Op.valid (p:=middle) (by decide +kernel)
theorem last_fixed:Fixed last.ir 84790 0 598 :=
  Op.valid (p:=last) (by decide +kernel)
variable {M:Mem} {i:Nat} {s:St} {I:Array Word}
noncomputable section
def valK (small:Bool) (a:Word):=if small then eval32 a else scalar a
def fits (small:Bool) (a:Word):=small=true→a.toNat < 2^32
def mulOp (small:Bool) (a b:Word):=if small then reduce32 (rawMul a b) else product a b
theorem mulOp_spec (small:Bool) {a b:Word} (ha:fits small a) (hb:fits small b) :
    fits small (mulOp small a b) ∧
      valK small (mulOp small a b)=valK small a * valK small b:=by
  cases small
  · exact ⟨fun h => by contradiction,scalar_product a b⟩
  · exact ⟨fun _ => (mul_correct (ha rfl) (hb rfl)).1,(mul_correct (ha rfl) (hb rfl)).2⟩
theorem xor_spec (small:Bool) {a b:Word} (ha:fits small a) (hb:fits small b) :
    fits small (a ^^^ b)∧valK small (a ^^^ b)=valK small a + valK small b:=by
  refine ⟨fun h => ?_,?_⟩
  · rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (ha h) (hb h)
  · cases small
    · exact scalar_xor a b
    · exact eval32_xor a b
theorem product_run (small:Bool) (hi:Inv M) (hp:Prepared M) :
    rd (runPrims (productBody small) M) 18=mulOp small (rd M 17) (rd M 16):=by
  cases small
  · exact mul_run hi (by have:=hp.1; lia) (by decide) (by decide)
  · rw [productBody,if_pos rfl,product32,runPrims_append]
    have h:=hp.1
    have hu:Prepared (runPrims [.op .clmul 18 17 16] M):=by
      simp (disch:=decide) only [Prepared,runPrims_cons,runPrims_nil,Prim.run,size_set,rd_set_ne]
      exact hp
    rw [reduce_run hu (Or.inl rfl),runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self (by omega:18 < M.size)]
    rfl
theorem product_keep (small:Bool) (ha:8 < i) (hb:i≠18) (hc:i≠19) :
    rd (runPrims (productBody small) M) i=rd M i:=by
  cases small
  · exact mul_keep (Or.inr ha) (Ne.symm hb)
  · apply rd_runPrims_of_not_writes
    simp [productBody,product32,Dense.reduction,Prim.dst]
    lia
end
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckGrowProof
section SourceSuffixCheckBump
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
structure Writable (s:St) (x:Nat):Prop where
  lo:regs≤x
  hi:x < 2^64
  room:x < s.M.size
structure Updated (s u:St) (x y:Nat) (v:Word):Prop where
  newX:rd u.M x=v
  newY:rd u.M y=v ^^^ rd s.M y
  step (i:Nat) (hi:20≤ i) (hu:i≤22):rd u.M i=rd s.M i + 1
  same (i:Nat) (ha:8 < i) (hb:i < 17∨22 < i) (hc:i≠25)
      (hx:i≠x) (hy:i≠y):rd u.M i=rd s.M i
def inc:List Prim:=[.op .add 20 20 cOne,.op .add 21 21 cOne,.op .add 22 22 cOne]
theorem inc_run {M:Mem} (hi:Inv M) (i:Nat) (ha:20≤ i) (hb:i≤22) :
    rd (runPrims inc M) i=rd M i + 1:=by
  have hs:=hi.1
  unfold regs at hs
  have hc:rd M cOne=1:=hi.2 cOne (by decide)
  interval_cases i <;>
    simp (disch:=first | decide | ((try simp only [size_set]); lia))
      only [inc,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hc] <;> rfl
theorem inc_keep {M:Mem} (i:Nat) (hi:i < 20∨22 < i) :
    rd (runPrims inc M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  simp [inc,Prim.dst]
  lia
theorem bump_finish {s a d:St} {x y:Nat}
    (lx:256≤x) (ly:256≤y) (hne:x≠y)
    (di:Inv d.M) (ax:rd a.M x=rd s.M 18)
    (ap : ∀ i,i≠x→i≠cTmp→ rd a.M i=rd s.M i)
    (dp' : ∀ j,8 < j→j≠25→j≠y→ rd d.M j=rd a.M j)
    (dy:rd d.M y=rd s.M 18 ^^^ rd s.M y) :
    Updated s ⟨runPrims inc d.M,d.o⟩ x y (rd s.M 18):=by
  constructor
  · exact (inc_keep (M:=d.M) x (by lia)).trans ((dp' x (by lia) (by lia) hne).trans ax)
  · exact (inc_keep (M:=d.M) y (by lia)).trans dy
  · intro j hj hu
    exact (inc_run di j hj hu).trans (congrArg (· + 1) ((dp' j (by lia)
      (by lia) (by lia)).trans (ap j (by lia) (by unfold cTmp; lia))))
  · intro j hj hj' hn hx' hy'
    exact (inc_keep (M:=d.M) j (by lia)).trans ((dp' j hj hn hy').trans
      (ap j hx' (by unfold cTmp;lia)))
theorem bump_effect (I:Array Word) {s:St} (hi:Inv s.M) {x y:Nat}
    (hx:Writable s x) (hy:Writable s y) (hne:x≠y)
    (ha:rd s.M 21=toWord x) (hb:rd s.M 22=toWord y) :
    Updated s (semXIR I bump.ir s) x y (rd s.M 18):=by
  let a:=semXIR I (.store 21 18) s
  let b:=semXIR I (.load 25 22) a
  let c:=semXIR I (.blk [.op .xor 25 18 25]) b
  let d:=semXIR I (.store 22 25) c
  have lx:256≤x:=hx.lo
  have ly:256≤y:=hy.lo
  obtain ⟨ax,ap,ai⟩:=store_sem I s hi (v:=18) (by decide) (by decide) ha hx.lo hx.hi hx.room
  have ay:rd a.M 22=toWord y:=(ap 22 (by lia) (by decide)).trans hb
  obtain ⟨by',bp,bi⟩:=load_sem I a ai (d:=25) (by decide) (by decide) ay hy.hi
  have hsize:256≤b.M.size:=bi.1
  have cp (j:Nat) (hj:j≠25):rd c.M j=rd b.M j :=
    rd_set_ne (M:=b.M) (j:=25) (v:=XOp.xor.eval (rd b.M 18) (rd b.M 25)) (Ne.symm hj)
  have c25:rd c.M 25=rd s.M 18 ^^^ rd s.M y:=by
    change rd (b.M.setIfInBounds 25 (XOp.xor.eval (rd b.M 18) (rd b.M 25))) 25=_
    rw [rd_set_self (by lia),bp 18 (by decide),by',ap 18 (by lia) (by decide),
      ap y (Ne.symm hne) (by unfold cTmp;lia)]
    rfl
  have ci:Inv c.M:=inv_sem I (P:=.blk [.op .xor 25 18 25]) (by simp [WF,Prim.dst]) bi
  have cy:rd c.M 22=toWord y:=(cp 22 (by decide)).trans ((bp 22 (by decide)).trans ay)
  have cr:y < c.M.size:=by
    simp only [c,b,a,size_sem]
    exact hy.room
  obtain ⟨dy,dp,di⟩:=store_sem I c ci (v:=25) (by decide) (by decide) cy hy.lo hy.hi cr
  have dp' (j:Nat) (hj:8 < j) (hj':j≠25) (hy':j≠y):rd d.M j=rd a.M j :=
    (dp j hy' (by unfold cTmp;lia)).trans ((cp j hj').trans (bp j hj'))
  exact bump_finish (s:=s) (a:=a) (d:=d) lx ly hne di ax ap dp' (dy.trans c25)
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckBump
section SourceSuffixCheckStep
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 900000
theorem body_wf (small:Bool):WF (.blk (productBody small)):=by
  cases small
  · exact mul_wf (by decide)
  · simp [WF,productBody,product32,Dense.reduction,Prim.dst]
theorem one_effect (I:Array Word) {s:St} (small:Bool) (hi:Inv s.M)
    (hp:Prepared s.M) {x y k:Nat}
    (hx:Writable s x) (hy:Writable s y) (hne:x≠y)
    (ha:rd s.M 21=toWord x) (hb:rd s.M 22=toWord y)
    (hk:rd s.M 20=toWord k) (hk':k < 2^64) :
    Updated s (semXIR I (one small).ir s) x y (mulOp small (rd s.M k) (rd s.M 16)):=by
  let a:=semXIR I (.load 17 20) s
  let b:=semXIR I (.blk (productBody small)) a
  obtain ⟨ak,ap,ai⟩:=load_sem I s hi (d:=17) (by decide) (by decide) hk hk'
  have bi:=inv_sem I (body_wf small) ai
  have hp':Prepared a.M:=⟨by simp only [a,size_sem];exact hp.1,
    (ap 12 (by decide)).trans hp.2.1,(ap 13 (by decide)).trans hp.2.2.1,
    (ap 14 (by decide)).trans hp.2.2.2.1,(ap 15 (by decide)).trans hp.2.2.2.2⟩
  have bp (j:Nat) (hj:8 < j) (hj':j < 17∨19 < j):rd b.M j=rd s.M j :=
    (product_keep (M:=a.M) small hj (by lia) (by lia)).trans (ap j (by lia))
  have b18:rd b.M 18=mulOp small (rd s.M k) (rd s.M 16):=by
    have h:=product_run small ai hp'
    rw [ak,ap 16 (by decide)] at h
    exact h
  have bx:Writable b x:=⟨hx.lo,hx.hi,by simp only [b,a,size_sem];exact hx.room⟩
  have by':Writable b y:=⟨hy.lo,hy.hi,by simp only [b,a,size_sem];exact hy.room⟩
  have hu:=bump_effect I (s:=b) bi bx by' hne
    ((bp 21 (by decide) (by decide)).trans ha) ((bp 22 (by decide) (by decide)).trans hb)
  rw [b18] at hu
  change Updated s (semXIR I bump.ir b) x y _
  refine ⟨hu.newX,hu.newY.trans ?_,fun i hi h' => (hu.step i hi h').trans ?_,
    fun i hi hj hk hx hy => (hu.same i hi hj hk hx hy).trans (bp i hi (by lia))⟩
  · have ly:256≤y:=hy.lo
    rw [bp y (by lia) (by lia)]
  · rw [bp i (by lia) (by lia)]
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckStep
section SourceSuffixCheckRun
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
noncomputable section
def At (sm:Bool) (s:St) (i:Nat) (x:K) :=
  fits sm (rd s.M i)∧valK sm (rd s.M i)=x
structure Ready (s:St):Prop where
  inv:Inv s.M
  prep:Prepared s.M
  space:2^21+700≤s.M.size
def Keep (a:Nat):Prop :=
  (9≤a∧a≤16)∨(25 < a∧a≠203)
structure Burst (sm:Bool) (s u:St) (m n:Nat) (f:Nat→K):Prop where
  ok:Ready u
  wrote : ∀ i < n,At sm u (scratch+(m+i)) (f i)
  summed : ∀ i < n,∀ x,At sm s (acc+(m+i)) x→At sm u (acc+(m+i)) (f i+x)
  frame : ∀ a,Keep a→(a < scratch+m∨scratch+m+n≤a) →
    (a < acc+m∨acc+m+n≤a)→ rd u.M a=rd s.M a
structure Grow (sm:Bool) (s u:St) (m n:Nat) (x:K) (g:Nat→K):Prop extends
    Burst sm s u m n (fun i => g i*x) where
  src:rd u.M 20=toWord (scratch+n)
  dst:rd u.M 21=toWord (scratch+(m+n))
  accum:rd u.M 22=toWord (acc+(m+n))
variable {sm:Bool} {s u v:St} {m n i j:Nat} {x:K} {g:Nat→K}
theorem At.trans (h:At sm s i x) (he:rd u.M j=rd s.M i):At sm u j x:=by
  unfold At at *
  rw [he]
  exact h
theorem Ready.move (h:Ready s) (hv:Inv u.M) (hs:u.M.size=s.M.size)
    (he : ∀ i,12≤ i→i≤15→ rd u.M i=rd s.M i):Ready u:=by
  have h₁:=h.prep.1
  refine ⟨hv,⟨by lia,?_,?_,?_,?_⟩,hs.symm ▸ h.space⟩
  · exact (he 12 le_rfl (by decide)).trans h.prep.2.1
  · exact (he 13 (by decide) (by decide)).trans h.prep.2.2.1
  · exact (he 14 (by decide) (by decide)).trans h.prep.2.2.2.1
  · exact (he 15 (by decide) le_rfl).trans h.prep.2.2.2.2
theorem zeroGrow (hs:Ready s) (a:rd s.M 20=toWord scratch)
    (b:rd s.M 21=toWord (scratch+m)) (c:rd s.M 22=toWord (acc+m)) :
    Grow sm s ⟨entryK 203 23 (toWord m) s.M,s.o⟩ m 0 x g:=by
  have h:Ready ⟨entryK 203 23 (toWord m) s.M,s.o⟩ :=
    hs.move (inv_of_frame hs.inv (size_entryK ..) (fun i hi =>
      entryK_frame _ (by lia) (by unfold cTmp;lia))) (size_entryK ..)
      (fun i hi hj => entryK_frame _ (by lia) (by unfold cTmp;lia))
  refine ⟨⟨h,by simp,by simp,?_⟩,?_,?_,?_⟩
  · intro j hj _ _
    unfold Keep at hj
    exact entryK_frame _ (by lia) (by unfold cTmp;lia)
  · exact (entryK_frame _ (by decide:203≠20) (by decide)).trans a
  · exact (entryK_frame _ (by decide:203≠21) (by decide)).trans b
  · exact (entryK_frame _ (by decide:203≠22) (by decide)).trans c
theorem nextWord (n:Nat):toWord n + 1=toWord (n+1):=by
  simp [toWord,BitVec.ofNat_add]
theorem updateGrow (h:Grow sm s u m n x g) (hm:m≤65536) (hn:n < m)
    (ha:At sm s 16 x) (hg:At sm s (scratch+n) (g n))
    (hi:Inv v.M) (hz:v.M.size=u.M.size)
    (hv:Updated u v (scratch+(m+n)) (acc+(m+n))
      (mulOp sm (rd u.M (scratch+n)) (rd u.M 16))) :
    Grow sm s (decS 203 v) m (n+1) x g:=by
  have hb:scratch=262144:=rfl
  have hc:acc=524288:=rfl
  have hu:At sm u (scratch+n) (g n):=hg.trans (h.frame _ (by unfold Keep;lia)
    (by lia) (by lia))
  have hy:At sm u 16 x:=ha.trans (h.frame _ (by unfold Keep;lia) (by lia) (by lia))
  have hp:=mulOp_spec sm hu.1 hy.1
  rw [hu.2,hy.2] at hp
  have step (i:Nat) (h₀:i < n):At sm (decS 203 v) (scratch+(m+i)) (g i*x) :=
    (h.wrote i h₀).trans ((rd_decS (by lia) v).trans
      (hv.same _ (by lia) (by lia) (by lia) (by lia) (by lia)))
  have mov (a:Nat) (ha:Keep a) (hf:a < scratch+m∨scratch+m+(n+1)≤a)
      (hg:a < acc+m∨acc+m+(n+1)≤a):rd (decS 203 v).M a=rd u.M a:=by
    unfold Keep at ha
    exact (rd_decS (by lia) _).trans (hv.same _ (by lia) (by lia) (by lia)
      (by lia) (by lia))
  have ok:Ready (decS 203 v):=h.ok.move (inv_decS hi (by decide))
    ((size_decS ..).trans hz) (fun i h₀ h₁ => mov _ (by unfold Keep;lia) (by lia) (by lia))
  refine ⟨⟨ok,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i h₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp h₀ with h₀|rfl
    · exact step i h₀
    · unfold At
      rw [rd_decS (by lia),hv.newX]
      exact hp
  · intro i h₀ t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp h₀ with h₀|rfl
    · exact (h.summed i h₀ t ht).trans ((rd_decS (by lia) _).trans
        (hv.same _ (by lia) (by lia) (by lia) (by lia) (by lia)))
    · have hu':At sm u (acc+(m+i)) t:=ht.trans (h.frame _ (by unfold Keep;lia) (by lia) (by lia))
      have hx:=xor_spec sm hp.1 hu'.1
      rw [hp.2,hu'.2] at hx
      unfold At
      rw [rd_decS (by lia),hv.newY]
      exact hx
  · intro j hj hx hy
    exact (mov _ hj hx hy).trans (h.frame _ hj (by lia) (by lia))
  · rw [rd_decS (by decide),hv.step _ (by decide) (by decide),h.src,nextWord,Nat.add_assoc]
  · rw [rd_decS (by decide),hv.step _ (by decide) (by decide),h.dst,nextWord,
      Nat.add_assoc,Nat.add_assoc]
  · rw [rd_decS (by decide),hv.step _ (by decide) (by decide),h.accum,nextWord,
      Nat.add_assoc,Nat.add_assoc]
end
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckRun
section SourceSuffixCheckWeights
namespace SuffixCheckBridge.Matrix
open Quad.Tasks.Inner.Physical.FFT
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
variable {E:Type} [Field E]
def grow (v:List E) (a:E):List E:=v ++ v.map (a * ·)
def expandRow (z:List E) (a:E):=z.foldl grow [a]
theorem size_expand (z:List E) (a:E):(expandRow z a).length=2^z.length:=by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z b ih =>
    simp only [expandRow] at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,grow,List.length_append,
      List.length_map,ih,List.length_singleton,pow_succ]
    lia
def factors (s:Nat→E):Nat→E→List E
  | 0,_ => []
  | d+1,z => factors s d (fold (s d) z) ++ [z/(z+s d)]
theorem size_factors (s:Nat→E) (d:Nat) (z:E):(factors s d z).length=d:=by
  induction d generalizing z <;> simp_all [factors]
theorem trans_zero (s:Nat→E) (d:Nat) (z:E):transform s d 0 z=0:=by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [transform,show left (0:VectorAt E (d+1))=0 by rfl,
      show right (0:VectorAt E (d+1))=0 by rfl,ih,zero_add,mul_zero]
theorem coeff (s:Nat→E) (d:Nat) (z a:E) (i:Fin (2^d)) :
    (expandRow (factors s d z) a)[i.val]?.getD 0 =
      a * transform s d (Pi.single i 1) z:=by
  induction d generalizing z with
  | zero =>
    have h:i=0:=by apply Fin.ext; have hi:i.val < 1:=i.isLt; change i.val=0; lia
    subst i
    simp [expandRow,factors,transform]
  | succ d ih =>
    let t:=fold (s d) z
    let u:=expandRow (factors s d t) a
    have hlen:u.length=2^d:=by simp only [u,size_expand,size_factors]
    have he:expandRow (factors s (d+1) z) a=u ++ u.map (z/(z+s d) * ·):=by
      simp only [factors,expandRow,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
    rw [he,transform]
    by_cases h:i.val < 2^d
    · let j:Fin (2^d):=⟨i.val,h⟩
      have hl:left (Pi.single i (1:E))=Pi.single j 1:=by
        funext k
        simp [left,Pi.single_apply,Fin.ext_iff,j]
      have hr:right (Pi.single i (1:E))=0:=by
        funext k
        simp [right,Fin.ext_iff,show 2^d+k.val≠i.val by lia]
      rw [List.getElem?_append_left (by lia),hl,hr,trans_zero,mul_zero,add_zero]
      exact ih t j
    · let j:Fin (2^d):=⟨i.val-2^d,by have:=i.isLt.trans_eq (pow_succ 2 d);lia⟩
      have hl:left (Pi.single i (1:E))=0:=by
        funext k
        simp [left,Fin.ext_iff,show k.val≠i.val by lia]
      have hr:right (Pi.single i (1:E))=Pi.single j 1:=by
        funext k
        simp [right,Pi.single_apply,Fin.ext_iff,j,show 2^d+k.val=i.val↔k.val=i.val - 2^d by lia]
      rw [List.getElem?_append_right (by lia),hlen,List.getElem?_map,hl,hr,trans_zero,zero_add]
      have hi:j.val < u.length:=hlen.symm ▸ j.isLt
      have hi':=ih t j
      change u[j.val]?.getD 0=_ at hi'
      rw [List.getElem?_eq_getElem hi,Option.getD_some] at hi'
      change ((u[j.val]?).map _).getD 0=_
      rw [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,hi']
      exact mul_left_comm ..
end
end SuffixCheckBridge.Matrix
end SourceSuffixCheckWeights
section SourceSuffixCheckLevel
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1050000
noncomputable section
variable {sm:Bool} {s u v:St} {m n i j k:Nat} {x:K} {g:Nat→K}
theorem one_wf (sm:Bool):WF (one sm).ir :=
  (Op.valid (p:=one sm) (by cases sm <;> decide +kernel)).wf
theorem burst_effect (I:Array Word) (hm:m≤65536)
    (hs:Ready s) (a:rd s.M 20=toWord scratch)
    (b:rd s.M 21=toWord (scratch+m)) (c:rd s.M 22=toWord (acc+m))
    (d:rd s.M 23=toWord m)
    (ha:At sm s 16 x) (hg : ∀ j < m,At sm s (scratch+j) (g j)) :
    Burst sm s (semXIR I (.loopK 203 23 (toWord m) (one sm).ir) s)
      m m (fun i => g i*x):=by
  have h:=loopK_runLe I (one sm).ir (fun n u => Grow sm s u m n x g) s hs.inv
    (by decide:4 < 203) (by decide) (by decide) (by decide) d le_rfl (by lia)
    (zeroGrow hs a b c)
  apply Grow.toBurst (x:=x) (g:=g)
  apply h
  intro n u hn hu
  have hb:scratch=262144:=rfl
  have hc:acc=524288:=rfl
  have hs':=hu.ok.space
  exact updateGrow hu hm hn ha (hg n hn) (inv_sem I (one_wf sm) hu.ok.inv)
    (size_sem I _ _) (one_effect I sm hu.ok.inv hu.ok.prep
      ⟨by unfold regs;lia,by lia,by lia⟩ ⟨by unfold regs;lia,by lia,by lia⟩
      (by lia) hu.dst hu.accum hu.src (by lia))
def Portable (a:Nat):=25 < a∧a≠30∧a≠203
structure Route (sm:Bool) (s u:St) (p m n:Nat) (f:Nat→K):Prop where
  ok:Ready u
  cursor:rd u.M 30=toWord p
  wrote : ∀ i < n,At sm u (scratch+(m+i)) (f i)
  summed : ∀ i < n,∀ y,At sm s (acc+(m+i)) y→At sm u (acc+(m+i)) (f i+y)
  frame : ∀ a,Portable a→(a < scratch+m∨scratch+m+n≤a) →
    (a < acc+m∨acc+m+n≤a)→ rd u.M a=rd s.M a
def beginLevel (m:Nat):List Prim :=
  [.op .add 30 30 cOne,.const 20 (toWord scratch),
    .const 21 (toWord (scratch+m)),.const 22 (toWord (acc+m)),
    .const 23 (toWord m)]
theorem begin_effect (m:Nat) (hu:Ready u) (hp:rd u.M 30=toWord k) :
    let v:St:=⟨runPrims (beginLevel m) u.M,u.o⟩
    Ready v∧rd v.M 20=toWord scratch∧rd v.M 21=toWord (scratch+m) ∧
    rd v.M 22=toWord (acc+m)∧rd v.M 23=toWord m∧rd v.M 30=toWord (k+1) ∧
    ∀ j,(j < 20∨23 < j)→j≠30→ rd v.M j=rd u.M j:=by
  intro v
  have hi:Inv v.M:=inv_runPrims (ps:=beginLevel m) (by simp [beginLevel,Prim.dst]) hu.inv
  have hk (j:Nat) (hj:j < 20∨23 < j) (hn:j≠30):rd v.M j=rd u.M j:=by
    apply rd_runPrims_of_not_writes
    simp [beginLevel,Prim.dst];lia
  have hv:=hu.move hi (size_runPrims ..) (fun i h₀ h₁ => hk i (by lia) (by lia))
  refine ⟨hv,?_,?_,?_,?_,?_,hk⟩
  have h₁:rd u.M cOne=1:=hu.inv.2 _ (by decide)
  all_goals
    have hm:=hu.space
    simp (disch:=first | decide | ((try simp only [size_set]);lia))
      only [v,beginLevel,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  change rd u.M 30 + rd u.M cOne=_
  rw [hp,show rd u.M cOne=1 from hu.inv.2 _ (by decide),nextWord]
theorem level_effect (I:Array Word) (hj:j≤15) (hs:Ready s)
    (hp:rd s.M 30=toWord k) (hk:k < 2^64)
    (ha:At sm s k x) (hg : ∀ i < 2^j,At sm s (scratch+i) (g i)) :
    Route sm s (semXIR I (level sm j).ir s) (k+1) (2^j) (2^j) (fun i => g i*x):=by
  let u:=semXIR I (.load 16 30) s
  let v:St:=⟨runPrims (beginLevel (2^j)) u.M,u.o⟩
  obtain ⟨u16,uk,ui⟩:=load_sem I s hs.inv (d:=16) (by decide) (by decide) hp hk
  have hu:Ready u:=hs.move ui (size_sem ..) (fun i h₀ h₁ => uk i (by omega))
  obtain ⟨hv,a,b,c,d,e,f⟩:=begin_effect (2^j) hu ((uk _ (by decide)).trans hp)
  have hb:scratch=262144:=rfl
  have hc:acc=524288:=rfl
  have p (i:Nat) (h:Portable i):rd v.M i=rd s.M i :=
    (f i (Or.inr (by have:=h.1; omega)) h.2.1).trans (uk i (by have:=h.1;omega))
  have hm:2^j≤65536:=(Nat.pow_le_pow_right (by decide:0 < 2) hj).trans (by decide)
  have h:=burst_effect (sm:=sm) (g:=g) (x:=x) I hm hv a b c d
    (ha.trans ((f _ (by decide) (by decide)).trans u16))
    (fun i h => (hg i h).trans (p _ (by unfold Portable;omega)))
  refine ⟨h.ok,(h.frame 30 (by unfold Keep;omega) (by omega) (by omega)).trans e,
    h.wrote,?_,?_⟩
  · intro i hi y hy
    exact h.summed i hi y (hy.trans (p _ (by unfold Portable;omega)))
  · intro i hi hx hy
    exact (h.frame i (Or.inr ⟨hi.1,hi.2.2⟩) hx hy).trans (p i hi)
end
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckLevel
section SourceSuffixCheckExpand
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1150000
noncomputable section
variable {sm:Bool} {s u v:St} {m n i j k:Nat} {x:K} {g:Nat→K}
def beginTap:List Prim :=
  [.op .add 30 30 cOne,.const 21 (toWord scratch),.const 22 (toWord acc)]
theorem begin_tap (hu:Ready u) (hp:rd u.M 30=toWord k) :
    let v:St:=⟨runPrims beginTap u.M,u.o⟩
    Ready v∧rd v.M 21=toWord scratch∧rd v.M 22=toWord acc ∧
    rd v.M 30=toWord (k+1) ∧
    ∀ j,(j < 21∨22 < j)→j≠30→ rd v.M j=rd u.M j:=by
  intro v
  have hi:Inv v.M:=inv_runPrims (ps:=beginTap) (by simp [beginTap,Prim.dst]) hu.inv
  have hk (j:Nat) (hj:j < 21∨22 < j) (hn:j≠30):rd v.M j=rd u.M j:=by
    apply rd_runPrims_of_not_writes
    simp [beginTap,Prim.dst];lia
  have hv:=hu.move hi (size_runPrims ..) (fun i h₀ h₁ => hk i (by lia) (by lia))
  refine ⟨hv,?_,?_,?_,hk⟩
  all_goals
    have hm:=hu.space
    simp (disch:=first | decide | ((try simp only [size_set]);lia))
      only [v,beginTap,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  change rd u.M 30 + rd u.M cOne=_
  rw [hp,show rd u.M cOne=1 from hu.inv.2 _ (by decide),nextWord]
theorem tap_fresh (hu:Ready u) (hu':At sm u 18 x)
    (h:Updated u v scratch acc (rd u.M 18))
    (hi:Inv v.M) (hz:v.M.size=u.M.size)
    (hk:rd u.M 30=toWord k)
    (hp : ∀ i,Portable i→ rd u.M i=rd s.M i) :
    Route sm s v k 0 1 (fun _ => x):=by
  have hb:scratch=262144:=rfl
  have hc:acc=524288:=rfl
  have hv:=hu.move hi hz (fun j h₀ h₁ =>
    h.same _ (by lia) (by lia) (by lia) (by lia) (by lia))
  refine ⟨hv,(h.same 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk,
    ?_,?_,?_⟩
  · intro i hi
    have:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact hu'.trans h.newX
  · intro i hi y hy
    have:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    have hy':At sm u acc y:=hy.trans (hp acc (by unfold Portable;lia))
    have hsum:=xor_spec sm hu'.1 hy'.1
    rw [hu'.2,hy'.2] at hsum
    change At sm v acc (x + y)
    unfold At
    rw [h.newY]
    exact hsum
  · intro j hj ha hb'
    have:=hj.1
    exact (h.same j (by lia) (by lia) (by lia) (by lia) (by lia)).trans (hp j hj)
theorem start_effect (I:Array Word) (hs:Ready s) (hp:rd s.M 30=toWord k)
    (hk:k < 2^64) (ha:At sm s k x) :
    Route sm s (semXIR I start.ir s) (k+1) 0 1 (fun _ => x):=by
  let u:=semXIR I (.load 18 30) s
  let v:St:=⟨runPrims beginTap u.M,u.o⟩
  obtain ⟨u18,uk,ui⟩:=load_sem I s hs.inv (d:=18) (by decide) (by decide) hp hk
  have hu:Ready u:=hs.move ui (size_sem ..) (fun i h₀ h₁ => uk i (by lia))
  obtain ⟨hv,a,b,c,f⟩:=begin_tap hu ((uk _ (by decide)).trans hp)
  have hw:WF bump.ir:=(Op.valid (p:=bump) (by decide)).wf
  have hs':=hv.space
  have hx:=bump_effect I hv.inv
    ⟨by decide,by decide,by unfold scratch;lia⟩
    ⟨by decide,by decide,by unfold acc;lia⟩ (by decide) a b
  exact tap_fresh (s:=s) (v:=semXIR I bump.ir v) hv (ha.trans ((f _ (by decide) (by decide)).trans u18))
    hx (inv_sem I hw hv.inv) (size_sem ..) c (fun i h =>
      (f i (Or.inr (by have:=h.1;lia)) h.2.1).trans (uk i (by have:=h.1;lia)))
def cell (z:List K) (n:Nat):=z[n]?.getD 0
theorem joined_cell (v:List K) (a:K) (i:Nat) (h:i < v.length) :
    cell (grow v a) (v.length + i)=cell v i * a:=by
  rw [cell,cell,grow,List.getElem?_append_right (by lia),Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,
    Option.getD_some,mul_comm]
theorem append_route {z:List K} (h:Route sm s u k 0 m (cell z)) (hz:z.length=m)
    (h':Route sm u v (k+1) m m (fun i => cell z i*x)) (hm:m≤32768) :
    Route sm s v (k+1) 0 (m*2) (cell (grow z x)):=by
  have hb:scratch=262144:=rfl
  have hc:acc=524288:=rfl
  have hl (i:Nat) (hi:i < m):cell (grow z x) i=cell z i:=by
    unfold cell grow
    rw [List.getElem?_append_left (by lia)]
  have hh (i:Nat) (hi:m≤ i) (hu:i < m*2) :
      cell (grow z x) i=cell z (i-m)*x:=by
    have h₀:=joined_cell z x (i-m) (by lia)
    rw [hz,Nat.add_sub_of_le hi] at h₀
    exact h₀
  refine ⟨h'.ok,h'.cursor,?_,?_,?_⟩
  · intro i hi
    by_cases lt:i < m
    · rw [hl _ lt]
      exact (h.wrote _ lt).trans (h'.frame _ (by unfold Portable;lia) (by lia) (by lia))
    · have h₀:=h'.wrote (i-m) (by lia)
      rw [Nat.add_sub_of_le (by omega:m≤ i)] at h₀
      rw [hh i (by lia) hi,Nat.zero_add]
      exact h₀
  · intro i hi y hy
    by_cases lt:i < m
    · rw [hl _ lt]
      exact (h.summed _ lt _ hy).trans (h'.frame _ (by unfold Portable;lia)
        (by lia) (by lia))
    · have h₀:=h'.summed (i-m) (by lia) y
      rw [Nat.add_sub_of_le (by omega:m≤ i)] at h₀
      rw [hh i (by lia) hi,Nat.zero_add]
      rw [Nat.zero_add] at hy
      exact h₀ (hy.trans (h.frame _ (by unfold Portable;lia) (by lia) (by lia)))
  · intro i hi ha hb'
    exact (h'.frame i hi (by lia) (by lia)).trans (h.frame i hi (by lia) (by lia))
theorem expand_effect (I:Array Word) (hs:Ready s) (hp:rd s.M 30=toWord k)
    (hk:stream≤k) (hk':k + 16 < 2^64)
    (ha:At sm s k x) (z:List K) (hz:z.length≤16)
    (hf : ∀ i < z.length,At sm s (k+1+i) (cell z i)) :
    Route sm s (semXIR I (expansion sm z.length).ir s)
      (k+1+z.length) 0 (2^z.length) (cell (expandRow z x)):=by
  induction z using List.reverseRecOn with
  | nil =>
    have h:=start_effect I hs hp (by lia) ha
    refine ⟨h.ok,h.cursor,?_,?_,h.frame⟩
    · intro i hi
      have:i=0:=by change i < 1 at hi;lia
      subst i
      exact h.wrote 0 (by decide)
    · intro i hi
      have:i=0:=by change i < 1 at hi;lia
      subst i
      exact h.summed 0 (by decide)
  | append_singleton z a ih =>
    rw [List.length_append,List.length_singleton] at hz hf ⊢
    have h:=ih (by lia) (by
      intro i hi
      have hi':=hf i (by lia)
      unfold cell at hi' ⊢
      rw [List.getElem?_append_left hi] at hi'
      exact hi')
    have ha':=hf z.length (by lia)
    simp only [cell,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
      Option.getD_some] at ha'
    have hm:2^z.length≤32768 :=
      (Nat.pow_le_pow_right (by decide:0 < 2) (by omega:z.length≤15)).trans (by decide)
    have hk₀:1048576≤k:=hk
    have hb:scratch=262144:=rfl
    have hc:acc=524288:=rfl
    have ha'':=ha'.trans (h.frame _ (by unfold Portable;lia) (by lia) (by lia))
    have hh:=level_effect (g:=cell (expandRow z x)) (j:=z.length) I (by lia)
      h.ok h.cursor (by lia) ha'' (fun i hi => by simpa only [Nat.zero_add] using h.wrote i hi)
    have hc':=append_route h (size_expand ..) hh hm
    rw [expansion,Op.ir,semXIR_seq,pow_succ,show expandRow (z++[a]) x=grow (expandRow z x) a by
      simp [expandRow,List.foldl_append]]
    exact hc'
end
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckExpand
section SourceSeparateClear
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
noncomputable section
variable {sm:Bool} {s u v:St} {m n i j k:Nat}
structure Clear (s u:St) (n:Nat):Prop where
  ok:Ready u
  zero : ∀ i < n,rd u.M (acc+i)=0
  pos:rd u.M 20=toWord (acc+n)
  val:rd u.M 21=0
  keep : ∀ i,24≤ i→i≠202→(i < acc∨acc+n≤ i)→ rd u.M i=rd s.M i
def erase:Op := .seq (.store 20 21) (.block [.op .add 20 20 cOne])
theorem clear_step (I:Array Word) (h:Clear s u n) (hn:n < 65536) :
    Clear s (decS 202 (semXIR I erase.ir u)) (n+1):=by
  have hc:acc=524288:=rfl
  have hs:=h.ok.space
  let v:=semXIR I (.store 20 21) u
  let w:=semXIR I erase.ir u
  have hv:WF erase.ir:=(Op.valid (p:=erase) (by decide)).wf
  obtain ⟨hz,hp,hi⟩:=store_sem I u h.ok.inv (v:=21) (by decide) (by decide)
    h.pos (by unfold regs;lia) (by lia) (by lia)
  have he:rd w.M 20=toWord (acc+n+1):=by
    change rd (v.M.setIfInBounds 20 (XOp.add.eval (rd v.M 20) (rd v.M cOne))) 20=_
    rw [rd_set_self (by have hv:256≤v.M.size:=hi.1;lia)]
    change rd v.M 20 + rd v.M cOne=_
    rw [hp _ (by lia) (by decide),h.pos,show rd v.M cOne=1 from hi.2 _ (by decide),nextWord]
  have hw (j:Nat) (hj:j≠20) (hk:j≠202) :
      rd (decS 202 w).M j=rd v.M j:=by
    rw [rd_decS (Ne.symm hk)]
    exact rd_set_ne (M:=v.M) (v:=XOp.add.eval (rd v.M 20) (rd v.M cOne)) (Ne.symm hj)
  have hq (j:Nat) (hj:j≠20) (hk:j≠202) (h₀:j≠cTmp) (h₁:j≠acc+n) :=
    (hw j hj hk).trans (hp j h₁ h₀)
  have ok:Ready (decS 202 w):=h.ok.move
    (inv_decS (inv_sem I hv h.ok.inv) (by decide))
    ((size_decS ..).trans (size_sem ..)) (fun i h₀ h₁ =>
      hq i (by lia) (by lia) (by unfold cTmp;lia) (by lia))
  refine ⟨ok,?_,(rd_decS (by decide) w).trans (he.trans (by rw [Nat.add_assoc])),
    (hq 21 (by decide) (by decide) (by decide) (by lia)).trans h.val,?_⟩
  · intro i h₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp h₀ with h₀|rfl
    · exact (hq _ (by lia) (by lia) (by unfold cTmp;lia) (by lia)).trans (h.zero _ h₀)
    · exact (hw _ (by lia) (by lia)).trans (hz.trans h.val)
  · intro i h₀ h₁ h₂
    exact (hq _ (by lia) h₁ (by unfold cTmp;lia) (by lia)).trans
      (h.keep i h₀ h₁ (by lia))
def reset (m:Nat):List Prim :=
  [.const 20 (toWord acc),.const 21 0,.const 23 (toWord m)]
def refresh (m:Nat) (s:St):St:=⟨runPrims (reset m) s.M,s.o⟩
theorem Ready.entry (hs:Ready s) (c:Nat)  (n:Nat) :
    Ready ⟨entryK 202 c (toWord n) s.M,s.o⟩ :=
  hs.move (inv_of_frame hs.inv (size_entryK ..)
    (fun i hi => entryK_frame _ (by lia) (by unfold cTmp;lia))) (size_entryK ..)
      (fun i hi hj => entryK_frame _ (by lia) (by unfold cTmp;lia))
attribute [local irreducible] entryK
theorem reset_ok (m:Nat) (hs:Ready s) :
    Ready (refresh m s)∧rd (refresh m s).M 23=toWord m ∧
    Clear s ⟨entryK 202 23 (toWord m) (refresh m s).M,(refresh m s).o⟩ 0:=by
  let u:St:=⟨runPrims (reset m) s.M,s.o⟩
  have he : ∀ j,j < 20∨23 < j→ rd u.M j=rd s.M j:=by
    intro j hj
    apply rd_runPrims_of_not_writes
    simp [reset,Prim.dst];lia
  have hu:Ready u:=hs.move (inv_runPrims (ps:=reset m) (by simp [reset,Prim.dst]) hs.inv)
    (size_runPrims ..) (fun i h₀ h₁ => he i (by lia))
  have ha:rd u.M 20=toWord acc∧rd u.M 21=0∧rd u.M 23=toWord m:=by
    have h:=hs.space
    simp (disch:=first | decide | ((try simp only [size_set]);lia))
      only [u,reset,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
    simp
  let v:St:=⟨entryK 202 23 (toWord m) u.M,u.o⟩
  have hv:Ready v:=hu.entry 23 m
  have hstart:Clear s v 0 :=
    ⟨hv,by simp,(entryK_frame _ (by decide:202≠20) (by decide)).trans ha.1,
      (entryK_frame _ (by decide:202≠21) (by decide)).trans ha.2.1,
      fun i hi hj _ => (entryK_frame _ (Ne.symm hj) (by unfold cTmp;lia)).trans
        (he i (by lia))⟩
  exact ⟨hu,ha.2.2,hstart⟩
attribute [local irreducible] semXIR
theorem clear_loop (I:Array Word) (m:Nat) (hm:m≤65536) (hs:Ready s) :
    Clear s (semXIR I (.loopK 202 23 (toWord m) erase.ir) (refresh m s)) m:=by
  obtain ⟨hu,ha,hstart⟩:=reset_ok m hs
  exact loopK_runLe I erase.ir (fun n v => Clear s v n) (refresh m s) hu.inv
    (by decide:4 < 202) (by decide) (by decide) (by decide) ha le_rfl
    (by lia) hstart (fun n _ hn h => clear_step I h (by lia))
theorem clear_all (I:Array Word) (d:Nat) (hd:d≤16) (hs:Ready s) :
    Clear s (semXIR I (clearRow d).ir s) (2^d):=by
  have hm:2^d≤65536:=(Nat.pow_le_pow_right (by decide:0 < 2) hd).trans (by decide)
  rw [clearRow,Op.ir,semXIR_seq,Op.ir,semXIR]
  exact clear_loop I _ hm hs
attribute [local semireducible] semXIR entryK
theorem prepare (I:Array Word) (d taps:Nat) (hd:d≤16) (hi:Inv s.M)
    (hm:2^21 + 700≤s.M.size) :
    let v:=semXIR I ((setup taps).ir.seq (clearRow d).ir) s
    Ready v∧rd v.M 24=toWord taps∧rd v.M 30=toWord stream ∧
      (∀ j < 2^d,rd v.M (acc+j)=0) ∧
      ∀ i,30 < i→i≠202→(i < scratch∨stream≤ i)→ rd v.M i=rd s.M i:=by
  let u:=semXIR I (setup taps).ir s
  have hf:WF (setup taps).ir:=(Op.valid (p:=setup taps) (by simp +decide
    [setup,Op.check,Op.available,Prim.dst])).wf
  have hs:Ready u:=by
    refine ⟨inv_sem I hf hi,?_,by simp only [u,size_sem];exact hm⟩
    simp (disch:=first | decide | ((try simp only [size_set]);lia))
      only [Prepared,u,setup,Op.ir,semXIR,runPrims_cons,runPrims_nil,
      Prim.run,rd_set_self,rd_set_ne,size_set]
    simp;lia
  have hp:rd u.M 24=toWord taps∧rd u.M 30=toWord stream:=by
    simp (disch:=first | decide | ((try simp only [size_set]);lia))
      only [u,setup,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
    simp
  have hc:=clear_all I d hd hs
  have h':2^d≤65536:=(Nat.pow_le_pow_right (by decide:0 < 2) hd).trans (by decide)
  intro v
  refine ⟨hc.ok,(hc.keep _ (by decide) (by decide) (Or.inl (by decide))).trans hp.1,
    (hc.keep _ (by decide) (by decide) (Or.inl (by decide))).trans hp.2,hc.zero,?_⟩
  intro i h₀ h₁ h₂
  refine (hc.keep i (by lia) h₁ (by unfold scratch stream at h₂;unfold acc;lia)).trans ?_
  apply rd_runPrims_of_not_writes
  simp [Prim.dst]
  lia
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateClear
section SourceSeparateGenState
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
def tapAddr (d j:Nat):=stream+j*(d+1)
def subtotal (x:Nat→K) (z:Nat→List K) (n i:Nat) :=
  ∑ j∈Finset.range n,cell (expandRow (z j) (x j)) i
def retained (i:Nat):=30 < i∧i≠202∧i≠203∧(i < scratch∨stream≤ i)
structure Feed (sm:Bool) (s:St) (d taps:Nat) (x:Nat→K) (z:Nat→List K):Prop where
  weight : ∀ j<taps,At sm s (tapAddr d j) (x j)
  len : ∀ j<taps,(z j).length=d
  rest : ∀ j<taps,∀ i<d,At sm s (tapAddr d j+1+i) (cell (z j) i)
structure Partial (sm:Bool) (s u:St) (d n:Nat) (x:Nat→K) (z:Nat→List K):Prop where
  ok:Ready u
  cursor:rd u.M 30=toWord (tapAddr d n)
  summed : ∀ i<2^d,At sm u (acc+i) (subtotal x z n i)
  keep : ∀ i,retained i→ rd u.M i=rd s.M i
theorem zero_at (sm:Bool) (h:rd s.M i=0):At sm s i 0:=by
  have hz:eval32 0=0:=by
    have he:=eval32_xor 0 0
    rw [show (0:Word) ^^^ 0=0 from rfl] at he
    exact (add_left_cancel (show eval32 0 + eval32 0=eval32 0 + 0 by rw [← he,add_zero]))
  unfold At
  rw [h]
  exact ⟨fun _ => by decide,by cases sm;exact Machine.scalar_zero;exact hz⟩
theorem protected_stream (h:stream≤ i):retained i:=by
  unfold retained stream scratch at *;lia
attribute [local irreducible] semXIR entryK
theorem Ready.dec (h:Ready s):Ready (decS 202 s) :=
  h.move (inv_decS h.inv (by decide)) (size_decS ..)
    (fun i hi hj => rd_decS (by lia) _)
theorem partial_next (I:Array Word) (h:Partial sm s u d n x z)
    (hf:Feed sm s d taps x z) (hd:d≤16)
    (ht:taps≤40) (hn:n<taps) :
    Partial sm s (decS 202 (semXIR I (expansion sm d).ir u)) d (n+1) x z:=by
  have hs:stream≤tapAddr d n:=Nat.le_add_right _ _
  have hx:tapAddr d n+16 < 2^64:=by
    have hv:=Nat.mul_le_mul (show n≤40 by lia) (show d+1≤17 by lia)
    unfold tapAddr stream;lia
  have hw:At sm u (tapAddr d n) (x n):=(hf.weight _ hn).trans (h.keep _ (protected_stream hs))
  have hz:=hf.len n hn
  have he:=expand_effect I h.ok h.cursor hs hx hw (z n) (by lia)
    (fun i hi => (hf.rest n hn i (by lia)).trans (h.keep _ (protected_stream (by lia))))
  rw [hz] at he
  refine ⟨he.ok.dec,?_,?_,?_⟩
  · rw [rd_decS (by decide),he.cursor]
    unfold tapAddr
    rw [Nat.succ_mul]
    congr 1;lia
  · intro i hi
    rw [subtotal,Finset.sum_range_succ,add_comm (∑ j∈Finset.range n,cell (expandRow (z j) (x j)) i)]
    have hsum:=he.summed i hi (subtotal x z n i) (by rw [zero_add];exact h.summed i hi)
    rw [zero_add] at hsum
    exact hsum.trans (rd_decS (by unfold acc;lia) _)
  · intro i hi
    have hv:2^d≤65536:=(Nat.pow_le_pow_right (by decide:0<2) hd).trans (by decide)
    unfold retained at hi
    refine (rd_decS (by lia) _).trans ((he.frame _ (by unfold Portable;lia) ?_ ?_).trans
      (h.keep _ hi))
    all_goals unfold scratch stream at hi; simp only [scratch,acc]; lia
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenState
section SourceSeparateGenCombine
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
attribute [local irreducible] semXIR entryK
theorem partial_zero (hs:Ready u)
    (hp:rd u.M 30=toWord stream) (hz : ∀ i<2^d,rd u.M (acc+i)=0)
    (hf : ∀ i,30 < i→i≠202→(i < scratch∨stream≤ i)→ rd u.M i=rd s.M i) :
    Partial sm s ⟨entryK 202 24 (toWord taps) u.M,u.o⟩ d 0 x z:=by
  refine ⟨hs.entry 24 taps,?_,?_,?_⟩
  · exact (entryK_frame _ (by decide:202≠30) (by decide)).trans
      (hp.trans (by simp [tapAddr]))
  · intro i hi
    rw [subtotal,Finset.range_zero,Finset.sum_empty]
    exact zero_at sm ((entryK_frame _ (by unfold acc;lia) (by unfold cTmp acc;lia)).trans (hz i hi))
  · intro i hi
    unfold retained at hi
    exact (entryK_frame _ (by lia) (by unfold cTmp;lia)).trans (hf _ hi.1 hi.2.1 hi.2.2.2)
theorem combine_effect (I:Array Word) (h:Inv s.M) (hm:2^21+700≤s.M.size)
    (hf:Feed sm s d taps x z) (hd:d≤16) (ht:taps≤40) :
    Partial sm s (semXIR I (combine sm d taps).ir s) d taps x z:=by
  let u:=semXIR I ((setup taps).ir.seq (clearRow d).ir) s
  obtain ⟨hu,hv,hp,hz,hk⟩:=prepare (s:=s) I d taps hd h hm
  have hh:=loopK_runLe I (expansion sm d).ir (fun n v => Partial sm s v d n x z) u hu.inv
    (by decide:4 < 202) (by decide) (by decide) (by decide) hv le_rfl
    (by lia) (partial_zero hu hp hz hk) (fun n _ hn h => partial_next I h hf hd ht hn)
  simp only [u,semXIR_seq] at hh
  rw [combine,Op.ir,semXIR_seq,Op.ir,semXIR_seq,Op.ir]
  exact hh
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenCombine
section SourceSeparateGenWord
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
open Lvm6.Hybrid.Decoder.Walk.Dense.Work (half half_low half_high)
def mergeWord (lo hi:Word):=(hi <<< (32:Nat)) ||| lo
theorem half_or (a b:Word) (i:Nat):half (a ||| b) i=half a i ||| half b i:=by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [half,BitVec.toNat_and,BitVec.toNat_or,BitVec.toNat_ushiftRight,
    Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_or]
  cases (0xffffffff:Word).toNat.testBit j <;> simp
theorem merged_halves {a b:Word} (ha:a.toNat < 2^32) (hb:b.toNat < 2^32) :
    half (mergeWord a b) 0=a∧half (mergeWord a b) 1=b:=by
  simp only [mergeWord,half_or,(half_low a ha).1,(half_low a ha).2,(half_high b hb).1,
    (half_high b hb).2]
  simp
def srcAt (sm:Bool) (i:Nat):=acc + (if sm then 2*i else i)
def blockWord (sm:Bool) (s:St) (i:Nat) :=
  if sm then mergeWord (rd s.M (acc+2*i)) (rd s.M (acc+2*i+1)) else rd s.M (acc+i)
def countOut (sm:Bool) (d:Nat):=if sm then 2^(d-1) else 2^d
def outValue (sm:Bool) (s:St) (dst i:Nat) :=
  if sm then eval32 (Dense.lane s.M dst i) else Machine.scalar (rd s.M (dst+i))
theorem out_spec (h : ∀ j < countOut sm d,rd u.M (dst+j)=blockWord sm s j)
    (hs : ∀ j < 2^d,At sm s (acc+j) (subtotal x z taps j))
    (hd:0 < d) (hi:i < 2^d):outValue sm u dst i=subtotal x z taps i:=by
  cases sm
  · change Machine.scalar (rd u.M (dst+i))=_
    rw [h i hi]
    exact (hs i hi).2
  · have hn:2^d=2^(d-1)*2:=by rw [← pow_succ,show d-1+1=d by lia]
    have ha:=hs (2*(i/2)) (by lia)
    have hb:=hs (2*(i/2)+1) (by lia)
    rw [← Nat.add_assoc] at hb
    have he:=merged_halves (ha.1 rfl) (hb.1 rfl)
    change eval32 (half (rd u.M (dst+i/2)) (i%2))=_
    rw [h _ (by change i/2 < 2^(d-1);lia)]
    rcases (show i%2=0∨i%2=1 by lia) with h'|h'
    · rw [h']
      change eval32 (half (mergeWord _ _) 0)=_
      rw [he.1]
      exact ha.2.trans (congrArg (subtotal x z taps) (by lia))
    · rw [h']
      change eval32 (half (mergeWord _ _) 1)=_
      rw [he.2]
      exact hb.2.trans (congrArg (subtotal x z taps) (by lia))
structure Cursor (sm:Bool) (s:St) (dst i:Nat):Prop where
  ok:Ready s
  fromLo:rd s.M 20=toWord (srcAt sm i)
  fromHi:sm=true→ rd s.M 21=toWord (srcAt sm i + 1)
  shift:rd s.M 22=32
  stride:rd s.M 23=2
  dest:rd s.M 31=toWord (dst+i)
def safe (i:Nat):=30 < i∧i≠31∧i≠202∧i≠203
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenWord
section SourceSeparateGenAPI
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
structure Generated (sm:Bool) (s u:St) (dst d taps:Nat)
    (x:Nat→K) (z:Nat→List K):Prop where
  ok:Ready u
  next:rd u.M 31=toWord (dst + countOut sm d)
  value : ∀ i<2^d,outValue sm u dst i=subtotal x z taps i
  keep : ∀ i,retained i→i≠31→(i < dst∨dst + countOut sm d≤ i)→ rd u.M i=rd s.M i
def Specification :=
  ∀ {sm:Bool} {s:St} {dst d taps:Nat} {x:Nat→K} {z:Nat→List K}
    (I:Array Word),Inv s.M→2^21+700≤s.M.size→Feed sm s d taps x z →
    0<d→d≤16→taps≤40→ rd s.M 31=toWord dst→stream≤dst →
    dst+countOut sm d≤s.M.size→dst+countOut sm d≤2^64 →
    Generated sm s (semXIR I (generate sm d taps).ir s) dst d taps x z
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenAPI
section SourceSeparateGenAssemble
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
def joinCode:List Prim:=[.op .shl 19 19 22,.op .or 18 19 18]
def fetchWord (sm:Bool):XIR :=
  if sm then .seq (.load 18 20) (.seq (.load 19 21) (.blk joinCode)) else .load 18 20
def sparedReg (j:Nat):=8 < j∧j≠18∧j≠19
structure Got (sm:Bool) (s u:St) (i:Nat):Prop where
  inv:Inv u.M
  val:rd u.M 18=blockWord sm s i
  keep : ∀ j,sparedReg j→ rd u.M j=rd s.M j
theorem joined {M:Mem} (hi:Inv M) (hh:rd M 22=32) :
    rd (runPrims joinCode M) 18=mergeWord (rd M 18) (rd M 19):=by
  have hm:256≤M.size:=hi.1
  simp (disch:=first | decide | ((try simp only [size_set]);lia))
    only [joinCode,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hh]
  rfl
attribute [local irreducible] semXIR runPrims
theorem fetched (I:Array Word) (h:Cursor sm s dst i) (hi:i<65536) :
    Got sm s (semXIR I (fetchWord sm) s) i:=by
  let t:=semXIR I (.load 18 20) s
  obtain ⟨ht,hf,hg⟩:=load_sem I s h.ok.inv (d:=18) (by decide) (by decide)
    h.fromLo (by unfold srcAt acc;split <;> lia)
  cases sm
  · rw [fetchWord,ite_eq_right (by decide)]
    exact ⟨hg,ht,fun j hj => hf _ hj.2.1⟩
  have hw:rd t.M 21=toWord (acc+2*i+1):=(hf _ (by decide)).trans (h.fromHi rfl)
  let v:=semXIR I (.load 19 21) t
  obtain ⟨hv,hp,hq⟩:=load_sem I t hg (d:=19) (by decide) (by decide) hw
    (by unfold acc;lia)
  have hs:rd v.M 22=32:=(hp _ (by decide)).trans ((hf _ (by decide)).trans h.shift)
  have hx:rd (runPrims joinCode v.M) 18=blockWord true s i:=by
    rw [joined hq hs,hp 18 (by decide),ht,hv,hf _ (by unfold acc;lia)]
    simp [blockWord,srcAt]
  rw [fetchWord,ite_eq_left rfl,semXIR_seq,semXIR_seq,semXIR]
  refine ⟨inv_runPrims (ps:=joinCode) (by simp [joinCode,Prim.dst]) hq,hx,?_⟩
  intro j hj
  have hd:rd (runPrims joinCode v.M) j=rd v.M j:=by
    apply rd_runPrims_of_not_writes
    unfold sparedReg at hj
    simp [joinCode,Prim.dst];lia
  exact hd.trans ((hp _ hj.2.2).trans (hf _ hj.2.1))
theorem Cursor.copy (h:Cursor sm s dst i) (hi:Inv u.M) (hs:u.M.size=s.M.size)
    (hf : ∀ j,12≤j→j≤31→j≠18→j≠19→ rd u.M j=rd s.M j) :
    Cursor sm u dst i:=by
  refine ⟨h.ok.move hi hs (fun j hj hk => hf _ hj (by lia) (by lia) (by lia)),
    ?_,?_,?_,?_,?_⟩
  · exact (hf _ (by decide) (by decide) (by decide) (by decide)).trans h.fromLo
  · exact fun g => (hf _ (by decide) (by decide) (by decide) (by decide)).trans (h.fromHi g)
  · exact (hf _ (by decide) (by decide) (by decide) (by decide)).trans h.shift
  · exact (hf _ (by decide) (by decide) (by decide) (by decide)).trans h.stride
  · exact (hf _ (by decide) (by decide) (by decide) (by decide)).trans h.dest
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenAssemble
section SourceSeparateGenAdvance
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
def advanceCode (sm:Bool):List Prim :=
  if sm then [.op .add 20 20 23,.op .add 21 21 23,.op .add 31 31 cOne]
  else [.op .add 20 20 cOne,.op .add 31 31 cOne]
theorem advance_keep {M:Mem} (sm:Bool) (hj:j≠20) (hk:j≠21) (hp:j≠31) :
    rd (runPrims (advanceCode sm) M) j=rd M j:=by
  apply rd_runPrims_of_not_writes
  cases sm <;> simp [advanceCode,Prim.dst] <;> lia
theorem advanced (h:Cursor sm s dst i) :
    Cursor sm ⟨runPrims (advanceCode sm) s.M,s.o⟩ dst (i+1):=by
  have hp:rd s.M cOne=1:=h.ok.inv.2 _ (by decide)
  have hs:=h.ok.space
  refine ⟨h.ok.move (inv_runPrims (ps:=advanceCode sm)
      (by cases sm <;> simp [advanceCode,Prim.dst]) h.ok.inv)
    (size_runPrims ..) (fun j hj hk => advance_keep _ (by lia) (by lia) (by lia)),
    ?_,?_,(advance_keep _ (by decide) (by decide) (by decide)).trans h.shift,
    (advance_keep _ (by decide) (by decide) (by decide)).trans h.stride,?_⟩
  · cases sm <;>
      simp (disch:=first | decide | ((try simp only [size_set]);lia)) only
        [advanceCode,ite_true,ite_false,Bool.false_eq_true,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_self,rd_set_ne,h.fromLo,h.stride,hp]
    · exact (nextWord (acc+i)).trans (congrArg toWord (by simp [srcAt,add_assoc]))
    · exact (toWord_add (acc+2*i) 2).trans (congrArg toWord (by simp [srcAt];lia))
  · intro hs'
    subst sm
    simp (disch:=first | decide | ((try simp only [size_set]);lia)) only
      [advanceCode,ite_true,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
      h.fromHi rfl,h.stride]
    exact (toWord_add (acc+2*i+1) 2).trans (congrArg toWord (by simp [srcAt];lia))
  · cases sm <;>
      simp (disch:=first | decide | ((try simp only [size_set]);lia)) only
        [advanceCode,ite_true,ite_false,Bool.false_eq_true,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_self,rd_set_ne,h.dest,hp] <;>
      exact (nextWord (dst+i)).trans (congrArg toWord (by lia))
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenAdvance
section SourceSeparateGenSend
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
def sendWord (sm:Bool):Op:=if sm then pack else copy
theorem send_eq (I:Array Word) (s:St) (sm:Bool) :
    semXIR I (sendWord sm).ir s =
    semXIR I (.blk (advanceCode sm))
      (semXIR I (.store 31 18) (semXIR I (fetchWord sm) s)):=by
  cases sm <;> simp [sendWord,pack,copy,Op.ir,advanceCode,fetchWord,joinCode,semXIR_seq]
attribute [local irreducible] semXIR
theorem Cursor.dec (h:Cursor sm s dst i):Cursor sm (decS 202 s) dst i :=
  h.copy (inv_decS h.ok.inv (by decide)) (size_decS ..)
    (fun j hj hk _ _ => rd_decS (by lia) _)
theorem stored (I:Array Word) (h:Cursor sm s dst i) (hi:i<65536)
    (hd:Writable s (dst+i)) :
    let v:=semXIR I (.store 31 18) (semXIR I (fetchWord sm) s)
    Cursor sm v dst i∧rd v.M (dst+i)=blockWord sm s i ∧
      ∀ j,safe j→j≠dst+i→ rd v.M j=rd s.M j:=by
  let t:=semXIR I (fetchWord sm) s
  have hg:=fetched I h hi
  have hx:=hd.lo
  unfold regs at hx
  have ht:Cursor sm t dst i:=h.copy hg.inv (size_sem ..)
    (fun j hj _ hn ho => hg.keep _ ⟨by lia,hn,ho⟩)
  obtain ⟨ha,hf,hv⟩:=store_sem I t ht.ok.inv (v:=18) (by decide) (by decide)
    ht.dest hd.lo hd.hi (by unfold t;rw [size_sem];exact hd.room)
  refine ⟨ht.copy hv (size_sem ..) (fun j hj hk _ _ => hf _ (by lia) (by unfold cTmp;lia)),
    ha.trans hg.val,?_⟩
  intro j hj hn
  unfold safe at hj
  exact (hf _ hn (by unfold cTmp;lia)).trans (hg.keep j (by unfold sparedReg;lia))
theorem sent (I:Array Word) (h:Cursor sm s dst i) (hi:i<65536)
    (hd:Writable s (dst+i)) :
    let v:=decS 202 (semXIR I (sendWord sm).ir s)
    Cursor sm v dst (i+1)∧rd v.M (dst+i)=blockWord sm s i ∧
      ∀ j,safe j→j≠dst+i→ rd v.M j=rd s.M j:=by
  obtain ⟨ht,hv,hk⟩:=stored I h hi hd
  have hx:=hd.lo
  unfold regs at hx
  rw [send_eq,semXIR]
  refine ⟨(advanced ht).dec,?_,?_⟩
  · exact (rd_decS (by lia) _).trans
      ((advance_keep _ (by lia) (by lia) (by lia)).trans hv)
  intro j hj hn
  unfold safe at hj
  exact (rd_decS (by lia) _).trans
    ((advance_keep _ (by lia) (by lia) (by lia)).trans (hk j hj hn))
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenSend
section SourceSeparateGenDump
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
attribute [local irreducible] semXIR entryK
structure Dumped (sm:Bool) (s u:St) (dst n:Nat):Prop where
  cursor:Cursor sm u dst n
  size:u.M.size=s.M.size
  done : ∀ i<n,rd u.M (dst+i)=blockWord sm s i
  keep : ∀ j,safe j→(j < dst∨dst+n≤j)→ rd u.M j=rd s.M j
theorem dump_step (I:Array Word) (h:Dumped sm s u dst n)
    (hi:n<65536) (hd:stream≤dst) (hw:Writable u (dst+n)) :
    Dumped sm s (decS 202 (semXIR I (sendWord sm).ir u)) dst (n+1):=by
  obtain ⟨hc,hv,hf⟩:=sent I h.cursor hi hw
  have hs (i:Nat) (hi:i<131072):rd u.M (acc+i)=rd s.M (acc+i) :=
    h.keep _ (by unfold safe acc;lia) (.inl (by unfold acc;unfold stream at hd;lia))
  refine ⟨hc,(size_decS ..).trans ((size_sem ..).trans h.size),?_,?_⟩
  · intro i h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'|rfl
    · exact (hf _ (by unfold safe;unfold stream at hd;lia) (by lia)).trans (h.done i h')
    · rw [hv,blockWord,blockWord,Nat.add_assoc acc,hs _ (by lia),hs _ (by lia),hs _ (by lia)]
  intro j hj h'
  exact (hf _ hj (by lia)).trans (h.keep j hj (by lia))
def configure (n:Nat):List Prim :=
  [.const 20 (toWord acc),.const 21 (toWord (acc+1)),.const 22 32,
    .const 23 2,.const 24 (toWord n)]
def configured (s:St) (n:Nat):St:=⟨runPrims (configure n) s.M,s.o⟩
theorem dump_init (sm:Bool) (n:Nat) (hs:Ready s) (hd:rd s.M 31=toWord dst) :
    let u:=configured s n
    Ready u∧rd u.M 24=toWord n ∧
    Dumped sm s ⟨entryK 202 24 (toWord n) u.M,u.o⟩ dst 0:=by
  intro u
  have hp (j:Nat) (hj:j < 20∨24 < j):rd u.M j=rd s.M j:=by
    apply rd_runPrims_of_not_writes
    simp [configure,Prim.dst];lia
  have ht:Ready u:=hs.move
    (inv_runPrims (ps:=configure n) (by simp [configure,Prim.dst]) hs.inv)
    (size_runPrims ..) (fun i hi hj => hp _ (by lia))
  have hg:Cursor sm u dst 0∧rd u.M 24=toWord n:=by
    have hx:=hs.space
    refine ⟨⟨ht,?_,?_,?_,?_,(hp _ (by decide)).trans hd⟩,?_⟩
    all_goals
      simp (disch:=first | decide | ((try simp only [size_set]);lia)) only
        [u,configured,configure,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
    all_goals simp [srcAt]
  have he:Cursor sm ⟨entryK 202 24 (toWord n) u.M,u.o⟩ dst 0 :=
    hg.1.copy (ht.entry 24 n).inv (size_entryK ..)
      (fun i hi hj _ _ => entryK_frame _ (by lia) (by unfold cTmp;lia))
  exact ⟨ht,hg.2,he,(size_entryK ..).trans (size_runPrims ..),by simp,
    fun j hj _ => by
      unfold safe at hj
      exact (entryK_frame _ (by lia) (by unfold cTmp;lia)).trans (hp _ (by lia))⟩
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenDump
section SourceSeparateGenerate
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 850000
noncomputable section
variable {sm:Bool} {s u v t:St} {m n i j k d taps dst:Nat} {x:Nat→K} {z:Nat→List K}
theorem cfg_eq (I:Array Word) (s:St) (n:Nat) :
    semXIR I (.blk (configure n)) s=configured s n:=rfl
attribute [local irreducible] semXIR entryK
theorem dump_effect (I:Array Word) (hs:Ready s)
    (hd:rd s.M 31=toWord dst) (hl:stream≤dst)
    (hr:dst+countOut sm d≤s.M.size) (hh:dst+countOut sm d≤2^64) (he:d≤16) :
    Dumped sm s (semXIR I (dump sm d).ir s) dst (countOut sm d):=by
  have hn:countOut sm d≤65536:=by
    unfold countOut
    split <;> exact (Nat.pow_le_pow_right (by decide:0<2) (show _≤16 by lia)).trans (by decide)
  let n:=countOut sm d
  obtain ⟨hu,hv,hi⟩:=dump_init sm n hs hd
  have hw (j:Nat) (u:St) (hj:j<n) (h:Dumped sm s u dst j) :
      Writable u (dst+j):=by
    have:=h.size
    unfold n at hj
    exact ⟨by unfold regs;unfold stream at hl;lia,by lia,by lia⟩
  have ht:=loopK_runLe I (sendWord sm).ir (fun j u => Dumped sm s u dst j)
    (configured s n) hu.inv (by decide:4 < 202) (by decide) (by decide) (by decide) hv
    le_rfl (by unfold n;lia) hi (fun j v hj h => dump_step I h
      (by unfold n at hj;lia) hl (hw j v hj h))
  simp only [dump,Op.ir,semXIR_seq]
  change Dumped sm s (semXIR I (.loopK 202 24 (toWord n) (sendWord sm).ir)
    (semXIR I (.blk (configure n)) s)) dst n
  rw [cfg_eq]
  exact ht
theorem generated:Specification:=by
  intro sm s dst d taps x z I h hm hf hp hd ht hv hl hr hh
  let u:=semXIR I (combine sm d taps).ir s
  have hc:=combine_effect I h hm hf hd ht
  have hu:rd u.M 31=toWord dst:=(hc.keep _ (by unfold retained scratch stream;decide)).trans hv
  have hg:=dump_effect (s:=u) (sm:=sm) (d:=d) I hc.ok hu hl
    (by unfold u;rw [size_sem];exact hr) hh hd
  rw [generate,Op.ir,semXIR_seq]
  refine ⟨hg.cursor.ok,hg.cursor.dest,fun i hi => out_spec hg.done hc.summed hp hi,?_⟩
  intro i hi hn ha
  exact (hg.keep i ⟨hi.1,hn,hi.2.1,hi.2.2.1⟩ ha).trans (hc.keep i hi)
end
end SuffixCheckBridge.Matrix.X
end SourceSeparateGenerate
