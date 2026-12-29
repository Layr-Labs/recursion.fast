import PackedRHSFinal
section SourceSeparateTriOffsets
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def offsets (v:Nat):List Prim:=[
 .op .mul 6034 6015 6040,.op .add 6034 6034 6000,.op .shr 6052 6020 3006,
 .op .add 6034 6034 6052,.op .mul 6035 6020 6040,.op .add 6035 6035 6000,
 .op .shr 6052 v 3006,.op .add 6035 6035 6052,.op .mul 6036 6015 6040,
 .op .add 6036 6036 6000,.op .shr 6052 v 3006,.op .add 6036 6036 6052,
 .op .xor 6027 5001 3015]
def calcOffset (M:Mem) (x y:Nat) :=
  XOp.add.eval (XOp.add.eval (XOp.mul.eval (rd M x) (rd M 6040)) (rd M 6000))
    (XOp.shr.eval (rd M y) (rd M 3006))
theorem raw (M:Mem) (hs:2^34≤M.size) {v:Nat} (hv:v=6021∨v=6016) :
    let N:=runPrims (offsets v) M
    rd N 6034=calcOffset M 6015 6020∧rd N 6035=calcOffset M 6020 v ∧
    rd N 6036=calcOffset M 6015 v∧rd N 6027=XOp.xor.eval (rd M 5001) (rd M 3015):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block (offsets v) (by
      intro p hp
      simp only [offsets,List.mem_cons,List.not_mem_nil] at hp
      rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h) <;>
        first | contradiction | (simp only [Prim.dst];exact Bounds.below hs))
  rcases hv with rfl|rfl <;> exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem calcOffset_eval (h:Control.Run M sp) (hx:rd M i=toWord r)
    (hy:rd M j=toWord a) (ha:a<2^64) :
    calcOffset M i j=toWord (atRow r (a/2)):=by
  rw [calcOffset,hx,h.stride,h.base,Pivot.row_pointer,hy,h.ready.one,
    show (1:Word)=toWord 1 from rfl,shr_toWord ha (by decide)]
  exact toWord_add _ _
def notTouched (v:Nat):=v≠6034∧v≠6035∧v≠6036∧v≠6052∧v≠6027
theorem offsets_keep (M:Mem) (v:Nat) (hz:notTouched z) :
    rd (runPrims (offsets v) M) z=rd M z:=by
  apply rd_runPrims_of_not_writes
  intro p hp
  unfold notTouched at hz
  simp only [offsets,List.mem_cons,List.not_mem_nil] at hp
  rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h) <;>
    first | contradiction | (simp only [Prim.dst];lia)
theorem offsets_run (h:Control.Run M sp) (v:Nat) :
    Control.Run (runPrims (offsets v) M) sp :=
  run_copy h (h.ready.block (by simp +decide [offsets,Prim.dst,Tiny.frozen]))
    (fun i hi => offsets_keep M v (by unfold fixed Control.protectedReg at hi;unfold notTouched;omega))
def offsetState (v:Nat) (s:St):St:=⟨runPrims (offsets v) s.M,s.o⟩
attribute [local irreducible] issued Writer.save semXIR runPrims
theorem send_call (I:Array Word) (h:Control.Run s.M sp)
    {v:Nat} (hv:v=6021∨v=6016)
    (ha:rd s.M 6015=toWord a) (hr:rd s.M 6020=toWord r) (hc:rd s.M v=toWord (2*c))
    (hn:rd s.M 6038=toWord n) (hr':r<2^64) (hc':2*c<2^64) :
    let N:=(issued I 6038 (offsetState v s)).M
    Call N sp a (r/2) r c n∧Control.Frame s.M N:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=raw s.M h.ready.size hv
  rw [calcOffset_eval h ha hr hr'] at h₁
  rw [calcOffset_eval h hr hc hc',show 2*c/2=c by lia] at h₂
  rw [calcOffset_eval h ha hc hc',show 2*c/2=c by lia] at h₃
  rw [h.grid,h.ready.zero,XOp.eval,word_xor_zero] at h₄
  have hd:=(offsets_keep (z:=6038) s.M v (by unfold notTouched;decide)).trans hn
  obtain ⟨he,hf⟩:=call_saved (k:=6038) (a:=a) (b:=r/2) (r:=r) (c:=c) (n:=n) (s:=offsetState v s) I (offsets_run h v) h₄ h₁ h₂ h₃
    (by unfold Writer.Sender;decide) hd
  exact ⟨he,fun i hi => by
    unfold Control.stable at hi
    exact (hf _ (by lia) (by lia) (by lia) (by lia)).trans
      (offsets_keep s.M v (by unfold notTouched;lia))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriOffsets
section SourceSeparateTriIssue
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {x y:Nat}
def issueCall (I:Array Word) (v:Nat) (s:St) :=
  issued I 6038 (offsetState v (semXIR I mark.ir s))
theorem offset_eval (I:Array Word) (v:Nat) (s:St) :
    semXIR I (.blk (offsets v)) s=offsetState v s:=rfl
theorem fused (I:Array Word) (s:St) :
    semXIR I (.blk [.op .add 6027 6027 3006,.const 6012 1]) s =
    semXIR I (.blk [.const 6012 1]) (semXIR I Writer.adv s):=rfl
attribute [local irreducible] semXIR turn turns runPrims
theorem z50_eq (I:Array Word) (s:St) :
    semXIR I Solve.z50.ir s=issueCall I 6021 s:=by
  unfold issueCall
  rw [← offset_eval I 6021]
  simp only [Solve.z50,issued,callOps,Writer.save,Writer.advWrite,Writer.adv,Writer.write,
    offsets,mark,Op.ir,semXIR_seq,fused]
theorem z53_eq (I:Array Word) (s:St) :
    semXIR I Solve.z53.ir s=issueCall I 6016 s:=by
  unfold issueCall
  rw [← offset_eval I 6016]
  simp only [Solve.z53,issued,callOps,Writer.save,Writer.advWrite,Writer.adv,Writer.write,
    offsets,mark,Op.ir,semXIR_seq,fused]
theorem send_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 1 a b n p x y z) (hl:Control.Loaded s.M 1 a b n p x y z)
    {v:Nat} (hv:v=6021∨v=6016)
    (hc:rd s.M v=toWord (2*c)) (ha:a<2^64) (hc':2*c<2^64) :
    let N:=(decS 200 (issueCall I v s)).M
    Call N sp (a+n/2) (a/2) a c (n/2)∧Control.Instr N sp 1 a b n (p+1) x y z ∧
    ∀ i,Control.stable i→(i<sp∨sp+8≤ i)→ rd N i=rd s.M i:=by
  have hm:=mark_ok I h hl.phase
  have hx:=h.low
  have h₁ (z:Nat) (hz:z=6015∨z=6020∨z=6038∨z=v) :
      rd (semXIR I mark.ir s).M z=rd s.M z :=
    hm.keep _ (by unfold saved;lia) (by lia)
  obtain ⟨ht,hf⟩:=send_call (s:=semXIR I mark.ir s) I hm.run hv
    ((h₁ _ (by lia)).trans hl.south) ((h₁ _ (by lia)).trans hl.start)
    ((h₁ _ (by lia)).trans hc) ((h₁ _ (by lia)).trans hl.half) ha hc'
  let t:=issueCall I v s
  have hd:Tiny.Ready (decS 200 t).M :=
    ht.ready.set (by decide) (by unfold Tiny.frozen;decide)
  have hu (i:Nat) (hi:Control.stable i) :
      rd (decS 200 t).M i=rd (semXIR I mark.ir s).M i :=
    (rd_decS (by unfold Control.stable at hi;lia) t).trans (hf _ hi)
  exact ⟨ht.move hd (fun i hi => rd_decS (by unfold fixed Control.protectedReg at hi;omega) t),
    instr_copy (hm.parent hs) (fun i hi _ => hu i (by unfold Control.stable;exact .inr (.inr (.inr (Nat.le_trans hx hi))))),
    fun i hi hj => (hu i hi).trans (hm.keep _ (by unfold saved;unfold Control.stable at hi;lia)
      (by lia))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriIssue
section SourceSeparateTriJump
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {w:Nat}
structure Pos (M:Mem) (sp a c w p:Nat):Prop where
  run:Control.Run M sp
  instr:Control.Instr M sp 1 a (2*c) (2*w) p 0 0 0
theorem jump (I:Array Word) (h:Pos s.M sp a c w p)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hp:p≤6)
    {q:Op} (hr:Route p Solve.z61 q) :
    ∃ t:St,Control.Run t.M sp∧Control.Instr t.M sp 1 a (2*c) (2*w) p 0 0 0 ∧
      Control.Loaded t.M 1 a (2*c) (2*w) p 0 0 0∧Control.Frame s.M t.M ∧
      turn I s=decS 200 (semXIR I q.ir t):=by
  have hx:=hb.right
  obtain ⟨u,hu,hl,hf,he⟩:=Control.tri_large I h.run h.instr (by lia) (by lia)
  obtain ⟨t,ht,hl',hf',he'⟩:=route_ok I hu hl hp hr
  have hg:=hf.trans hf'
  exact ⟨t,ht,h.instr.copy hg h.run.low,hl',hg,by rw [turn,he,he']⟩
def advanced (M N:Mem) (sp:Nat) :=
  ∀ z,guard sp z→ rd N z=rd M z
theorem adv_ok (hl:7000≤sp) (hh:sp+p≤65536)
    (hf : ∀ z,Control.stable z→(z<sp∨sp+p≤z)→ rd N z=rd M z) :
    advanced M N sp :=
  fun _ hz => hf _ (guard_stable hz) (by unfold guard at hz;lia)
structure Spawn (M N:Mem) (sp a c w p r b:Nat):Prop where
  run:Control.Run N (sp+8)
  parent:Control.Instr N sp 1 a (2*c) (2*w) (p+1) 0 0 0
  child:Control.Instr N (sp+8) 1 r (2*b) w 0 0 0 0
  keep:advanced M N sp
theorem spawned (I:Array Word) (h:Pos s.M sp a c w p)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hp:p≤6) (hh:sp+16≤65536)
    {q:Op} (hr:Route p Solve.z61 q)
    (body : ∀ {u:St},Control.Run u.M sp→Control.Instr u.M sp 1 a (2*c) (2*w) p 0 0 0 →
      Control.Loaded u.M 1 a (2*c) (2*w) p 0 0 0→sp+16≤65536 →
      Pushed u.M (decS 200 (semXIR I q.ir u)).M sp 1 a (2*c) (2*w) p 0 0 0 1 i j)
    (hi:i=r) (hj:j=2*b) :
    Spawn s.M (turn I s).M sp a c w p r b:=by
  obtain ⟨t,ht,hu,hl,hf,he⟩:=jump I h hb hw hp hr
  have hs:=body ht hu hl hh
  have hc:=hs.child
  rw [hi,hj,show 2*w/2=w by lia] at hc
  rw [he]
  exact ⟨hs.run,hs.parent,hc,fun z hz =>
    (adv_ok ht.low hh hs.frame _ hz).trans (hf _ (guard_stable hz))⟩
theorem retired (I:Array Word) (h:Pos s.M sp a c w 6)
    (hb:Bounds a c (2*w)) (hw:64≤w) :
    Control.Popped (turn I s).M sp∧Control.Frame s.M (turn I s).M:=by
  obtain ⟨t,ht,hu,hl,hf,he⟩:=jump I h hb hw (by decide) route61_6
  obtain ⟨hp,hg⟩:=Control.pop I ht
  rw [he]
  exact ⟨dec_pop hp,fun z hz =>
    (rd_decS (by unfold Control.stable at hz;lia) _).trans ((hf.trans hg) z hz)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriJump
section SourceSeparateTriLaid
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {w:Nat}
structure Laid (M N:Mem) (sp a c w p b:Nat):Prop where
  call:Call N sp (a+w) (a/2) a b w
  parent:Control.Instr N sp 1 a (2*c) (2*w) (p+1) 0 0 0
  keep:advanced M N sp
theorem laid (I:Array Word) (h:Pos s.M sp a c w p)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hp:p≤6)
    {q:Op} (hr:Route p Solve.z61 q)
    {v:Nat} (hv:v=6021∨v=6016)
    (body : ∀ u,semXIR I q.ir u=issueCall I v u)
    (hc : ∀ {M:Mem},Control.Loaded M 1 a (2*c) (2*w) p 0 0 0→ rd M v=toWord (2*b))
    (hb':2*b≤65536) :
    Laid s.M (turn I s).M sp a c w p b:=by
  obtain ⟨t,ht,hu,hl,hf,he⟩:=jump I h hb hw hp hr
  have hx:=hb.left
  have hy:=hb.right
  obtain ⟨ht',hi,hg⟩:=send_ok I ht hu hl hv (hc hl) (by lia) (Nat.lt_of_le_of_lt hb' (by decide))
  rw [show 2*w/2=w by lia] at ht'
  rw [he,body]
  exact ⟨ht',hi,fun z hz =>
    (adv_ok ht.low ht.high hg _ hz).trans (hf _ (guard_stable hz))⟩
theorem one (I:Array Word) (h:Pos s.M sp a c w 1)
    (hb:Bounds a c (2*w)) (hw:64≤w) :
    Laid s.M (turn I s).M sp a c w 1 c :=
  laid I h hb hw (by decide) route61_1 (Or.inl rfl) (z50_eq I)
    (fun h => h.target) (by have:=hb.right;lia)
theorem four (I:Array Word) (h:Pos s.M sp a c w 4)
    (hb:Bounds a c (2*w)) (hw:64≤w) (he:w%2=0) :
    Laid s.M (turn I s).M sp a c w 4 (c+w/2) :=
  laid I h hb hw (by decide) route61_4 (Or.inr rfl) (z53_eq I)
    (fun h => h.east.trans (congrArg toWord (by lia))) (by have:=hb.right;lia)
theorem step0 (I:Array Word) (h:Pos s.M sp a c w 0)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hh:sp+16≤65536)  :
    Spawn s.M (turn I s).M sp a c w 0 a c :=
  spawned I h hb hw (by decide) hh route61_0 (fun h => z49_ok I h) (rfl) (rfl)
theorem step2 (I:Array Word) (h:Pos s.M sp a c w 2)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hh:sp+16≤65536)  :
    Spawn s.M (turn I s).M sp a c w 2 (a+w) c :=
  spawned I h hb hw (by decide) hh route61_2 (fun h => z51_ok I h) (by lia) (rfl)
theorem step3 (I:Array Word) (h:Pos s.M sp a c w 3)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hh:sp+16≤65536) (he:w%2=0) :
    Spawn s.M (turn I s).M sp a c w 3 a (c+w/2) :=
  spawned I h hb hw (by decide) hh route61_3 (fun h => z52_ok I h) (rfl) (by lia)
theorem step5 (I:Array Word) (h:Pos s.M sp a c w 5)
    (hb:Bounds a c (2*w)) (hw:64≤w) (hh:sp+16≤65536) (he:w%2=0) :
    Spawn s.M (turn I s).M sp a c w 5 (a+w) (c+w/2) :=
  spawned I h hb hw (by decide) hh route61_5 (fun h => z54_ok I h) (by lia) (by lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriLaid
section SourceSeparateTriPart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {w m:Nat}
def awayRect (a c n w z:Nat) :=
  ∀ i<n,z < atRow (a+i) c∨atRow (a+i) c + w/2≤z
def Effect (M N:Mem) (sp a c n w:Nat) :=
  ∀ z,guard sp z→awayRect a c n w z→ rd N z=rd M z
structure Part (M N:Mem) (sp a c n w:Nat):Prop where
  keep:Effect M N sp a c n w
  eqn : ∀ i<n,∀ k<w,side N (a+i) c k =
    side M (a+i) c k + partialSum M N a c i k i
structure Lower (M N:Mem) (sp a c w:Nat):Prop where
  keep:Effect M N sp (a+w) c w w
  eqn : ∀ i<w,∀ k<w,side N (a+w+i) c k =
    side M (a+w+i) c k + partialSum M M a c (w+i) k w
theorem guard_mono (hz:guard sp z) (hle:sp≤t):guard t z:=by
  unfold guard at *;lia
theorem matrix_guard (sp:Nat) (hi:i<65536) (hk:k<65536) :
    guard sp (atRow i 0 + k/2):=by
  unfold guard atRow matrixBase;omega
theorem advanced.cells (h:advanced M N sp) (hi:i<65536) (hk:k<65536) :
    cell N i k=cell M i k:=by
  unfold cell lane
  rw [h _ (matrix_guard sp hi hk)]
theorem advanced.sides (h:advanced M N sp) (hi:i<65536) (hk:2*c+k<65536) :
    side N i c k=side M i c k:=by
  rw [side_cell,side_cell,h.cells hi hk]
theorem Effect.cells (h:Effect M N sp a c n w) (hi:i<65536) (hk:k<65536)
    (hc:2*c+w≤65536)
    (hh:i < a∨a+n≤ i∨k<2*c∨2*c+w≤k) :
    cell N i k=cell M i k:=by
  unfold cell lane
  rw [h _ (matrix_guard sp hi hk)]
  intro j hj
  unfold atRow
  rcases lt_trichotomy i (a+j) with h'|h'|h' <;> lia
theorem Effect.sides (h:Effect M N sp a c n w) (hi:i<65536) (hk:2*b+k<65536)
    (hc:2*c+w≤65536)
    (hh:i < a∨a+n≤ i∨2*b+k<2*c∨2*c+w≤2*b+k) :
    side N i b k=side M i b k:=by
  rw [side_cell,side_cell,h.cells hi hk hc hh]
theorem Effect.trans (h:Effect M N sp a c n w) (g:Effect N P sp a c n w) :
    Effect M P sp a c n w :=
  fun _ hz hu => (g _ hz hu).trans (h _ hz hu)
theorem Effect.weaken (h:Effect M N sp a c n w) (ha:r≤a) (hc:b≤c)
    (hn:a+n≤r+m) (hw:c+w/2≤b+d/2) :
    Effect M N sp r b m d:=by
  intro z hz hu
  apply h z hz
  intro i hi
  have hv:=hu (a+i-r) (by lia)
  rw [show r+(a+i-r)=a+i by lia] at hv
  unfold atRow at *
  lia
theorem below (hz:z<65536):beyond a c w z:=by
  intro i hi;left;unfold atRow matrixBase;lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriPart
section SourceSeparateTriReturned
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {w l:Nat}
theorem after_child (h:Pos M sp a c w p) (hr:Bounds r b w)
    (hg:Spawn M N sp a c w p r b) (hs:Solved N P (sp+8) r b w) :
    Pos P sp a c w (p+1)∧Part M P sp r b w w:=by
  have hl:=h.run.low
  have hh:=h.run.high
  have hp:=hs.pop
  have hm:=hr.left
  have hn:=hr.right
  have ht:Control.Run P sp :=
    ⟨hp.toConst,hp.on.trans (if_pos (by lia)),hp.active,hp.mode,
      by rw [hp.stack,show sp+8-8=sp by lia],hl,hh⟩
  refine ⟨⟨ht,instr_copy hg.parent (fun v hv hw => hs.keep v
    (by unfold guard;exact .inr (.inr (.inr (.inl ⟨Nat.le_trans hl hv,hw⟩)))) (below (Nat.lt_of_lt_of_le hw hh)))⟩,?_,?_⟩
  · exact fun z hz hu => (hs.keep z (guard_mono hz (Nat.le_add_right _ _)) hu).trans (hg.keep z hz)
  · intro i hi k hk
    rw [hs.eqn i hi k hk,hg.keep.sides (by lia) (by lia)]
    unfold partialSum
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have:=Finset.mem_range.mp hj
    rw [hg.keep.cells (by lia) (by lia)]
theorem after_product (h:Pos M sp a c w p) (he:a%2=0)
    (hl:a+2*w≤2*b) (hr:2*b+w≤65536)
    (hg:Laid M N sp a c w p b) (hs:Updated N P sp (a+w) (a/2) a b w) :
    Pos P sp a c w (p+1)∧Lower M P sp a b w:=by
  have hn:=h.run.low
  have hh:=h.run.high
  refine ⟨⟨hs.run,instr_copy hg.parent (fun v hv hw => hs.keep v
    (by unfold guard;lia) (below (Nat.lt_of_lt_of_le hw hh)))⟩,?_,?_⟩
  · exact fun z hz hu => (hs.keep z (guard_mono hz (by lia)) hu).trans (hg.keep z hz)
  · intro i hi k hk
    rw [hs.eqn i hi k hk,hg.keep.sides (by lia) (by lia)]
    unfold partialSum
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have:=Finset.mem_range.mp hj
    rw [hg.keep.sides (by lia) (by lia),hg.keep.sides (by lia) (by lia),
      side_cell M _ (a/2),show 2*(a/2)+j=a+j by lia,add_assoc]
def Course (I:Array Word) (l:Nat) :=
  ∀ {s:St} {sp a c:Nat},Control.Run s.M sp →
    Control.Instr s.M sp 1 a (2*c) (Cycles.width l) 0 0 0 0 →
    Bounds a c (Cycles.width l)→sp+8*l+8≤65536 →
    Solved s.M (turns I (Cycles.triangular l) s).M sp a c (Cycles.width l)
theorem child_step (h:Pos s.M sp a c w p) (hr:Bounds r b w)
    (hg:Spawn s.M (turn I s).M sp a c w p r b) (ih:Course I l)
    (hh:sp+8*(l+1)+8≤65536) (hw:w=Cycles.width l) :
    let N:=(turns I (Cycles.triangular l+1) s).M
    Pos N sp a c w (p+1)∧Part s.M N sp r b w w:=by
  subst w
  simp only [turns_succ]
  exact after_child h hr hg (ih (s:=turn I s) hg.run hg.child hr (by omega))
theorem product_step (h:Pos s.M sp a c w p) (he:a%2=0)
    (hl:a+2*w≤2*b) (hr:2*b+w≤65536)
    (hg:Laid s.M (turn I s).M sp a c w p b) (hn:l≤9) (hw:w=Cycles.width l) :
    let N:=(turns I (Cycles.matrix l+1) s).M
    Pos N sp a c w (p+1)∧Lower s.M N sp a b w:=by
  simp only [turns_succ]
  exact after_product h he hl hr hg
    (multiply (s:=turn I s) I hg.call hn hw (by lia) (by lia) le_rfl hr)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriReturned
section SourceSeparateTriHalf
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {w:Nat} {Q:Mem}
theorem vertical (h:Part M N sp a c w w)
    (g:Lower N P sp a c w) (b:Part P Q sp (a+w) c w w)
    (hl:a+2*w≤2*c) (hr:2*c+w≤65536) :
    Part M Q sp a c (2*w) w:=by
  have hb:=g.keep.trans b.keep
  have ha:=h.keep.weaken (m:=2*w) (d:=w) le_rfl le_rfl (by lia) le_rfl
  have hp:=ha.trans (g.keep.weaken (Nat.le_add_right _ _) le_rfl (by lia) le_rfl)
  refine ⟨ha.trans (hb.weaken (Nat.le_add_right _ _) le_rfl (by lia) le_rfl),?_⟩
  intro i hi k hk
  have hs (j:Nat) (hj:j<w):side Q (a+j) c k=side N (a+j) c k :=
    hb.sides (by lia) (by lia) hr (by lia)
  by_cases ht:i<w
  · rw [hs i ht,h.eqn i ht k hk]
    unfold partialSum
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have:=Finset.mem_range.mp hj
    rw [hs j (Nat.lt_trans this ht)]
  obtain ⟨v,hv,rfl⟩ : ∃ v,v<w∧i=w+v:=⟨i-w,by lia,by lia⟩
  have hq:side N (a+w+v) c k=side M (a+w+v) c k :=
    h.keep.sides (by lia) (by lia) hr (.inr (.inl (Nat.le_add_right _ _)))
  have h1:partialSum N N a c (w+v) k w=partialSum M Q a c (w+v) k w:=by
    unfold partialSum
    refine Finset.sum_congr rfl ?_
    intro j hj
    have:=Finset.mem_range.mp hj
    rw [hs j this,h.keep.cells (by lia) (by lia) hr (by lia)]
  have h2:partialSum M Q a c (w+v) k (w+v) =
      partialSum M Q a c (w+v) k w + partialSum P Q (a+w) c v k v:=by
    unfold partialSum
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have:=Finset.mem_range.mp hj
    rw [hp.cells (by lia) (by lia) hr (by lia)]
    simp only [Nat.add_assoc]
  rw [h2,show a+(w+v)=a+w+v by lia,b.eqn v hv k hk,g.eqn v hv k hk,hq,h1,add_assoc]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriHalf
section SourceSeparateTriHorizontal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {w:Nat}
theorem side_shift (M:Mem) (i c k:Nat) (he:w%2=0) :
    side M i c (w+k)=side M i (c+w/2) k:=by
  rw [side_cell,side_cell,show 2*c+(w+k)=2*(c+w/2)+k by lia]
theorem horizontal (h:Part M N sp a c (2*w) w)
    (g:Part N P sp a (c+w/2) (2*w) w)
    (hb:Bounds a c (2*w)) (he:w%2=0) :
    Part M P sp a c (2*w) (2*w):=by
  have hl:=hb.left
  have hr:=hb.right
  refine ⟨(h.keep.weaken le_rfl le_rfl le_rfl (by lia)).trans
    (g.keep.weaken le_rfl (Nat.le_add_right _ _) le_rfl (by lia)),?_⟩
  intro i hi k hk
  by_cases ht:k<w
  · have hs (j:Nat) (hj:j<2*w):side P (a+j) c k=side N (a+j) c k :=
      g.keep.sides (by lia) (by lia) (by lia) (by lia)
    rw [hs i hi,h.eqn i hi k ht]
    unfold partialSum
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have:=Finset.mem_range.mp hj
    rw [hs j (Nat.lt_trans this hi)]
  obtain ⟨v,hv,rfl⟩ : ∃ v,v<w∧k=w+v:=⟨k-w,by lia,by lia⟩
  have hs:side N (a+i) (c+w/2) v=side M (a+i) (c+w/2) v :=
    h.keep.sides (by lia) (by lia) (by lia) (by lia)
  rw [side_shift _ _ _ _ he,side_shift M _ _ _ he,g.eqn i hi v hv,hs]
  unfold partialSum
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  have:=Finset.mem_range.mp hj
  rw [side_shift _ _ _ _ he,h.keep.cells (by lia) (by lia) (by lia) (by lia)]
theorem finished (h:Part M N sp a c n n)
    (hp:Control.Popped P sp) (hf:Control.Frame N P):Solved M P sp a c n:=by
  refine ⟨hp,fun z hz hu => (hf _ (guard_stable hz)).trans (h.keep z hz hu),?_⟩
  intro i hi k hk
  rw [side_frame hf,h.eqn i hi k hk]
  unfold partialSum
  simp only [side_frame hf]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriHorizontal
section SourceSeparateTriStages
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {w l:Nat}
def spanCost (l:Nat):=(Cycles.triangular l+1)+(Cycles.matrix l+1)+(Cycles.triangular l+1)
theorem span_stage (I:Array Word) (h:Pos s.M sp a c w p)
    (ih:Course I l) (hn:l≤9) (hw:w=Cycles.width l)
    (hh:sp+8*(l+1)+8≤65536)
    (he:a%2=0) (hv:w%2=0)
    (hl:a+2*w≤2*b) (hr:2*b+w≤65536)
    (h1:Spawn s.M (turn I s).M sp a c w p a b)
    (h2 : ∀ {t:St},Pos t.M sp a c w (p+1)→Laid t.M (turn I t).M sp a c w (p+1) b)
    (h3 : ∀ {t:St},Pos t.M sp a c w (p+2)→Spawn t.M (turn I t).M sp a c w (p+2) (a+w) b) :
    let N:=(turns I (spanCost l) s).M
    Pos N sp a c w (p+3)∧Part s.M N sp a b (2*w) w:=by
  let t:=turns I (Cycles.triangular l+1) s
  let u:=turns I (Cycles.matrix l+1) t
  obtain ⟨ht,ht'⟩:=child_step h ⟨he,by lia,hr⟩ h1 ih hh hw
  obtain ⟨hu,hu'⟩:=product_step (s:=t) ht he hl hr (h2 (t:=t) ht) hn hw
  obtain ⟨hv,hv'⟩:=child_step (s:=u) hu ⟨by lia,by lia,hr⟩ (h3 (t:=u) hu) ih hh hw
  rw [spanCost,turns_add,turns_add I s]
  exact ⟨hv,vertical ht' hu' hv' hl hr⟩
theorem full_stage (I:Array Word) (h:Pos s.M sp a c w 0)
    (ih:Course I l) (hn:l≤9) (hw:w=Cycles.width l)
    (hh:sp+8*(l+1)+8≤65536) (hb:Bounds a c (2*w)) (hv:w%2=0) (hd:64≤w) :
    Solved s.M (turns I (Cycles.triangular (l+1)) s).M sp a c (2*w):=by
  have hs:sp+16≤65536:=by lia
  have hl:=hb.left
  have hr:=hb.right
  let t:=turns I (spanCost l) s
  let u:=turns I (spanCost l) t
  obtain ⟨ht,ht'⟩:=span_stage I h ih hn hw hh hb.even hv hl (by lia)
    (step0 I h hb hd hs) (fun g => one I g hb hd) (fun g => step2 I g hb hd hs)
  obtain ⟨hu,hu'⟩:=span_stage (s:=t) (b:=c+w/2) I ht ih hn hw hh hb.even hv (by lia) (by lia)
    (step3 I ht hb hd hs hv) (fun g => four I g hb hd hv) (fun g => step5 I g hb hd hs hv)
  have hc:Cycles.triangular (l+1)=spanCost l+spanCost l+1:=by
    rw [Cycles.triangular,spanCost];lia
  rw [hc,turns_add,turns_succ I _ 0,turns_zero,turns_add]
  obtain ⟨hp,hf⟩:=retired (s:=u) I hu hb hd
  exact finished (horizontal ht' hu' hb hv) hp hf
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriStages
section SourceSeparateTriangular
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {l:Nat}
theorem course (I:Array Word) (l:Nat) (hl:l≤9):Course I l:=by
  induction l with
  | zero =>
    intro s sp a c h hi hb hh
    exact leaf_run I h hi hb
  | succ l ih =>
    intro s sp a c h hi hb hh
    have hw:Cycles.width (l+1)=2*Cycles.width l:=by
      unfold Cycles.width;rw [pow_succ];lia
    have he:Cycles.width l % 2=0:=by unfold Cycles.width;lia
    have hv:64≤Cycles.width l:=by
      unfold Cycles.width
      have hpos:0 < 2^l:=by positivity
      lia
    rw [hw] at hi hb ⊢
    exact full_stage I ⟨h,hi⟩ (ih (by lia)) (by lia) rfl hh hb he hv
theorem triangular (I:Array Word) (h:Control.Run s.M sp)
    (hi:Control.Instr s.M sp 1 a (2*c) (Cycles.width l) 0 0 0 0)
    (hb:Bounds a c (Cycles.width l)) (hl:l≤9) (hh:sp+8*l+8≤65536) :
    Solved s.M (turns I (Cycles.triangular l) s).M sp a c (Cycles.width l) :=
  course I l hl h hi hb hh
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriangular
section SourceHybridDecoderContract
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
abbrev Before:=Nat→Nat→Mem→Prop
abbrev After:=Nat→Nat→Nat→Mem→Mem→Prop
def Quiet (sp:Nat) (M N:Mem) :=
  ∀ v,stable v→(v < sp∨65536≤v)→ rd N v=rd M v
structure First (Post:After) (sp a b:Nat) (M N:Mem):Prop where
  step : ∃ L,Quiet sp M L∧Post (sp+8) a b L N
structure Center (Post:After) (sp a b:Nat) (M Q:Mem):Prop where
  phase : ∃ N T U V u,First Post sp a b M N∧Quiet sp N T ∧
    Tri.Solved T U (sp+8) a ((a+b)/2) b∧Quiet sp U V ∧
    Rect.Batch V Q sp a u b (a+b) (68096-(a+b))
structure Scheme (E:Type) [Field E] [DecidableEq E] (Pre:Before) (Post:After):Prop where
  kept : ∀ {sp a n M N},Post sp a n M N →
    ∀ v,7000≤v→v < sp→ rd N v=rd M v
  leaf : ∀ {sp a M},7000≤sp→sp+8≤65536→a%64=0→a+64≤65536 →
    Pre a 64 M → ∃ G,Progress E a G∧G a M ∧ ∀ N,G (a+64) N→Post sp a 64 M N
  left : ∀ {sp a b M L},7000≤sp→sp+16≤65536→a%64=0→b%64=0→64≤b →
    a+2*b≤65536→Pre a (2*b) M→Quiet sp M L→Pre a b L
  right : ∀ {sp a b M Q R},7000≤sp→sp+16≤65536→a%64=0→b%64=0→64≤b →
    a+2*b≤65536→Pre a (2*b) M→Center Post sp a b M Q→Quiet sp Q R→Pre (a+b) b R
  compose : ∀ {sp a b M Q R S T},7000≤sp→sp+16≤65536→a%64=0→b%64=0→64≤b →
    a+2*b≤65536→Pre a (2*b) M→Center Post sp a b M Q→Quiet sp Q R →
    Post (sp+8) (a+b) b R S→Quiet sp S T→Post sp a (2*b) M T
def Course {E:Type} [Field E] [DecidableEq E] {Pre:Before} {Post:After}
    (_g:Scheme E Pre Post) (I:Array Word) (j:Nat) := ∀ {s:St} {sp a i u:Nat},
    Run s.M sp→Instr s.M sp 0 a u (Cycles.width j) 0 0 0 0 →
    a%64=0→a + Cycles.width j*(i+1)=65536 →
    sp+8*j+8≤65536→Pre a (Cycles.width j) s.M →
    ∃ ticks≤Rect.budget j i,Popped (turns I ticks s).M sp ∧
      Post sp a (Cycles.width j) s.M (turns I ticks s).M
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderContract
section SourceHybridDecoderLedger
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
abbrev TopMap:=Eliminate.Matrix H 65536 68090
abbrev Original:=Fin 68090
abbrev Location:=Fin 68096
abbrev Labels:=Equiv.Perm Location
abbrev Grid:=Nat→Nat→H
def initial (T:TopMap) (i j:Nat):H :=
  if hi:i<68090 then if hj:j<65536 then T (Pi.single ⟨j,hj⟩ 1) ⟨i,hi⟩ else 0 else 0
def choose (D:Grid) (j:Nat):Option Original :=
  mark (k:=0) (fun i => ⟨fun _ => D i.val j,0⟩)
def selected (D:Grid) (j k:Nat):H :=
  match choose D j with
  | none => if k=j then 1 else 0
  | some l => D l.val k
def residual (T:TopMap):Nat→Grid
  | 0 => initial T
  | c+1 =>
    let D:=residual T c
    fun i j => D i j + (selected D c c)⁻¹ * D i c * selected D c j
def choice (T:TopMap) (c:Nat):=choose (residual T c) c
def upper (T:TopMap) (c j:Nat):=selected (residual T c) c j
def lower (T:TopMap) (i c:Nat):=(upper T c c)⁻¹ * residual T c i c
def active (T:TopMap) (c k:Nat) (i:Original):Row H k :=
  ⟨fun j => residual T c i.val (c+j.val),0⟩
def skipped (T:TopMap):Nat→Nat
  | 0 => 0
  | c+1 => skipped T c + if choice T c=none then 1 else 0
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem step (T:TopMap) (c i k:Nat) :
    residual T (c+1) i k=residual T c i k + lower T i c * upper T c k:=by
  rw [residual];rfl
theorem choice_eq (T:TopMap) (c k:Nat):mark (active T c (k+1))=choice T c:=by
  rw [choice,choose,mark,mark]
  rfl
theorem selected_eq {u':Original} (h:choice T c=some u') (k:Nat) :
    upper T c k=residual T c u'.val k:=by
  unfold upper selected
  rw [← choice,h]
theorem fallback (h:choice T c=none) (k:Nat) :
    upper T c k=if k=c then 1 else 0:=by
  unfold upper selected
  rw [← choice,h]
theorem selected_nonzero {u':Original} (h:choice T c=some u') :
    residual T c u'.val c≠0:=by
  have he:mark (active T c (0+1))=some u':=(choice_eq ..).trans h
  exact mark_some he
theorem nonzero (T:TopMap) (c:Nat):upper T c c≠0:=by
  cases he:choice T c with
  | none => rw [fallback he,ite_eq_left rfl];exact one_ne_zero
  | some u => rw [selected_eq he];exact selected_nonzero he
theorem unused (T:TopMap) (c i j:Nat) (hi:68090≤ i):residual T c i j=0:=by
  induction c generalizing j with
  | zero => rw [residual,initial,dite_eq_right (by omega)]
  | succ c ih => rw [step,lower,ih,ih,mul_zero,zero_mul,zero_add]
theorem gone {u':Original} (h:choice T c=some u') (hc:c < d) (k:Nat) :
    residual T d u'.val k=0:=by
  change c+1≤d at hc
  induction d,hc using Nat.le_induction generalizing k with
  | base =>
    have hn:=nonzero T c
    rw [step,lower,← selected_eq h,← selected_eq h,inv_mul_cancel₀ hn,one_mul,
      CharTwo.add_self_eq_zero]
  | succ d _ ih => rw [step,lower,ih,ih,mul_zero,zero_mul,zero_add]
theorem lead_value (T:TopMap) (c k:Nat) (j:Fin (k+1)) :
    (leading (active T c (k+1))).a j=upper T c (c+j.val):=by
  unfold leading
  rw [choice_eq]
  cases he:choice T c with
  | some u => rw [selected_eq he];rfl
  | none =>
    rw [fallback he]
    cases j using Fin.cases with
    | zero => simp [Eliminate.free]
    | succ i => simp [Eliminate.free]
theorem next_active (T:TopMap) (c k:Nat) :
    rest (active T c (k+1))=active T (c+1) k:=by
  funext i
  unfold rest substitute
  have hz:(leading (active T c (k+1))).b=0:=by
    unfold leading;rw [choice_eq];cases choice T c <;> rfl
  simp only [hz,mul_zero,sub_zero,active]
  congr 1
  funext j
  change residual T c i.val (c+j.succ.val) -
    residual T c i.val c / (leading (active T c (k+1))).a 0 *
      (leading (active T c (k+1))).a j.succ=_
  rw [lead_value,lead_value,step,lower,show c+j.succ.val=c+1+j.val by simp;lia,
    CharTwo.sub_eq_add,div_eq_mul_inv,mul_comm (residual T c i.val c)]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedger
section SourceHybridDecoderLedgerBasis
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem zero_active (T:TopMap):active T 0 65536=homogeneous T:=by
  funext i
  change Row.mk _ _=Row.mk _ _
  congr 1
  funext j
  change residual T 0 i.val (0+j.val)=T (Pi.single j 1) i
  rw [zero_add,residual,initial,dite_eq_left i.isLt,dite_eq_left j.isLt]
theorem skipped_add (T:TopMap) (c k:Nat) :
    skipped T (c+k)=skipped T c + missed (active T c k):=by
  induction k generalizing c with
  | zero => rw [missed,add_zero,add_zero]
  | succ k ih =>
    rw [missed,choice_eq,next_active,show c+(k+1)=c+1+k by lia,ih,skipped,add_assoc]
def Narrow (T:TopMap):=65536≤(basisSet T).card+6
theorem quantity (h:Narrow T) (hc:c≤65536):skipped T c≤6:=by
  have ht:=failure_budget T 6 h
  rw [← zero_active] at ht
  have hw:=skipped_add T 0 65536
  rw [zero_add,skipped,zero_add] at hw
  have hx:=skipped_add T c (65536-c)
  rw [show c+(65536-c)=65536 by lia] at hx
  lia
theorem spare_count (h:Narrow T) (hc:c < 65536) (he:choice T c=none) :
    skipped T c < 6:=by
  have hv:=quantity h (show c+1≤65536 by lia)
  rw [skipped,ite_eq_left he] at hv
  lia
theorem active_pivots (T:TopMap) (c k:Nat) (i:Original) :
    i∈pivots (active T c k) ↔ ∃ j,c≤j∧j < c+k∧choice T j=some i:=by
  induction k generalizing c with
  | zero =>
    rw [pivots]
    exact ⟨by simp,fun ⟨j,hg,he,_⟩ => by omega⟩
  | succ k ih =>
    rw [pivots,Finset.mem_union]
    change (i∈(mark (active T c (k+1))).toFinset∨i∈pivots (rest _))↔_
    rw [choice_eq,next_active,ih,Option.mem_toFinset]
    constructor
    · rintro (g|⟨j,hj,he,ho⟩)
      · exact ⟨c,le_rfl,by omega,g⟩
      exact ⟨j,by omega,by omega,ho⟩
    rintro ⟨j,hj,he,ho⟩
    by_cases h:c=j
    · subst j;exact .inl ho
    exact .inr ⟨j,by omega,by omega,ho⟩
theorem basis_iff (T:TopMap) (i:Original) :
    i∈basisSet T ↔ ∃ j,j < 65536∧choice T j=some i:=by
  rw [basisSet,← zero_active,active_pivots]
  simp
theorem missing (T:TopMap) (c:Nat) :
    ((Finset.range c).filter (fun i => choice T i=none)).card=skipped T c:=by
  induction c with
  | zero => simp [skipped]
  | succ c ih =>
    rw [skipped,Finset.range_add_one,Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp),ih]
    rw [ih,add_zero]
theorem flight (T:TopMap) (i j a n:Nat) :
    residual T (a+n) i j=residual T a i j +
      ∑ u∈Finset.range n,lower T i (a+u) * upper T (a+u) j:=by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc,step,ih,Finset.sum_range_succ,add_assoc]
theorem finished_column (T:TopMap) (i j:Nat) (h:j < c) :
    residual T c i j=0:=by
  induction c generalizing j i with
  | zero => omega
  | succ c ih =>
    rw [step,lower]
    by_cases he:j=c
    · subst j
      rw [mul_comm (upper T c c)⁻¹,mul_assoc,inv_mul_cancel₀ (nonzero T c),mul_one,CharTwo.add_self_eq_zero]
    rw [ih i j (by omega)]
    have hu:upper T c j=0:=by
      cases h:choice T c with
      | none => rw [fallback h,ite_eq_right he]
      | some v =>
        rw [selected_eq h]
        exact ih _ _ (by omega)
    rw [hu,mul_zero,zero_add]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerBasis
section SourceHybridDecoderLedgerState
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
def id (M:Mem) (i:Nat):=(Scan.Index M i).toNat
abbrev val:=Adjoint.cell
def Picked (T:TopMap) (c u:Nat) :=
  choice T c=if h:u < 68090 then some ⟨u,h⟩ else none
structure State (T:TopMap) (M:Mem) (c:Nat):Prop where
  narrow:Narrow T
  bound : ∀ i,i < 68096→id M i < 68096
  inj : ∀ i j,i < 68096→j < 68096→id M i=id M j→i=j
  onto : ∀ u,u < 68096 → ∃ i,i < 68096∧id M i=u
  prev : ∀ i,i < c→Picked T i (id M i)
  count:rd M 6006=toWord (skipped T c)
def target (T:TopMap) (c i u k:Nat) :=
  if i < c∧i≤k then upper T i k else if k < c then lower T u k else residual T c u k
structure At (T:TopMap) (M:Mem) (c z:Nat):Prop extends State T M c where
  cell : ∀ i k,i < 68096→k < z→val M i k=target T c i (id M i) k
def before (T:TopMap):Before:=fun a n M => At T M a (a+n)
def outside (sp t:Nat):=Rect.remote sp t∧t≠6006 ∧
  (t < 9672065024∨9672065024+68096≤t)∧(t<9672196096∨9672196096+6≤t)
structure Tail (sp a z:Nat) (M N:Mem):Prop where
  keep : ∀ t,outside sp t→ rd N t=rd M t
  fixed : ∀ i,i<a→id N i=id M i
  columns : ∀ i j k,i<68096→j<68096→z≤k→k<65536 →
    id N i=id M j→val N i k=val M j k
def after (T:TopMap):After:=fun sp a n M N =>
  At T N (a+n) (a+n)∧Tail sp a (a+n) M N
theorem at_val (M:Mem) (i k:Nat) :
    Tri.cell M i k=embed (val M i k) :=
  (Adjoint.packed_eq M (matrixBase+32768*i) k).2
theorem at_pivot (M:Mem) (i k:Nat) :
    Pivot.value M i k=embed (val M i k) :=
  (Adjoint.packed_eq M (matrixBase+32768*i) k).2
theorem at_zero (M:Mem) (i k:Nat) :
    Scan.scalar M i k=0↔val M i k=0:=by
  unfold Scan.scalar
  rw [← eval32_eq_zero (Adjoint.packed_low M (matrixBase+32768*i) k)]
  change Pivot.value M i k=0↔_
  rw [at_pivot,map_eq_zero_iff _ embed.injective]
theorem id_word (M:Mem) (i:Nat):Scan.Index M i=toWord (id M i):=by
  unfold id;apply BitVec.eq_of_toNat_eq;rw [toNat_toWord (Scan.Index M i).isLt]
theorem Picked.none (h:Picked T c u) (hu:68090≤u):choice T c=none:=by
  rw [Picked,dite_eq_right (by omega)] at h;exact h
theorem Picked.some (h:Picked T c u) (hu:u < 68090):choice T c=some ⟨u,hu⟩:=by
  rw [Picked,dite_eq_left hu] at h;exact h
theorem Picked.row (h:Picked T c u) (k:Nat) (hk:c < k) :
    residual T c u k=upper T c k:=by
  by_cases hu:u < 68090
  · exact (selected_eq (h.some hu) k).symm
  rw [unused T c u k (by omega),fallback (h.none (by omega)),ite_eq_right (Nat.ne_of_gt hk)]
theorem Picked.zero (h:Picked T c u) (hd:c < d) (k:Nat) :
    residual T d u k=0:=by
  by_cases hu:u < 68090
  · exact gone (h.some hu) hd k
  exact unused T d u k (by omega)
theorem State.spares (h:State T M c) (hc:c < 65536) (hh:skipped T c < 6) :
    ∃ i,c≤ i∧i < 68096∧Spare.isSpare M i:=by
  by_contra hno
  let A:=(Finset.range c).filter (fun i => choice T i=none)
  have hl:Finset.Ico 68090 68096 ⊆ A.image (id M):=by
    intro q hq
    obtain ⟨hq,hq'⟩:=Finset.mem_Ico.mp hq
    obtain ⟨i,hi,he⟩:=h.onto _ hq'
    have hb:i < c:=by
      by_contra hlo
      apply hno
      refine ⟨i,by lia,hi,?_⟩
      unfold Spare.isSpare
      rw [id_word M i,he,toWord_lt_toWord (Nat.lt_trans hq' (by decide)) (by decide)]
      exact not_lt.mpr hq
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,
      (h.prev _ hb).none (by lia)⟩,he⟩
  have hs:=(Finset.card_le_card hl).trans Finset.card_image_le
  unfold A at hs
  rw [Nat.card_Ico,missing] at hs
  lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerState
section SourceHybridDecoderLedgerReady
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem waiting (hi:c≤ i) (hk:c≤k):target T c i u k=residual T c u k:=by
  unfold target;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
theorem top (hi:i < c) (hk:i≤k):target T c i u k=upper T i k :=
  ite_eq_left ⟨hi,hk⟩
theorem under (hk:k < i) (hc:k < c):target T c i u k=lower T u k:=by
  unfold target;rw [ite_eq_right (by omega),ite_eq_left hc]
theorem At.wait (h:At T M c z) (hi:c≤ i) (hu:i < 68096) (hk:c≤k)
    (hz:k < z):val M i k=residual T c (id M i) k:=by
  rw [h.cell _ _ hu hz,waiting hi hk]
theorem At.blank (h:At T M c z) (hi:c≤ i) (hu:i < 68096) (hj:68090≤ id M i)
    (hk:k < z):val M i k=0:=by
  by_cases hl:c≤k
  · rw [h.wait hi hu hl hk,unused T _ _ _ hj]
  rw [h.cell _ _ hu hk,under (by lia) (by lia),lower,unused T _ _ _ hj,mul_zero]
theorem At.reflects (h:At T M c z) (hz:c < z) (k:Nat) :
    Scan.Reflects M c (active T c (k+1)):=by
  refine ⟨?_,?_,?_⟩
  · intro i _ hi
    have hu:=h.bound i hi
    rw [id_word,Scan.NoneID,toWord_lt_toWord (Nat.lt_trans hu (by decide)) (by decide)]
    exact hu
  · intro i hi
    obtain ⟨hl,hu,hn⟩:=hi
    rw [ne_eq,at_zero,h.wait hl hu le_rfl hz] at hn
    have ht:id M i < 68090:=by
      by_contra hm
      exact hn (unused _ _ _ _ (by lia))
    exact ⟨⟨id M i,ht⟩,id_word _ _,hn⟩
  intro v hv
  change residual T c v.val c≠0 at hv
  obtain ⟨i,hi,he⟩:=h.onto v.val (by lia)
  have hl:c≤ i:=by
    by_contra ha
    rw [← he] at hv
    exact hv ((h.prev i (by lia)).zero (by lia) c)
  refine ⟨i,⟨hl,hi,?_⟩,by rw [id_word,he]⟩
  rw [ne_eq,at_zero,h.wait hl hi le_rfl hz,he]
  exact hv
theorem At.available (h:At T M c z) (hc:c < 65536) (k:Nat) :
    Pivot.Have M c (skipped T c) (active T c (k+1)):=by
  intro hm
  rw [choice_eq] at hm
  have hh:=spare_count h.narrow hc hm
  exact ⟨hh,Pivot.use_spare (h.toState.spares hc hh)⟩
theorem Quiet.label (h:Quiet sp M N) (i:Nat) :
    id N i=id M i:=by
  unfold id Scan.Index
  rw [h _ (by unfold stable Scan.idAddr;exact .inr (.inr (.inr (Bounds.step (by decide))))) (.inr (by unfold Scan.idAddr;exact Bounds.step (by decide)))]
theorem Quiet.entry (h:Quiet sp M N) (i k:Nat):val N i k=val M i k:=by
  unfold val Adjoint.cell Adjoint.packedRead lane
  rw [h _ (by unfold stable matrixBase;lia) (.inr (by unfold matrixBase;exact Bounds.offset (by decide)))]
theorem State.move (h:State T M c) (hf : ∀ i,id N i=id M i)
    (hc:rd N 6006=rd M 6006):State T N c:=by
  refine ⟨h.narrow,?_,?_,?_,?_,hc.trans h.count⟩
  · simpa only [hf] using (show ∀ i,i < 68096→id M i < 68096 from h.bound)
  · simp only [hf];exact h.inj
  · simp only [hf];exact h.onto
  simp only [hf];exact h.prev
theorem At.move (h:At T M c z) (hf:Quiet sp M N) (hl:7000≤sp) :
    At T N c z:=by
  refine ⟨h.toState.move hf.label (hf _ (by unfold stable;decide) (Or.inl (Bounds.below hl))),?_⟩
  intro i k hi hk
  rw [hf.entry,hf.label];exact h.cell _ _ hi hk
theorem Tail.refl (h:State T M c) (sp a z:Nat):Tail sp a z M M:=by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro i j k hi hj _ _ he
  rw [h.inj _ _ hi hj he]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerReady
section SourceHybridDecoderLedgerPlant
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem stable_pick (i:Nat) (hi:stable i):Pivot.stable i:=by
  unfold stable at hi
  unfold Pivot.stable Spare.out Spare.extra Scan.Safe Scan.Free
  omega
theorem stable_apply (i:Nat) (hi:stable i):Pivot.fixed i:=by
  unfold stable at hi
  unfold Pivot.fixed Pivot.Keep Swap.Safe Swap.untouched Swap.safe Swap.lowSafe Pivot.clean Pivot.openAfter
    Pivot.openCell Power.safe Pivot.guard Tiny.away Pivot.untouched
  split_ands <;> lia
theorem fixed_outside (t:Nat) (ht:outside sp t):stable t∧Pivot.elsewhere t:=by
  unfold outside Rect.remote Tri.guard at ht
  unfold stable Pivot.elsewhere Scan.idAddr
  constructor
  · exact Tri.guard_stable ht.1.1
  exact ⟨ht.1.2,ht.2.2.1⟩
theorem planted (h:Spare.Installed M P c j n) (hk:k/2=c/2) :
    val P j k=if k=c then 1 else 0:=by
  apply embed.injective
  rw [← at_pivot,Pivot.value,Scan.scalar,lane,hk]
  have he:rd P (matrixBase+32768*j+c/2)=Tiny.high c 1:=h.basic
  rw [he,Tiny.high,Tiny.shift]
  rcases (show (c%2=0∧k%2=0∧k=c)∨(c%2=1∧k%2=1∧k=c) ∨
       (c%2=0∧k%2=1∧k≠c)∨(c%2=1∧k%2=0∧k≠c) by omega) with
    ⟨hc,hl,rfl⟩|⟨hc,hl,rfl⟩|⟨hc,hl,hne⟩|⟨hc,hl,hne⟩
  · rw [hc,ite_eq_left rfl,map_one];exact Tiny.one32
  · rw [hc,ite_eq_left rfl,map_one];exact Tiny.one32
  · rw [hc,hl,ite_eq_right hne,map_zero];exact eval32_zero
  rw [hc,hl,ite_eq_right hne,map_zero];exact eval32_zero
theorem unaffected (h:Spare.Installed M P c j n) (hc:c < 65536) (hj:j < 68096)
    (hi:i < 68096) (hk:k < 65536) (hu:i≠j∨k/2≠c/2) :
    val P i k=val M i k:=by
  have he:matrixBase+32768*i+k/2≠Scan.cell j c:=by
    unfold Scan.cell;rcases hu with h|h
    · lia
    by_cases ha:i=j <;> lia
  unfold val Adjoint.cell Adjoint.packedRead lane
  rw [h.keep _ (by unfold matrixBase;exact Bounds.offset (by decide)) (by unfold matrixBase;lia)
    (by unfold matrixBase;lia) (by unfold matrixBase;lia)
    (by unfold matrixBase Spare.slot;lia) he]
structure Pick (T:TopMap) (M P:Mem) (c z j:Nat):Prop where
  keep : ∀ sp i,outside sp i→ rd P i=rd M i
  label : ∀ i,i<68096→id P i=id M i
  count:rd P 6006=toWord (skipped T (c+1))
  chosen:Picked T c (id M j)
  anchor : ∀ k,c≤k→k < z→val P j k=upper T c k
  rest : ∀ i k,i < 68096→k < 65536→(i≠j∨k≠c)→val P i k=val M i k
theorem equal_val (h:Pivot.Same M P) (i k:Nat):val P i k=val M i k:=by
  unfold val Adjoint.cell Adjoint.packedRead lane
  rw [h.high _ (by unfold matrixBase;exact Bounds.offset (by decide))]
theorem same_pick {q:Original} (h:At T M c z) (hm:choice T c=some q)
    (hj:c≤j) (hu:j < 68096) (hv:Scan.Index M j=toWord q.val)
    (hs:Pivot.Same M P):Pick T M P c z j:=by
  have he:id M j=q.val:=by unfold id;rw [hv,toNat_toWord (by lia)]
  refine ⟨fun _ i hi => hs _ (stable_pick _ (fixed_outside _ hi).1),?_,?_,?_,?_,
    fun i k _ _ _ => equal_val hs i k⟩
  · intro i _;unfold id;rw [hs.index]
  · rw [skipped,hm,ite_eq_right (by simp),add_zero,hs _
      (stable_pick _ (by unfold stable;decide)),h.count]
  · rw [Picked,he,dite_eq_left q.isLt,hm]
  intro k hk hz
  rw [equal_val hs,h.wait hj hu hk hz,he,selected_eq hm]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerPlant
section SourceHybridDecoderLedgerSpare
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem fill_pick (h:At T M c z) (hc:c<z) (hz:z≤65536) (he:z%2=0)
    (hm:choice T c=none) (hj:c≤j) (hu:j < 68096) (hv:Spare.isSpare M j)
    (hs:Pivot.Same M N) (hp:Spare.Installed N P c j (skipped T c)) :
    Pick T M P c z j:=by
  have ht:=h.bound j hu
  have hd:68090≤ id M j:=by
    unfold Spare.isSpare at hv
    rw [id_word,toWord_lt_toWord (Nat.lt_trans ht (by decide)) (by decide)] at hv
    lia
  have hn:=spare_count h.narrow (Nat.lt_of_lt_of_le hc hz) hm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro sp i hi
    have hh:=(fixed_outside _ hi).1
    have hw:i≠Spare.slot (skipped T c):=by
      have hg:=hi.2.2.2;unfold Spare.slot;lia
    have hb:i≠Scan.cell j c:=by
      have hg:=hi.1.2;unfold Scan.cell;lia
    refine (hp.keep i ?_ ?_ ?_ hi.2.1 hw hb).trans (hs i (stable_pick _ hh))
    all_goals unfold stable at hh;lia
  · intro i hi
    have hw:Scan.Index P i=Scan.Index N i:=by
      unfold Scan.Index
      apply hp.keep
      all_goals unfold Scan.idAddr;try unfold Spare.slot
      all_goals try unfold Scan.cell matrixBase
      all_goals omega
    rw [id,id,hw,hs.index]
  · rw [hp.added,skipped,ite_eq_left hm]
  · rw [Picked,dite_eq_right (by lia)];exact hm
  · intro k hk hq
    rw [fallback hm]
    by_cases hv:k/2=c/2
    · exact planted hp hv
    rw [unaffected hp (Nat.lt_of_lt_of_le hc hz) hu hu (Nat.lt_of_lt_of_le hq hz) (.inr hv),equal_val hs,h.blank hj hu hd hq,
      ite_eq_right (by lia)]
  intro i k hi hk ho
  by_cases hv:i≠j∨k/2≠c/2
  · rw [unaffected hp (Nat.lt_of_lt_of_le hc hz) hu hi hk hv,equal_val hs]
  push Not at hv
  rw [hv.1,planted hp hv.2,ite_eq_right (by lia),h.blank hj hu hd (by lia)]
theorem pick_of (h:At T M c z) (hc:c<z) (hz:z≤65536) (he:z%2=0)
    (hj:c≤j) (hu:j < 68096)
    (hp:Pivot.Pick M c (skipped T c) (active T c (k+1)) j n P) :
    Pick T M P c z j:=by
  unfold Pivot.Pick at hp
  rw [choice_eq] at hp
  cases hm:choice T c with
  | some i =>
    rw [hm] at hp
    exact same_pick h hm hj hu hp.2.2.1 hp.2.2.2
  | none =>
    rw [hm] at hp
    obtain ⟨x,hs,hi⟩:=hp.2.2.2
    exact fill_pick h hc hz he hm hj hu hp.2.1.2.2.1 hs hi
theorem after_label (h:Pivot.Applied P Q c j) (hf:Frame Q N)
    (hp:Pick T M P c z j) (hc:c < 65536) (hj:j < 68096)
    (hi:i < 68096):id N i=id M (Pivot.src c j i):=by
  have hg:Scan.Index N i=Scan.Index Q i:=hf.external _ (by unfold Scan.idAddr;exact Bounds.step (by decide))
  exact (congrArg BitVec.toNat (hg.trans (h.labels i))).trans
    (hp.label _ (Pivot.src_bound hc hj hi))
theorem swap_twice (c j i:Nat):Pivot.src c j (Pivot.src c j i)=i:=by
  unfold Pivot.src;split_ifs <;> lia
theorem after_state (h:Pivot.Applied P Q c j) (hf:Frame Q N)
    (hp:Pick T M P c z j) (hs:State T M c)
    (hc:c < 65536) (hl:c≤j) (hj:j < 68096):State T N (c+1):=by
  have hv {i:Nat} (hi:i < 68096):=after_label h hf hp hc hj hi
  have hb {i:Nat} (hi:i < 68096):=Pivot.src_bound hc hj hi
  refine ⟨hs.narrow,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hv hi];exact hs.bound _ (hb hi)
  · intro i k hi hk he
    rw [hv hi,hv hk] at he
    have ht:=hs.inj _ _ (hb hi) (hb hk) he
    rw [← swap_twice c j i,ht,swap_twice]
  · intro i hi
    obtain ⟨u,hu,he⟩:=hs.onto i hi
    exact ⟨Pivot.src c j u,hb hu,by rw [hv (hb hu),swap_twice,he]⟩
  · intro i hi
    rw [hv (i:=i) (by lia)]
    by_cases he:i=c
    · rw [he,Pivot.src,ite_eq_left rfl];exact hp.chosen
    rw [Pivot.src,ite_eq_right he,ite_eq_right (by lia)]
    exact hs.prev i (by lia)
  have hi:stable 6006 := .inl rfl
  exact (hf _ hi).trans ((h.frame _ (stable_apply _ hi)
    (by unfold Pivot.elsewhere Scan.idAddr matrixBase;decide)).trans hp.count)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerSpare
section SourceHybridDecoderLedgerShift
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
def formula (P:Mem) (c j i k:Nat) :=
  let w:=val P (Pivot.src c j i)
  let l:=(val P j c)⁻¹ * w c
  if i≤c then w k else if k=c then l
  else if c < k∧k≤c+Pivot.left c then w k + l * val P j k else w k
theorem after_raw (h:Pivot.Applied P Q c j) (hf:Frame Q N)
    (hi:i < 68096) (hk:k < 65536):val N i k=formula P c j i k:=by
  apply embed.injective
  have hg:val N i k=val Q i k:=by
    unfold val Adjoint.cell Adjoint.packedRead lane
    rw [hf.external _ (by unfold matrixBase;exact Bounds.offset (by decide))]
  rw [hg,← at_pivot,h.rows _ _ hi hk]
  simp only [Pivot.formula,formula,at_pivot]
  split_ifs <;> simp only [map_mul,map_add,map_inv₀]
theorem after_cell (h:Pivot.Applied P Q c j) (hf:Frame Q N)
    (hp:Pick T M P c z j) (hs:At T M c z)
    (hc:c < z) (hz:z≤65536) (hl:c≤j) (hj:j < 68096)
    (hcut:z=c + Pivot.left c + 1)
    (hi:i < 68096) (hk:k < z):val N i k=target T (c+1) i (id N i) k:=by
  rw [after_label h hf hp (Nat.lt_of_lt_of_le hc hz) hj hi,after_raw h hf hi (Nat.lt_of_lt_of_le hk hz),formula]
  by_cases he:i < c
  · simp only [ite_eq_left he.le,Pivot.src,ite_eq_right (show i≠c by exact Nat.ne_of_lt he),ite_eq_right (show i≠j by exact Nat.ne_of_lt (Nat.lt_of_lt_of_le he hl))]
    rw [hp.rest i k hi (Nat.lt_of_lt_of_le hk hz) (.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le he hl))),hs.cell _ _ hi hk]
    by_cases ha:i≤k
    · rw [top he ha,top (Nat.lt_of_lt_of_le he (Nat.le_add_right _ _)) ha]
    rw [under (by lia) (by lia),under (by lia) (by lia)]
  by_cases ht:i=c
  · subst i
    simp only [Pivot.src,ite_true,ite_eq_left le_rfl]
    by_cases ha:c≤k
    · rw [hp.anchor k ha hk,top (Nat.lt_succ_self _) ha]
    rw [hp.rest j k hj (Nat.lt_of_lt_of_le hk hz) (.inr (by lia)),hs.cell _ _ hj hk,
      under (by lia) (by lia),under (by lia) (by lia)]
  have hw:c≤Pivot.src c j i:=by unfold Pivot.src;split_ifs <;> lia
  have hv:Pivot.src c j i≠j:=by unfold Pivot.src;split_ifs <;> lia
  have hb:=Pivot.src_bound (by exact Nat.lt_of_lt_of_le hc hz:c<65536) hj hi
  simp only [ite_eq_right (show ¬i≤c by lia),hp.rest _ _ hb (by exact Nat.lt_of_lt_of_le hk hz:k<65536) (.inl hv),
    hp.rest _ _ hb (by exact Nat.lt_of_lt_of_le hc hz:c<65536) (.inl hv),hp.anchor c le_rfl hc,hs.wait hw hb le_rfl hc]
  rcases lt_trichotomy k c with hlt|rfl|hgt
  · rw [ite_eq_right (Nat.ne_of_lt hlt),ite_eq_right (by lia),hs.cell _ _ hb hk,
      under (Nat.lt_of_lt_of_le hlt hw) (by lia),under (by lia) (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))]
  · rw [ite_eq_left rfl,under (by lia) (Nat.lt_succ_self _)];rfl
  rw [ite_eq_right (Nat.ne_of_gt hgt),ite_eq_left (by lia),hs.wait hw hb (Nat.le_of_lt hgt) hk,
    hp.anchor k (Nat.le_of_lt hgt) hk,waiting (by lia) (by lia),step];rfl
theorem after_tail (h:Pivot.Applied P Q c j) (hf:Frame Q N)
    (hp:Pick T M P c z j) (hs:At T M c z)
    (hc:c < z) (hz:z≤65536) (hl:c≤j) (hj:j < 68096)
    (hcut:z=c + Pivot.left c + 1) (sp:Nat) :
    Tail sp c z M N:=by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨hg,hr⟩:=fixed_outside _ ht
    exact (hf _ hg).trans ((h.frame _ (stable_apply t hg) hr).trans (hp.keep _ _ ht))
  · intro i hi
    rw [after_label h hf hp (Nat.lt_of_lt_of_le hc hz) hj (by lia:i < 68096),Pivot.src,
      ite_eq_right (Nat.ne_of_lt hi),ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hl))]
  intro i l k hi hu hk hq he
  have hv:=Pivot.src_bound (by exact Nat.lt_of_lt_of_le hc hz:c < 65536) hj hi
  rw [after_label h hf hp (Nat.lt_of_lt_of_le hc hz) hj hi] at he
  have hw:=hs.inj _ _ hv hu he
  rw [after_raw h hf hi hq,formula]
  simp only [ite_eq_right (show k≠c by exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hc hk)),ite_eq_right (show ¬(c<k∧k≤c+Pivot.left c) by lia),
    hp.rest l k hu hq (.inr (Nat.ne_of_gt (Nat.lt_of_lt_of_le hc hk))),hw,ite_self]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerShift
section SourceHybridDecoderLedgerLeaf
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem Tail.trans (h:Tail sp a z M N) (g:Tail sp a z N P) (hn:State T N c)
    (hp:State T P d):Tail sp a z M P:=by
  refine ⟨fun t ht => (g.keep _ ht).trans (h.keep _ ht),
    fun i hi => (g.fixed i hi).trans (h.fixed i hi),?_⟩
  intro i j k hi hj hl hu he
  obtain ⟨v,hv,hv'⟩:=hn.onto _ (hp.bound i hi)
  exact (g.columns i v k hi hv hl hu hv'.symm).trans (h.columns v j k hv hj hl hu (hv'.trans he))
theorem Tail.weaken {p x:Nat} (h:Tail sp a z M N) (hp:p≤sp) (hx:x≤a) (hy:z≤y) :
    Tail p x y M N:=by
  refine ⟨?_,fun i hi => h.fixed _ (hi.trans_le hx),fun i j k hi hj hl => h.columns i j k hi hj (hy.trans hl)⟩
  intro t ht
  have hg:=ht.1.1
  exact h.keep _ ⟨⟨by unfold Tri.guard at hg ⊢;lia,ht.1.2⟩,ht.2⟩
theorem Quiet.tail (h:Quiet sp M N) (hs:State T M c) (a z:Nat) (hl:7000≤sp) (hu:sp≤65536) :
    Tail sp a z M N:=by
  refine ⟨?_,fun i _ => h.label i,?_⟩
  · intro t ht
    have hg:=ht.1.1
    exact h t (Tri.guard_stable hg) (by unfold Tri.guard at hg;omega)
  intro i j k hi hj _ _ he
  rw [h.label] at he
  rw [h.entry,hs.inj _ _ hi hj he]
def onPanel (T:TopMap) (sp a:Nat) (M:Mem) (c:Nat) (N:Mem) :=
  At T N c (a+64)∧Tail sp a (a+64) M N
theorem progression (sp a:Nat) (T:TopMap) (M:Mem) (hs:7000≤sp)
    (hh:sp≤65536) (ha:a%64=0) (hu:a+64≤65536) :
    Progress H a (onPanel T sp a M):=by
  constructor
  · intro c N P _ _ hv hf
    have hg:Quiet sp N P:=fun i hi _ => hf i hi
    have hn:=hv.1.move hg hs
    exact ⟨hn,hv.2.trans (hg.tail hv.1.toState _ _ hs hh) hv.1.toState hn.toState⟩
  intro c N hlow hhigh hv
  refine ⟨0,skipped T c,active T c (0+1),hv.1.reflects hhigh _,hv.1.count,hv.1.available (Nat.lt_of_lt_of_le hhigh hu) _,?_⟩
  intro P hp
  obtain ⟨j,e,W,V,hj,hj',_,hpick,happly,hend⟩:=hp.step
  have hcut:a+64=c + Pivot.left c + 1:=by unfold Pivot.left;lia
  have hx:=pick_of hv.1 hhigh hu (by lia) hj hj' hpick
  have hstate:=after_state happly hend hx hv.1.toState (Nat.lt_of_lt_of_le hhigh hu) hj hj'
  have ht:=after_tail happly hend hx hv.1 hhigh hu hj hj' hcut sp
  exact ⟨⟨hstate,fun _ _ hi hk => after_cell happly hend hx hv.1 hhigh hu hj hj' hcut hi hk⟩,
    hv.2.trans (ht.weaken le_rfl hlow le_rfl) hv.1.toState hstate⟩
theorem at_leaf (hs:7000≤sp) (hh:sp+8≤65536) (ha:a%64=0)
    (hu:a+64≤65536) (h:before T a 64 M) :
    ∃ G,Progress H a G∧G a M ∧ ∀ N,G (a+64) N→after T sp a 64 M N :=
  ⟨onPanel T sp a M,progression sp a T M hs (by lia) ha hu,
    ⟨h,Tail.refl (At.toState h) sp a (a+64)⟩,fun _ hn => hn⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerLeaf
section SourceHybridDecoderLedgerBlock
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
variable {w x:Nat}
structure Zone (M N:Mem) (sp x z r c:Nat):Prop where
  keep : ∀ t,Rect.remote sp t→ rd N t=rd M t
  same : ∀ i k,i < 68096→k < 65536 → ¬Rect.inside x z r c i k→val N i k=val M i k
theorem tri_zone (h:Tri.Solved M N (sp+8) a ((a+b)/2) b)
    (hu:a+2*b≤65536) (he:(a+b)%2=0) (hs:sp+16≤65536) :
    Zone M N sp a (a+b) b b:=by
  refine ⟨?_,?_⟩
  · intro t ht
    have hg:=ht.1
    apply h.keep
    · unfold Tri.guard at hg ⊢;lia
    exact Rect.upper (by lia) (by lia:a+b+b≤65536) ht.2
  intro i k hi hk ho
  unfold val Adjoint.cell Adjoint.packedRead lane
  have hv:Tri.guard (sp+8) (matrixBase+32768*i+k/2):=by unfold Tri.guard matrixBase;lia
  have hw:=Rect.unaffected hi hk (by lia:a+b≤68096) (by lia:a+b+b≤65536) he ho
  rw [h.keep _ hv hw]
theorem grid_zone (h:Rect.Block M N sp x y z r d c):Zone M N sp x z r c:=by
  refine ⟨h.keep,?_⟩
  intro i k hi hk ho
  apply embed.injective
  rw [← at_val,← at_val,h.same _ _ hi hk ho]
theorem Zone.label (h:Zone M N sp x z r c) (hi:i < 68096) :
    id N i=id M i:=by
  unfold id Scan.Index
  rw [h.keep _ (by unfold Rect.remote Tri.guard Scan.idAddr matrixBase;omega)]
theorem Zone.move (h:Zone M N sp x z r c) (hu:z≤65536)
    (hs:At T M z z):At T N z z:=by
  have ht:State T N z:=by
    refine ⟨hs.narrow,?_,?_,?_,?_,(h.keep _ (by unfold Rect.remote Tri.guard matrixBase;exact ⟨.inl (by decide),by decide⟩)).trans hs.count⟩
    · intro i hi;rw [h.label hi];exact hs.bound i hi
    · intro i j hi hj he;rw [h.label hi,h.label hj] at he;exact hs.inj _ _ hi hj he
    · intro u hu;obtain ⟨i,hi,he⟩:=hs.onto _ hu;exact ⟨i,hi,(h.label hi).trans he⟩
    · intro i hi;rw [h.label (by lia:i < 68096)];exact hs.prev _ hi
  refine ⟨ht,?_⟩
  intro i k hi hk
  rw [h.same _ _ hi (Nat.lt_of_lt_of_le hk hu) (by unfold Rect.inside;lia),h.label hi];exact hs.cell _ _ hi hk
theorem Zone.tail (h:Zone M N sp x z r c) (hs:State T M n) (ha:a≤68096)
    (hv:z+c≤w):Tail sp a w M N:=by
  refine ⟨fun t ht => h.keep _ ht.1,fun i hi => h.label (Nat.lt_of_lt_of_le hi ha),?_⟩
  intro i j k hi hj hl hu he
  rw [h.label hi] at he
  rw [h.same _ _ hi hu (by unfold Rect.inside;omega),hs.inj _ _ hi hj he]
theorem label_ge (h:State T M n) (ho:Tail sp a z M N) (hi:a≤ i)
    (hj:i < 68096) (hn:State T N c) :
    ∃ v,a≤v∧v < 68096∧id N i=id M v:=by
  obtain ⟨v,hv,he⟩:=h.onto _ (hn.bound _ hj)
  refine ⟨v,?_,hv,he.symm⟩
  by_contra hlo
  have hz:=(ho.fixed v (by lia)).trans he
  have ht:=hn.inj _ _ hv hj hz
  lia
structure Split (T:TopMap) (M:Mem) (a b d:Nat):Prop where
  past:At T M (a+b) (a+b)
  high : ∀ i k,i<d→a+b≤k→k<a+2*b→val M i k=upper T i k
  low : ∀ i k,d≤ i→i<68096→a+b≤k→k<a+2*b→val M i k=residual T a (id M i) k
theorem Split.move (h:Split T M a b d) (hf:Quiet sp M N) (hl:7000≤sp) :
    Split T N a b d:=by
  refine ⟨h.past.move hf hl,?_,?_⟩
  · intro i k hi hk hu;rw [hf.entry];exact h.high _ _ hi hk hu
  intro i k hi hj hk hu;rw [hf.entry,hf.label];exact h.low _ _ hi hj hk hu
theorem partition (h:At T M a (a+2*b)) (hn:At T N (a+b) (a+b))
    (ho:Tail sp a (a+b) M N) (hu:a+2*b≤65536) :
    Split T N a b a:=by
  refine ⟨hn,?_,?_⟩
  · intro i k hi hk hv
    rw [ho.columns _ _ _ (by lia:i < 68096) (by lia) hk (Nat.lt_of_lt_of_le hv hu) (ho.fixed _ hi),
      h.cell _ _ (by lia) hv,top hi (by lia)]
  intro i k hi hj hk hv
  obtain ⟨v,hl,hv',he⟩:=label_ge h.toState ho hi hj hn.toState
  rw [ho.columns _ _ _ hj hv' hk (Nat.lt_of_lt_of_le hv hu) he,h.wait hl hv' (by lia) hv,he]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerBlock
section SourceHybridDecoderLedgerTri
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem below (h:At T M c z) (hi:i < 68096) (hj:j < i) (hc:j<c) (hz:j<z) :
    val M i j=lower T (id M i) j:=by
  rw [h.cell _ _ hi hz,under hj hc]
theorem solved_entry (h:Tri.Solved M N (sp+8) a ((a+b)/2) b)
    (he:(a+b)%2=0) (hi:i < b) (hk:a+b≤k) (hu:k<a+2*b) :
    val N (a+i) k=val M (a+i) k +
      ∑ l∈Finset.range i,val M (a+i) (a+l) * val N (a+l) k:=by
  have hg:=h.eqn i hi (k-(a+b)) (by omega)
  simp only [Tri.partialSum,Tri.side_cell,show 2*((a+b)/2)+(k-(a+b))=k by omega,
    at_val] at hg
  apply embed.injective
  simp only [map_add,map_sum,map_mul]
  exact hg
theorem row_formula (h:Split T M a b a) (ht:Tri.Solved M N (sp+8) a ((a+b)/2) b)
    (he:(a+b)%2=0) (hf:a+2*b≤65536)
    (i:Nat) (hi:i < b) (hk:a+b≤k) (hu:k<a+2*b) :
    val N (a+i) k=upper T (a+i) k:=by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [solved_entry ht he hi hk hu,h.low _ _ (Nat.le_add_right _ _) (by lia) hk hu]
    have hp:=h.past.prev (a+i) (by lia)
    rw [← hp.row k (by lia),flight]
    apply congrArg (residual T a (id M (a+i)) k + ·)
    apply Finset.sum_congr rfl
    intro l hl
    have hq:=Finset.mem_range.mp hl
    rw [ih _ hq (Nat.lt_trans hq hi),below h.past (by lia) (by lia) (by lia) (by lia)]
theorem solved (h:Split T M a b a) (ht:Tri.Solved M N (sp+8) a ((a+b)/2) b)
    (he:(a+b)%2=0) (hf:a+2*b≤65536) (hs:sp+16≤65536) :
    Split T N a b (a+b):=by
  have hz:=tri_zone ht hf he hs
  refine ⟨hz.move (by lia) h.past,?_,?_⟩
  · intro i k hi hk hu
    by_cases hl:i<a
    · rw [hz.same _ _ (by lia) (Nat.lt_of_lt_of_le hu hf) (by unfold Rect.inside;lia)]
      exact h.high _ _ hl hk hu
    have hw:=row_formula h ht he hf (i-a) (by lia) hk hu
    rwa [show a+(i-a)=i by lia] at hw
  intro i k hi hj hk hu
  rw [hz.same _ _ hj (Nat.lt_of_lt_of_le hu hf) (by unfold Rect.inside;lia),hz.label hj]
  exact h.low _ _ (by lia) hj hk hu
theorem block_entry (h:Rect.Block M N sp (a+b) a (a+b) (68096-(a+b)) b b)
    (hi:a+b≤ i) (hj:i<68096) (hk:a+b≤k) (hu:k<a+2*b) :
    val N i k=val M i k + ∑ l∈Finset.range b,val M i (a+l) * val M (a+l) k:=by
  have he:=h.eqn i k (by unfold Rect.inside;omega)
  apply embed.injective
  simp only [map_add,map_sum,map_mul]
  simp only [Rect.total,at_val] at he
  exact he
theorem merged (h:Split T M a b (a+b)) (hf:a+2*b≤65536)
    (ht:Rect.Batch M N sp a u b (a+b) (68096-(a+b))) :
    At T N (a+b) (a+2*b):=by
  have hz:=grid_zone ht.board
  have hn:=hz.move (by lia) h.past
  refine ⟨hn.toState,?_⟩
  intro i k hi hk
  by_cases hl:k < a+b
  · exact hn.cell i k hi hl
  by_cases hj:i < a+b
  · rw [hz.same _ _ hi (Nat.lt_of_lt_of_le hk hf) (by unfold Rect.inside;lia),top hj (by lia)]
    exact h.high _ _ hj (by lia) hk
  rw [waiting (by lia) (by lia),hz.label hi,block_entry ht.board (by lia) hi (by lia) hk,
    h.low _ _ (by lia) hi (by lia) hk,flight]
  apply congrArg (residual T a (id M i) k + ·)
  apply Finset.sum_congr rfl
  intro l ll
  have hw:=Finset.mem_range.mp ll
  rw [below h.past hi (by lia) (by lia) (by lia),h.high _ _ (by lia) (by lia) hk]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerTri
section SourceSeparateTriZ64
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {x y:Nat}
def bump5:Op := .seq (.block [.op .add 6027 6010 5205]) (.store 6027 6015)
theorem bump5_raw (I:Array Word) (hr:Control.Run s.M sp) :
    let t:=semXIR I bump5.ir s
    Control.Run t.M sp∧rd t.M (sp+5)=rd s.M 6015 ∧
      ∀ v,256≤v→v≠6027→v≠sp+5→ rd t.M v=rd s.M v:=by
  let u:=semXIR I (.blk [.op .add 6027 6010 5205]) s
  have hu:Tiny.Ready u.M:=by
    unfold u;rw [semXIR];exact hr.ready.block (by simp +decide [Prim.dst,Tiny.frozen])
  have hh:=hr.ready.size
  have hw:rd u.M 6027=toWord (sp+5):=by
    have he:rd u.M 6027=rd s.M 6010+rd s.M 5205:=rd_set_self (Bounds.below hh)
    rw [he,hr.stack,hr.ready.five];exact toWord_add _ 5
  have hv:=Writer.write_ok (s:=u) (p:=sp+5) (v:=6015) I
    ⟨hu.inv,by have:=hu.size;exact Nat.le_trans (by decide) this,hu.one,hw,by have:=hr.low;exact Nat.le_trans (by decide) (Bounds.step this)⟩
    (by unfold Writer.Sender;decide) (by have:=hr.high;lia)
  have he:semXIR I bump5.ir s=Writer.write I u 6015:=by rw [bump5,Op.ir,semXIR_seq];rfl
  rw [he]
  have hf (v:Nat) (hl:256≤v) (h₁:v≠6027) (h₂:v≠sp+5) :
      rd (Writer.write I u 6015).M v=rd s.M v:=(hv.keep v (Bounds.above hl) h₂).trans (rd_set_ne h₁.symm)
  have hl:=hr.low
  have hn:=hr.ready.move hv.ptr.inv (hv.size.trans (size_sem I _ _))
    (fun v hv => by unfold Tiny.frozen at hv;exact hf _ (by lia) (by lia) (by lia))
  exact ⟨run_copy hr hn (fun v h => by
    unfold fixed Control.protectedReg at h;exact hf _ (by lia) (by lia) (by lia)),
    hv.value.trans (rd_set_ne (by decide:6027≠6015)),hf⟩
theorem z64_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 0 a b n 2 x y z) (hl:Control.Loaded s.M 0 a b n 2 x y z) :
    let N:=(decS 200 (semXIR I Solve.z64.ir s)).M
    Control.Run N sp∧Control.Instr N sp 0 a b n 3 (a+n/2) y z ∧
      ∀ v,Control.stable v→(v<sp∨sp+8≤v)→ rd N v=rd s.M v:=by
  let t:=semXIR I mark.ir s
  let u:=semXIR I bump5.ir t
  have hm:=mark_ok I h hl.phase
  obtain ⟨hu,hv,hf⟩:=bump5_raw (s:=t) I hm.run
  have hw:=h.low
  have he (v:Nat) (hz:sp≤v) (hh:v≠sp+5):rd (decS 200 u).M v=rd t.M v :=
    (rd_decS (by lia) _).trans (hf v (by lia) (by lia) hh)
  have hp:=hm.parent hs
  dsimp only
  rw [show Solve.z64=Op.seq mark bump5 from rfl,Op.ir,semXIR_seq]
  refine ⟨run_dec hu,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact (he _ (Nat.le_refl _) (by lia)).trans hp.kind
  · exact (he _ (Nat.le_add_right _ _) (by lia)).trans hp.start
  · exact (he _ (Nat.le_add_right _ _) (by lia)).trans hp.target
  · exact (he _ (Nat.le_add_right _ _) (by lia)).trans hp.width
  · exact (he _ (Nat.le_add_right _ _) (by lia)).trans hp.phase
  · exact (rd_decS (Bounds.apart (Bounds.step hw)) u).trans (hv.trans ((hm.keep _ (by unfold saved;decide)
      (Bounds.apart (Bounds.step hw))).trans hl.south))
  · exact (he _ (Nat.le_add_right _ _) (by lia)).trans hp.iy
  · exact (he _ (Nat.le_add_right _ _) (by lia)).trans hp.iz
  intro v hv hx
  unfold Control.stable at hv
  exact (rd_decS (by lia) u).trans ((hf v (by lia) (by lia) (by lia)).trans
    (hm.keep _ (by unfold saved;lia) (by lia)))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriZ64
section SourceSeparateLUJump
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny Work
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u x y a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns Scan.turns
structure Point (M:Mem) (sp a u b p x:Nat):Prop where
  run:Run M sp
  instr:Instr M sp 0 a u (2*b) p x 0 0
theorem jump (I:Array Word) (h:Point s.M sp a u b p x)
    (g:Rect.Layout a b j) (hp:p≤6) {q:Op} (hr:Tri.Route p Solve.z76 q) :
    ∃ t:St,Run t.M sp∧Instr t.M sp 0 a u (2*b) p x 0 0 ∧
      Loaded t.M 0 a u (2*b) p x 0 0∧Frame s.M t.M ∧
      turn I s=decS 200 (semXIR I q.ir t):=by
  have hx:=g.full
  have hw:=g.large
  obtain ⟨v,hu,hl,hf,he⟩:=lu_large I h.run h.instr (by lia) (by lia)
  obtain ⟨t,ht,hl',hf',he'⟩:=Tri.route_ok I hu hl hp hr
  have hg:=hf.trans hf'
  exact ⟨t,ht,h.instr.copy hg h.run.low,hl',hg,by rw [turn,he,he']⟩
theorem push (I:Array Word) (h:Point s.M sp a u b p x)
    (g:Rect.Layout a b j) (hp:p≤6) (hh:sp+16≤65536)
    {q:Op} (hr:Tri.Route p Solve.z76 q)
    (body : ∀ {v:St},Run v.M sp→Instr v.M sp 0 a u (2*b) p x 0 0 →
      Loaded v.M 0 a u (2*b) p x 0 0→sp+16≤65536 →
      Tri.Pushed v.M (decS 200 (semXIR I q.ir v)).M sp 0 a u (2*b) p x 0 0 k i z)
    (hei:i=r) (hez:z=c) :
    Tri.Pushed s.M (turn I s).M sp 0 a u (2*b) p x 0 0 k r c:=by
  obtain ⟨t,ht,hi,hl,hf,he⟩:=jump I h g hp hr
  have hs:=body ht hi hl hh
  rw [hei,hez] at hs
  rw [he]
  exact ⟨hs.run,hs.parent,hs.child,fun z hz hu => (hs.frame z hz hu).trans (hf _ hz)⟩
theorem start (I:Array Word) (h:Point s.M sp a u b 0 0)
    (g:Rect.Layout a b j) (hh:sp+16≤65536) :
    Tri.Pushed s.M (turn I s).M sp 0 a u (2*b) 0 0 0 0 0 a 0 :=
  push I h g (by decide) hh Tri.route76_0 (fun h => Tri.z62_ok I h) rfl rfl
theorem solve (I:Array Word) (h:Point s.M sp a u b 1 0)
    (g:Rect.Layout a b j) (hh:sp+16≤65536) :
    Tri.Pushed s.M (turn I s).M sp 0 a u (2*b) 1 0 0 0 1 a (a+b) :=
  push I h g (by decide) hh Tri.route76_1 (fun h => Tri.z63_ok I h) rfl (by omega)
theorem finish (I:Array Word) (h:Point s.M sp a u b 4 68096)
    (g:Rect.Layout a b j) (hh:sp+16≤65536) :
    Tri.Pushed s.M (turn I s).M sp 0 a u (2*b) 4 68096 0 0 0 (a+b) 0 :=
  push I h g (by decide) hh Tri.route76_4 (fun h => Tri.z71_ok I h) (by omega) rfl
theorem advance (I:Array Word) (h:Point s.M sp a u b 2 0) (g:Rect.Layout a b j) :
    Point (turn I s).M sp a u b 3 (a+b) ∧
    ∀ z,stable z→(z<sp∨sp+8≤z)→ rd (turn I s).M z=rd s.M z:=by
  obtain ⟨t,ht,hi,hl,hf,he⟩:=jump I h g (by decide) Tri.route76_2
  obtain ⟨hu,hv,hg⟩:=Tri.z64_ok I ht hi hl
  rw [show 2*b/2=b by lia] at hv
  rw [he]
  exact ⟨⟨hu,hv⟩,fun z hz hx => (hg z hz hx).trans (hf _ hz)⟩
theorem retire (I:Array Word) (h:Point s.M sp a u b 5 68096) (g:Rect.Layout a b j) :
    Popped (turn I s).M sp∧Frame s.M (turn I s).M:=by
  obtain ⟨t,ht,hi,hl,hf,he⟩:=jump I h g (by decide) Tri.route76_5
  obtain ⟨hp,hg⟩:=pop I ht
  rw [he]
  exact ⟨Tri.dec_pop hp,fun z hz =>
    (rd_decS (by unfold stable at hz;lia) _).trans ((hf.trans hg) z hz)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceSeparateLUJump
section SourceSeparateLUHelp
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny Work
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u x y a b r c z:Nat} {I:Array Word}
theorem turns_eq (I:Array Word) (n:Nat) (s:St):Scan.turns I n s=turns I n s:=rfl
attribute [local irreducible] semXIR turn turns
variable {E:Type} [Field E] [DecidableEq E] {Pre:Before} {Post:After}
variable {g:Scheme E Pre Post} {Q:Mem} {l:Nat}
open Cycles
theorem quiet_frame (h:Frame M N):Quiet sp M N :=
  fun v hv _ => h v hv
theorem quiet_move (hh:sp+p≤65536)
    (h : ∀ i,stable i→(i<sp∨sp+p≤ i)→ rd N i=rd M i):Quiet sp M N :=
  fun v hv hx => h v hv (by lia)
theorem back (h:Run M sp) (hp:Popped P (sp+8))
    (hi:Instr N sp 0 a u (2*b) p x 0 0)
    (hf : ∀ v,7000≤v→v<sp+8→ rd P v=rd N v):Point P sp a u b p x:=by
  have hl:=h.low
  exact ⟨⟨hp.toConst,hp.on.trans (ite_eq_left (by lia)),hp.active,hp.mode,
    by rw [hp.stack,show sp+8-8=sp by lia],hl,h.high⟩,
    Tri.instr_copy hi (fun v hv => hf v (Nat.le_trans hl hv))⟩
theorem root_call (h:Point s.M sp a u b 1 0) (d:Rect.Layout a b j)
    (hh:sp+8*(j+1)+8≤65536) (I:Array Word) :
    let N:=(turns I (triangular j+1) s).M
    Point N sp a u b 2 0 ∧ ∃ T,Quiet sp s.M T ∧
      Tri.Solved T N (sp+8) a ((a+b)/2) b:=by
  have hv:=d.full
  have hw:=d.even
  have he:=d.columns
  have hs:=solve I h d (by lia)
  have hc:=hs.child
  rw [show 2*b/2=b by lia,show a+b=2*((a+b)/2) by lia] at hc
  have ht:Tri.Solved (turn I s).M (turns I (triangular j) (turn I s)).M
      (sp+8) a ((a+b)/2) b:=by
    have hb:Tri.Bounds a ((a+b)/2) b:=⟨he,by lia,by lia⟩
    rw [d.dim] at hc hb ⊢
    exact Tri.triangular (s:=turn I s) I hs.run hc hb d.level (by lia)
  rw [turns_succ]
  exact ⟨back h.run ht.pop hs.parent (fun i hi hj =>
      ht.keep i (by unfold Tri.guard;exact .inr (.inr (.inr (.inl ⟨hi,hj⟩)))) (Tri.below (by lia))),_,
    quiet_move (by lia) hs.frame,ht⟩
theorem band_call (h:Point s.M sp a u b 2 0) (d:Rect.Layout a b j)
    (ha:a+2*b*(i+1)=65536) (I:Array Word) :
    let N:=(turns I (Rect.expense b j i+1) s).M
    Point N sp a u b 4 68096 ∧ ∃ T,Quiet sp s.M T ∧
      Rect.Batch T N sp a u b (a+b) (68096-(a+b)):=by
  obtain ⟨ht,hf⟩:=advance I h d
  have hv:=Rect.complete (s:=turn I s) I ht.run d ht.instr ha
  rw [turns_eq] at hv
  rw [turns_succ]
  exact ⟨⟨hv.run,Rect.end_phase d hv⟩,_,quiet_move h.run.high hf,hv⟩
theorem split_mark (a b i:Nat) (ha:a+2*b*(i+1)=65536) :
    a+b*(2*i+1+1)=65536∧a+b+b*(2*i+1)=65536:=by
  constructor
  · rw [← ha];ring
  · rw [← ha];ring
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceSeparateLUHelp
section SourceSeparateLUCall
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny Work
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u x y a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {E:Type} [Field E] [DecidableEq E] {Pre:Before} {Post:After}
variable {g:Scheme E Pre Post} {Q:Mem} {l:Nat}
open Cycles
theorem left_call (h:Point s.M sp a u b 0 0) (d:Rect.Layout a b j)
    (ha:a+2*b*(i+1)=65536) (hh:sp+8*(j+1)+8≤65536)
    (hi:a%64=0) (hg:Pre a (2*b) s.M) (ih:Course g I j) :
    ∃ m≤Rect.budget j (2*i+1)+1,Point (turns I m s).M sp a u b 1 0 ∧
      First Post sp a b s.M (turns I m s).M:=by
  have hw:b%64=0:=by rw [d.dim,width];lia
  have hu:sp+16≤65536:=by lia
  have hs:=start I h d hu
  have hq:=quiet_move hu hs.frame
  have hp:=g.left h.run.low hu hi hw d.large d.full hg hq
  have hr:=hs.child
  have hm:=(split_mark _ _ _ ha).1
  rw [show 2*b/2=b by lia] at hr
  rw [d.dim] at hp hr hm
  obtain ⟨m,hn,ht,hv⟩:=ih (s:=turn I s) hs.run hr hi hm (by lia) hp
  rw [← d.dim] at hv
  refine ⟨m+1,by lia,?_⟩
  rw [turns_succ]
  exact ⟨back h.run ht hs.parent (g.kept hv),⟨_,hq,hv⟩⟩
theorem right_call (h:Point s.M sp a u b 4 68096) (d:Rect.Layout a b j)
    (ha:a+2*b*(i+1)=65536) (hh:sp+8*(j+1)+8≤65536)
    (hi:a%64=0) (hg:Pre a (2*b) M) (ih:Course g I j)
    (hm:Center Post sp a b M s.M) :
    ∃ m≤Rect.budget j (2*i)+2,Popped (turns I m s).M sp ∧
      Post sp a (2*b) M (turns I m s).M:=by
  have hw:b%64=0:=by rw [d.dim,width];lia
  have hu:sp+16≤65536:=by lia
  have hs:=finish I h d hu
  have hq:=quiet_move hu hs.frame
  have hp:=g.right h.run.low hu hi hw d.large d.full hg hm hq
  have hr:=hs.child
  have hn:=(split_mark _ _ _ ha).2
  rw [show 2*b/2=b by lia] at hr
  rw [d.dim] at hp hr hn
  have hv:(a+b)%64=0:=by lia
  rw [d.dim] at hv
  obtain ⟨m,hn',ht,hv'⟩:=ih (s:=turn I s) hs.run hr hv hn (by lia) hp
  rw [← d.dim] at hv'
  obtain ⟨hpop,hf⟩:=retire (s:=turns I m (turn I s)) I
    (back h.run ht hs.parent (g.kept hv')) d
  refine ⟨m+1+1,by lia,?_⟩
  rw [turns_add I _ _ 1,turns_succ I _ 0,turns_zero,turns_succ]
  exact ⟨hpop,g.compose h.run.low hu hi hw d.large d.full hg hm hq hv' (quiet_frame hf)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceSeparateLUCall
section SourceSeparateLUCourse
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny Work
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u x y a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {E:Type} [Field E] [DecidableEq E] {Pre:Before} {Post:After}
variable {g:Scheme E Pre Post} {Q:Mem} {l:Nat}
open Cycles
theorem branch (h:Point s.M sp a u b 0 0) (d:Rect.Layout a b j)
    (ha:a+2*b*(i+1)=65536) (hh:sp+8*(j+1)+8≤65536)
    (hi:a%64=0) (hg:Pre a (2*b) s.M) (ih:Course g I j) :
    ∃ m≤Rect.budget (j+1) i,Popped (turns I m s).M sp ∧
      Post sp a (2*b) s.M (turns I m s).M:=by
  obtain ⟨m,hm,ht,hf⟩:=left_call (g:=g) (s:=s) h d ha hh hi hg ih
  let t:=turns I m s
  let v:=turns I (triangular j+1) t
  let w:=turns I (Rect.expense b j i+1) v
  obtain ⟨hv,T,hT,hU⟩:=root_call (s:=t) ht d hh I
  obtain ⟨hw,V,hV,hW⟩:=band_call (s:=v) hv d ha I
  have hc:Center Post sp a b s.M w.M:=⟨_,T,_,V,u,hf,hT,hU,hV,hW⟩
  obtain ⟨k,hk,hpop,hpost⟩:=right_call (g:=g) (s:=w) hw d ha hh hi hg ih hc
  refine ⟨m+(triangular j+1)+(Rect.expense b j i+1)+k,?_,?_⟩
  · rw [Rect.budget,d.dim]
    lia
  rw [turns_add,turns_add I s,turns_add I s]
  exact ⟨hpop,hpost⟩
theorem course (g:Scheme E Pre Post) (I:Array Word) (j:Nat) (hj:j≤10) :
    Course g I j:=by
  induction j with
  | zero =>
    intro s sp a i u h hi he ha hh hp
    rw [show width 0=64 from rfl] at hi ha hp ⊢
    obtain ⟨G,hu,hv,hw⟩:=g.leaf h.low h.high he (by lia) hp
    obtain ⟨m,hm,ht,hG⟩:=panel_run I hu he (by lia) h hi hv
    rw [turns_eq] at ht hG
    rw [Rect.budget,show 2560+64*(i+1)=68096-a by lia]
    exact ⟨m,hm,ht,hw _ hG⟩
  | succ j ih =>
    intro s sp a i u h hi he ha hh hp
    have hw:width (j+1)=2*width j:=by unfold width;rw [pow_succ];lia
    rw [hw] at hi ha hp ⊢
    have hx:a+2*width j≤65536:=by rw [Nat.mul_succ] at ha;lia
    exact branch (g:=g) (s:=s) (j:=j) ⟨h,hi⟩ ⟨hx,by lia,by lia,rfl⟩ ha hh he hp (ih (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceSeparateLUCourse
section SourceHybridDecoderPieces
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Boot
open RecursionFast Lvm.X Lvm6.X Solve
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
def initial:List Prim:=[.const 6000 4294967296,.const 6001 68096,.const 6002 65536,.const 6003 68090,.const 6004 9672065024,.const 6005 9672196096,.const 6008 9680453632,.const 5150 0,.const 6012 0,.const 3006 1,.const 3007 31,.const 3008 33,.const 3009 7109291193,.const 3010 7878418024,.const 3015 0,.const 3016 32,.const 3017 4294967295,.const 5200 0,.const 5201 1,.const 5202 2,.const 5203 3,.const 5204 4,.const 5205 5,.const 5206 6,.const 5207 7,.const 5208 8,.const 5209 9,.const 5210 10,.const 5211 11,.const 5212 12,.const 5213 13,.const 5214 14,.const 5215 15,.const 5216 16,.const 5217 17,.const 5218 18,.const 5219 19,.const 5220 20,.const 5221 21,.const 5222 22,.const 5223 23,.const 5224 24,.const 5225 25,.const 5226 26,.const 5227 27,.const 5228 28,.const 5229 29,.const 5230 30,.const 5231 31,.const 5232 32,.const 5233 33,.const 5234 34,.const 5235 35,.const 5236 36,.const 5237 37,.const 5238 38,.const 5239 39,.const 5240 40,.const 5241 41,.const 5242 42,.const 5243 43,.const 5244 44,.const 5245 45,.const 5246 46,.const 5247 47,.const 5248 48,.const 5249 49,.const 5250 50,.const 5251 51,.const 5252 52,.const 5253 53,.const 5254 54,.const 5255 55,.const 5256 56,.const 5257 57,.const 5258 58,.const 5259 59,.const 5260 60,.const 5261 61,.const 5262 62,.const 5263 63,.const 5264 64,.const 6006 0,.const 6007 0,.const 5001 6400,.const 6024 7000,.const 6011 1,.const 6010 7000,.op .shr 6040 6002 3006,.const 6080 0,.op .xor 6085 6001 3015,.op .xor 6027 6004 3015]
def base:List Prim:=[.op .xor 6027 6010 3015]
def args:List Prim:=[.op .add 6027 6027 3006,.const 6100 7516192768,.const 6101 9663676416,.const 6309 16096,.const 6311 7519461376,.const 6116 48,.op .xor 6328 6100 3015,.const 6330 84192]
def matrix:List Prim:=[.op .mul 6326 6003 6040,.op .add 6326 6326 6000,.op .mul 6327 5206 6040,.op .xor 6322 6326 3015,.op .xor 6323 6327 3015]
def rhs:List Prim:=[.op .mul 6326 6003 6116,.op .add 6326 6326 6100,.const 6327 288,.op .xor 6322 6326 3015,.op .xor 6323 6327 3015]
def bump:Op := .block [.op .add 6027 6027 3006]
def stackCell (r:Nat):=Op.seq (.store 6027 r) bump
def stack:Op := .seq (.block base) (.seq (stackCell 3015) (.seq (stackCell 3015) (.seq (stackCell 3015) (.seq (stackCell 6002) (.seq (stackCell 3015) (.seq (stackCell 3015) (.seq (stackCell 3015) (.store 6027 3015))))))))
def seed:Op := .seq (.block initial) (.repeatK 201 6085 68096 z0)
def prepare:Op := .seq (.block args) (.repeatK 201 6330 84192 z2)
def zeros (ps:List Prim):Op := .seq (.block ps) (.repeatK 201 6323 196608 z3)
def initialPhase:Op := .seq seed (.seq stack (.seq prepare (.seq (zeros matrix) (zeros rhs))))
def factor:Op := .seq (.block [.const 5157 1850000000]) (.repeatK 200 5157 1850000000 z116)
def finish:Op := .seq (.block [.const 5160 0,.const 6080 0,.const 6048 0]) (.seq (.branch 6007 z117 z121) (.seq (.block [.const 5157 24000000]) (.repeatK 200 5157 24000000 z151)))
private theorem runPackedSeq (I:Array Word) (p q:Op) (u:St) :
    semXIR I (Op.seq p q).ir u=semXIR I q.ir (semXIR I p.ir u):=by
  rw [Op.ir,semXIR_seq]
theorem separate (I:Array Word) (s:St) :
    semXIR I Solve.solve.ir s =
    semXIR I finish.ir (semXIR I factor.ir (semXIR I initialPhase.ir s)):=by
  simp only [Solve.solve,finish,factor,initialPhase,zeros,prepare,seed,stack,stackCell,bump,runPackedSeq]
  rfl
end Lvm6.Hybrid.Decoder.Walk.Dense.Boot
end SourceHybridDecoderPieces
section SourceSeparateLUPad
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny Work
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u x y a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {E:Type} [Field E] [DecidableEq E] {Pre:Before} {Post:After}
variable {g:Scheme E Pre Post} {Q:Mem} {l:Nat}
open Cycles
attribute [local irreducible] entryK
theorem idle (I:Array Word) (h:Popped s.M 7000) :
    Popped (turn I s).M 7000∧Frame s.M (turn I s).M:=by
  have hz:rd s.M 6011=0:=h.on
  have he:semXIR I Solve.z116.ir s=semXIR I Solve.z5.ir s:=by
    rw [Solve.z116,Op.ir,semXIR,hz,ite_eq_left rfl]
  let t:=semXIR I Solve.z5.ir s
  have hv:Tiny.Ready t.M:=by
    unfold t;rw [Solve.z5,Op.ir,semXIR]
    exact h.ready.set (by decide) (by unfold Tiny.frozen;decide)
  have hf (v:Nat) (h':v≠6017):rd t.M v=rd s.M v:=by
    unfold t;rw [Solve.z5,Op.ir,semXIR];exact rd_set_ne h'.symm
  have hp:Popped t.M 7000 :=
    ⟨h.toConst.move hv (fun v hv => hf _ (by unfold protectedReg at hv;lia)),
      (hf _ (by decide)).trans h.on,(hf _ (by decide)).trans h.active,
      (hf _ (by decide)).trans h.mode,(hf _ (by decide)).trans h.stack⟩
  rw [turn,he]
  exact ⟨Tri.dec_pop hp,fun v hv =>
    (rd_decS (by unfold stable at hv;lia) t).trans (hf _ (by unfold stable at hv;lia))⟩
theorem idles (I:Array Word) (h:Popped s.M 7000) (n:Nat) :
    Popped (turns I n s).M 7000∧Frame s.M (turns I n s).M:=by
  induction n generalizing s with
  | zero => rw [turns_zero];exact ⟨h,fun _ _ => rfl⟩
  | succ n ih =>
    rw [turns_succ]
    obtain ⟨ht,hf⟩:=idle I h
    obtain ⟨hu,hg⟩:=ih ht
    exact ⟨hu,hf.trans hg⟩
theorem breakdown (I:Array Word) (h:Run s.M 7000) :
    ∃ t:St,Run t.M 7000∧Frame s.M t.M ∧
      semXIR I Boot.factor.ir s=turns I 1850000000 t:=by
  let u:=semXIR I (.blk [.const 5157 1850000000]) s
  let t:St:=⟨entryK 200 5157 (toWord 1850000000) u.M,u.o⟩
  have hv:Tiny.Ready u.M:=by
    unfold u;rw [semXIR]
    exact h.ready.set (by decide) (by unfold Tiny.frozen;decide)
  have hh:rd u.M 5157=toWord 1850000000:=by
    unfold u;rw [semXIR]
    exact rd_set_self (by have:=h.ready.size;exact Bounds.below this)
  have hf (v:Nat) (hl:256≤v) (hn:v≠5157):rd t.M v=rd s.M v:=by
    refine (entryK_frame (c:=200) (n:=5157) (K:=toWord 1850000000) u.M
      (Bounds.apart hl) (by unfold cTmp;exact Bounds.apart hl)).trans ?_
    unfold u;rw [semXIR];exact rd_set_ne hn.symm
  have ht:Tiny.Ready t.M:=hv.move (inv_entryK hv.inv (by decide)) (size_entryK ..)
    (fun v hz => entryK_frame _ (by unfold Tiny.frozen at hz;lia)
      (by unfold cTmp;unfold Tiny.frozen at hz;lia))
  refine ⟨t,Tri.run_copy h ht (fun v hz => by
    unfold Tri.fixed protectedReg at hz;exact hf _ (by lia) (by lia)),
    fun v hz => by unfold stable at hz;exact hf _ (by lia) (by lia),?_⟩
  have he:=entry_limit (c:=200) (k:=1850000000) hv.inv
    (by decide) (by decide) (by decide) (by decide) hh (by decide) (by decide)
  rw [Boot.factor,Op.ir,semXIR_seq,Op.ir]
  change semXIR I (.loopK 200 5157 (toWord 1850000000) Solve.z116.ir) u=_
  rw [semXIR,he,min_self,toNat_toWord (by decide)]
  rw [turns]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceSeparateLUPad
section SourceSeparateLUPadded
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny Work
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u x y a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
variable {E:Type} [Field E] [DecidableEq E] {Pre:Before} {Post:After}
variable {g:Scheme E Pre Post} {Q:Mem} {l:Nat}
open Cycles
theorem padded (g:Scheme E Pre Post) (I:Array Word) (h:Run s.M 7000)
    (hi:Instr s.M 7000 0 0 u 65536 0 0 0 0) (hp:Pre 0 65536 s.M)
    (moveStart : ∀ M N,Pre 0 65536 M→Quiet 7000 M N→Pre 0 65536 N)
    (moveEnd : ∀ M N P,Post 7000 0 65536 N P→Quiet 7000 M N → ∀ Q,
      Quiet 7000 P Q→Post 7000 0 65536 M Q) :
    let N:=(semXIR I Boot.factor.ir s).M
    Const N∧Post 7000 0 65536 s.M N:=by
  obtain ⟨t,ht,hf,he⟩:=breakdown I h
  have hn:=moveStart _ _ hp (quiet_frame hf)
  obtain ⟨m,hm,hp',hr⟩:=course g I 10 (by decide) (s:=t) (i:=0)
    ht (hi.copy hf h.low) (by decide) (by decide) (by decide) hn
  have hx:=hm.trans Rect.consumes
  obtain ⟨hv,hg⟩:=idles I hp' (1850000000-m)
  rw [he,show 1850000000=m+(1850000000-m) by omega,turns_add]
  exact ⟨hv.toConst,moveEnd _ _ _ hr (quiet_frame hf) _ (quiet_frame hg)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceSeparateLUPadded
section SourceHybridDecoderLedgerScheme
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
variable {L R S U V W:Mem}
def result (T:TopMap):After:=fun sp a n M N => sp≤65536∧after T sp a n M N
theorem stepped (hl:7000≤sp) (hu:sp+16≤65536)
    (ha:a%64=0) (hb:b%64=0) (hh:a+2*b≤65536) (hm:before T a (2*b) M)
    (hg:Center (result T) sp a b M Q) :
    At T Q (a+b) (a+2*b)∧Tail sp a (a+2*b) M Q:=by
  obtain ⟨N,L,U,V,u,hn,hq,ht,hf,hbatch⟩:=hg.phase
  obtain ⟨W,hw,_,hleft,htail⟩:=hn.step
  have he:(a+b)%2=0:=by lia
  have hm':At T M a (a+2*b):=hm
  have hs:=hm'.move hw hl
  have hp:=partition hs hleft htail hh
  have hy:=hp.move hq hl
  have hz:=solved hy ht he hh hu
  have hv:=hz.move hf hl
  have hx:=merged hv hh hbatch
  have ht1:=hw.tail hm'.toState a (a+2*b) (by lia) (by lia)
  have ht2:=ht1.trans (htail.weaken (Nat.le_add_right _ _) le_rfl (by lia)) hs.toState hleft.toState
  have ht3:=ht2.trans (hq.tail hleft.toState a (a+2*b) hl (by lia)) hleft.toState hy.past.toState
  have ht4:=ht3.trans ((tri_zone ht hh he hu).tail hy.past.toState (by lia) (by lia))
    hy.past.toState hz.past.toState
  have ht5:=ht4.trans (hf.tail hz.past.toState a (a+2*b) hl (by lia))
    hz.past.toState hv.past.toState
  exact ⟨hx,ht5.trans ((grid_zone hbatch.board).tail hv.past.toState (by lia) (by lia))
    hv.past.toState hx.toState⟩
theorem conclude (hl:7000≤sp) (hu:sp+16≤65536)
    (ha:a%64=0) (hb:b%64=0) (hh:a+2*b≤65536) (hm:before T a (2*b) M)
    (hg:Center (result T) sp a b M Q) (hr:Quiet sp Q R)
    (hright:result T (sp+8) (a+b) b R S) (hf:Quiet sp S V) :
    result T sp a (2*b) M V:=by
  obtain ⟨hbase,hk⟩:=stepped hl hu ha hb hh hm hg
  have hx:=hbase.move hr hl
  obtain ⟨_,hs,hte⟩:=hright
  rw [show a+b+b=a+2*b by lia] at hs hte
  have hv:=hs.move hf hl
  have ht₁:=hk.trans (hr.tail hbase.toState _ _ hl (by lia)) hbase.toState hx.toState
  have ht₂:=ht₁.trans (hte.weaken (Nat.le_add_right _ _) (Nat.le_add_right _ _) le_rfl) hx.toState hs.toState
  exact ⟨by lia,hv,ht₂.trans (hf.tail hs.toState _ _ hl (by lia)) hs.toState hv.toState⟩
theorem established (T:TopMap):Scheme H (before T) (result T):=by
  constructor
  · intro sp a n M N hg v hv hw
    have hh:=hg.1
    exact hg.2.2.keep _ (by unfold outside Rect.remote Tri.guard matrixBase;lia)
  · intro sp a M hl hh ha hu hv
    obtain ⟨G,hG,hs,hf⟩:=at_leaf hl hh ha hu hv
    exact ⟨G,hG,hs,fun N hN => ⟨by lia,hf _ hN⟩⟩
  · intro sp a b M L hl _ _ _ _ _ hq hg
    have hv:=At.move hq hg hl
    exact ⟨hv.toState,fun i k hi hk => hv.cell i k hi (by lia)⟩
  · intro sp a b M Q R hl hu ha hb _ hh hm hg hr
    obtain ⟨hbase,_⟩:=stepped hl hu ha hb hh hm hg
    rw [before,show a+b+b=a+2*b by lia]
    exact hbase.move hr hl
  intro sp a b M Q R S V hl hu ha hb _ hh hm hg hr hr' hf
  exact conclude hl hu ha hb hh hm hg hr hr' hf
theorem final_frame (h:after T 7000 0 65536 N P) (hf:Quiet 7000 M N)
    (hg:Quiet 7000 P Q):after T 7000 0 65536 M Q:=by
  refine ⟨h.1.move hg le_rfl,fun i hi => ?_,fun i hi => by lia,fun _ _ _ _ _ _ _ _ => by lia⟩
  have hv:=hi.1.1
  have ht:=Tri.guard_stable hv
  have hp:i < 7000∨65536≤ i:=by unfold Tri.guard at hv;lia
  exact (hg _ ht hp).trans ((h.2.keep _ hi).trans (hf _ ht hp))
theorem factor (I:Array Word) {s:St} (h:Run s.M 7000)
    (hi:Instr s.M 7000 0 0 u 65536 0 0 0 0) (hp:At T s.M 0 65536) :
    let N:=(semXIR I Boot.factor.ir s).M
    Const N∧At T N 65536 65536∧Tail 7000 0 65536 s.M N:=by
  obtain ⟨hc,_,hg⟩:=padded (established T) I h hi hp
    (fun _ _ hx hf => At.move hx hf le_rfl)
    (fun _ _ _ hx hf _ hg => ⟨hx.1,final_frame hx.2 hf hg⟩)
  exact ⟨hc,hg⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerScheme
section SourceHybridDecoderBootstrap
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Boot
open RecursionFast Lvm.X Lvm6.X Static
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
attribute [local irreducible] semXIR entryK
variable {s t:St} {M N:Mem} {I:Array Word} {i j:Nat}
def regs:=initial.foldl assign empty
def seeded:=erase regs (fun i => decide (i=4∨i=201∨i=6027∨i=6080∨i=6085))
def Perm (M:Mem) := ∀ j,j < 68096→ rd M (9672065024+j)=toWord j
def Frame (M N:Mem) := ∀ i,65536≤ i→(i < 9672065024∨9672065024+68096≤ i)→ rd N i=rd M i
theorem init_small:Small regs:=small_fold small_empty (by decide +kernel)
theorem seed_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) :
    let u:=semXIR I seed.ir s
    Inv u.M∧2^34≤u.M.size∧known u.M seeded∧Perm u.M∧Frame s.M u.M:=by
  let x:=semXIR I (.blk initial) s
  obtain ⟨hr,hx,hsize,hf⟩:=local_step I initial empty (empty_ok _) hi hs (by decide +kernel)
  have hj:Fills.InitID x.M 0:=⟨hr.get (by decide +kernel),hr.get (by decide +kernel),hr.get (by decide +kernel)⟩
  have hh:=Fills.ids I hx hsize (hr.get (by decide +kernel)) hj
  simp only [seed,runPackedSeq]
  refine ⟨hh.inv,hh.size.symm ▸ hsize,hr.erase ?_,?_,?_⟩
  · intro i v hr' he
    simp only [decide_eq_false_iff_not] at he
    have:=init_small i v hr'
    exact hh.frame _ (by unfold Fills.IDok;lia) (.inl (Nat.lt_trans this (by decide)))
  · intro j hj
    exact hh.data j hj
  · intro i h1 h2
    exact (hh.frame i (by unfold Fills.IDok;lia) h2).trans (hf _ h1)
def before:=base.foldl assign seeded
def saved:=erase before (fun i => decide (i=4∨i=6027))
def val (i:Nat):Word:=if i=3 then toWord 65536 else 0
def src (i:Nat):=if i=3 then 6002 else 3015
structure Stack (M N:Mem) (j:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  addr:rd N 6027=toWord (7000+j)
  frame : ∀ i,i≠4→i≠6027→(i < 7000∨7000+j≤ i)→ rd N i=rd M i
  content : ∀ i,i < j→ rd N (7000+i)=val i
theorem push (I:Array Word) (hj:j < 8) (h:Stack M s.M j) (hM:known M before) :
    let u:=semXIR I (.store 6027 (src j)) s
    Inv u.M∧(∀ i,i≠4→ rd u.M i=if i=7000+j then val j else rd s.M i):=by
  have hv:rd s.M (src j)=val j:=by
    unfold src val;split
    · rw [h.frame _ (by decide) (by decide) (.inl (by decide))]
      exact hM.get (by decide +kernel)
    rw [h.frame _ (by decide) (by decide) (.inl (by decide))]
    exact hM.get (by decide +kernel)
  have hm:=h.room
  refine ⟨inv_sem I (by simp +decide [WF]) h.inv,?_⟩
  intro i h4
  rw [semXIR]
  exact (rd_storeM h.inv (v:=src j) h.addr (by unfold Lvm.X.regs;exact Bounds.step (by decide)) (by omega)
    (by omega) (by decide) (by unfold src;split <;> decide) h4).trans
    (congrArg (fun w => if i=7000+j then w else rd s.M i) hv)
theorem advance (I:Array Word) (hj:j < 8) (h:Stack M s.M j) (hM:known M before) :
    Stack M (semXIR I (stackCell (src j)).ir s).M (j+1):=by
  let x:=semXIR I (.store 6027 (src j)) s
  let u:=semXIR I bump.ir x
  obtain ⟨hi,hf⟩:=push I hj h hM
  have hs:2^34≤x.M.size:=(size_sem ..).symm ▸ h.room
  have hh:rd x.M 6027=toWord (7000+j):=(hf _ (by decide)).trans (by rw [ite_eq_right (Bounds.before (by decide)),h.addr])
  have h1:rd x.M 3006=toWord 1:=by
    rw [hf _ (by decide),ite_eq_right (Bounds.before (by decide)),h.frame _ (by decide) (by decide) (.inl (by decide))]
    exact hM.get (by decide +kernel)
  have hv {i:Nat} (he:i≠6027):rd u.M i=rd x.M i:=by
    unfold u;rw [bump,Op.ir,semXIR];exact rd_set_ne (Ne.symm he)
  simp only [stackCell,runPackedSeq]
  change Stack M u.M _
  refine ⟨inv_sem I (by simp +decide [bump,Op.ir,WF]) hi,(size_sem ..).symm ▸ hs,?_,?_,?_⟩
  · unfold u
    rw [bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hs),hh,h1]
    exact toWord_add _ 1
  · intro i h4 he hh
    exact (hv he).trans ((hf i h4).trans (by rw [ite_eq_right (by lia)];exact h.frame i h4 he (by lia)))
  · intro i hi
    refine (hv (Bounds.after (by decide))).trans ((hf _ (Bounds.after (by decide))).trans ?_)
    by_cases hh:i=j
    · subst i;rw [ite_eq_left rfl]
    rw [ite_eq_right (by lia)]
    exact h.content i (by lia)
end Lvm6.Hybrid.Decoder.Walk.Dense.Boot
end SourceHybridDecoderBootstrap
section SourceHybridDecoderStart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Boot
open RecursionFast Lvm.X Lvm6.X Static
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {s t:St} {M N:Mem} {I:Array Word} {i j:Nat}
theorem before_small : ∀ i v,before i=some v→i < 7000:=by
  intro i v h
  have hs:Small before:=small_fold (Small.erase init_small) (by decide +kernel)
  have hi:=hs i v h
  by_contra he
  have hg (p:Prim) (hp:p∈initial):p.dst≠i:=by
    have ht:initial.all (fun q => decide (q.dst < 7000)):=by decide +kernel
    have hl:=List.all_eq_true.mp ht p hp
    simp only [decide_eq_true_eq] at hl
    lia
  have miss (ps:List Prim) (x:Sheet) (hx:x i=none) (hs : ∀ p∈ps,p.dst≠i) :
      ps.foldl assign x i=none:=by
    induction ps generalizing x with
    | nil => exact hx
    | cons p ps ih =>
      apply ih
      · rw [assign,ite_eq_right (Ne.symm (hs p List.mem_cons_self))];exact hx
      intro q hq
      exact hs q (List.mem_cons_of_mem _ hq)
  have miss':before i=none:=by
    apply miss
    · unfold seeded erase
      split
      · rfl
      · exact miss _ empty rfl hg
    intro p hp
    simp only [base,List.mem_singleton] at hp
    subst p; simp only [Prim.dst];lia
  rw [miss'] at h;contradiction
def Root (M:Mem) := ∀ j,j < 8→ rd M (7000+j)=val j
theorem start_stack (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h:known s.M seeded) :
    let v:=semXIR I stack.ir s
    Inv v.M∧2^34≤v.M.size∧known v.M saved∧Root v.M ∧
      ∀ i,65536≤ i→ rd v.M i=rd s.M i:=by
  let x:=semXIR I (.blk base) s
  obtain ⟨hm,hv,hr,hf⟩:=local_step I base seeded h hi hs (by decide +kernel)
  have h0:Stack x.M x.M 0 :=
    ⟨hv,hr,hm.get (by decide +kernel),fun _ _ _ _ => rfl,by simp⟩
  have h1:=advance I (by decide) h0 hm
  have h2:=advance I (by decide) h1 hm
  have h3:=advance I (by decide) h2 hm
  have h4:=advance I (by decide) h3 hm
  have h5:=advance I (by decide) h4 hm
  have h6:=advance I (by decide) h5 hm
  have h7:=advance I (by decide) h6 hm
  obtain ⟨hu,ht⟩:=push I (by decide) h7 hm
  simp only [stack,runPackedSeq]
  refine ⟨hu,(size_sem ..).symm ▸ h7.room,hm.erase ?_,?_,?_⟩
  · intro i v hh hx
    have hi':=before_small i v hh
    simp only [decide_eq_false_iff_not] at hx
    refine (ht i (by lia)).trans ?_
    rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hi' (by decide)))]
    exact h7.frame i (by lia) (by lia) (.inl hi')
  · intro i hi'
    refine (ht _ (Bounds.after (by decide))).trans ?_
    by_cases hs':i=7
    · subst i; exact if_pos rfl
    rw [ite_eq_right (by lia)]
    exact h7.content i (by lia)
  · intro i hi'
    refine (ht i (Bounds.above hi')).trans ?_
    rw [ite_eq_right (Bounds.above hi')]
    exact (h7.frame i (Bounds.above hi') (Bounds.above hi') (.inr (Nat.le_trans (by decide) hi'))).trans (hf _ hi')
theorem boot (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) :
    let u:=semXIR I stack.ir (semXIR I seed.ir s)
    Inv u.M∧2^34≤u.M.size∧known u.M saved∧Root u.M ∧
      Perm u.M∧Frame s.M u.M:=by
  obtain ⟨hi',hs',hk,hp,hf⟩:=seed_ok I hi hs
  obtain ⟨hv,hr,hu,hy,hg⟩:=start_stack I hi' hs' hk
  refine ⟨hv,hr,hu,hy,?_,?_⟩
  · intro j hj; exact (hg _ (Bounds.step (by decide))).trans (hp j hj)
  · intro i hlo hhi; exact (hg _ hlo).trans (hf i hlo hhi)
end Lvm6.Hybrid.Decoder.Walk.Dense.Boot
end SourceHybridDecoderStart
section SourceHybridDecoderPrepare
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Boot
open RecursionFast Lvm.X Lvm6.X Static
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {s t:St} {M N:Mem} {I:Array Word} {i j a n:Nat}
def setup:=args.foldl assign saved
def padded:=erase setup (fun i => decide (i=4∨i=201∨i=202∨i=6321∨i=6326∨i=6327∨i=6328∨i=6330))
def skip (r:Sheet):=erase r (fun i => decide (i=4∨i=201∨i=6322∨i=6323))
def startMatrix:=matrix.foldl assign padded
def startRhs:=rhs.foldl assign (skip startMatrix)
def constants:=skip startRhs
theorem saved_small:Small saved:=Small.erase (small_fold (Small.erase init_small) (by decide +kernel))
theorem after_small:Small padded:=Small.erase (small_fold saved_small (by decide +kernel))
theorem skip_small {r:Sheet} (hr:Small r):Small (skip r):=Small.erase hr
def untouched (i:Nat):=7000≤ i∧(i < Fills.row 0∨Fills.row 84192≤ i)
theorem prepare_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hr:known s.M saved) :
    let u:=semXIR I prepare.ir s
    Inv u.M∧2^34≤u.M.size∧known u.M padded ∧
      (∀ i,untouched i→ rd u.M i=rd s.M i) ∧
      (∀ i,i < 84192 → ∀ k,k < 48→ rd u.M (Fills.row i+k)=Fills.update (rd s.M (Fills.row i+k)) k):=by
  obtain ⟨hm,hv,hx,hf⟩:=local_step I args saved hr hi hs (by decide +kernel)
  have hp:=Fills.all_pads I hv hx (hm.get (by decide +kernel))
    ⟨hm.get (by decide +kernel),hm.get (by decide +kernel),hm.get (by decide +kernel),
     hm.get (by decide +kernel),hm.get (by decide +kernel),hm.get (by decide +kernel)⟩
  simp only [prepare,Op.ir,semXIR_seq]
  refine ⟨hp.inv,hp.size.symm ▸ hx,hm.erase ?_,?_,?_⟩
  · intro i v he he'
    have hs:=small_fold saved_small (show Local args by decide +kernel) i v he
    simp only [decide_eq_false_iff_not] at he'
    exact hp.frame i (by unfold Fills.Usable;lia) (Or.inl (by unfold rhsBase;exact Nat.lt_trans hs (by decide)))
  · intro i h
    refine (hp.frame i (by have:=h.1;unfold Fills.Usable;lia) (by simpa [Fills.row] using h.2)).trans ?_
    rw [semXIR]
    apply rd_runPrims_of_not_writes
    have hq:args.all (fun p => decide (p.dst < 7000)):=by decide +kernel
    intro p hmem
    have ht:=List.all_eq_true.mp hq p hmem
    simp only [decide_eq_true_eq] at ht
    have:=h.1
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ht this)
  · intro i hi k hk
    rw [hp.data i hi k hk,hf _ (by unfold Fills.row rhsBase;exact Bounds.offset (by decide))]
structure Blank (M N:Mem) (r:Sheet) (a n:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  info:known N r
  frame : ∀ i,7000≤ i→(i < a∨a+n≤ i)→ rd N i=rd M i
  data : ∀ i,a≤ i→i < a+n→ rd N i=0
theorem blank (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ps:List Prim) (r:Sheet) (h0:known s.M r) (hr:Small r)
    (hp:Local ps) (hp':ps.all (fun p => decide (p.dst < 7000)))
    (ha:65536≤a) (hu:a+n≤2^34) (hn:n≤196608)
    (hptr:ps.foldl assign r 6322=some (toWord a))
    (hcnt:ps.foldl assign r 6323=some (toWord n))
    (hzero:ps.foldl assign r 3015=some 0)
    (hone:ps.foldl assign r 3006=some 1) :
    Blank s.M (semXIR I (zeros ps).ir s).M (skip (ps.foldl assign r)) a n:=by
  obtain ⟨hm,hv,hx,hf⟩:=local_step I ps r h0 hi hs hp
  have hb:=Fills.clear I hv hx ha hu hn (hm.get hcnt) ⟨hm.get hptr,hm.get hzero,hm.get hone⟩
  simp only [zeros,runPackedSeq]
  refine ⟨hb.inv,hb.size.symm ▸ hx,hm.erase ?_,?_,?_⟩
  · intro i v he he'
    have ht:=small_fold hr hp _ _ he
    simp only [decide_eq_false_iff_not] at he'
    exact hb.frame i (by unfold Fills.ZeroOK;lia) (.inl (Nat.lt_of_lt_of_le ht ha))
  · intro i hlo hhi
    refine (hb.frame i (by unfold Fills.ZeroOK;lia) hhi).trans ?_
    rw [semXIR]
    apply rd_runPrims_of_not_writes
    intro p hmem
    have ht:=List.all_eq_true.mp hp' p hmem
    simp only [decide_eq_true_eq] at ht
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ht hlo)
  · intro i hlo hhi
    rw [show i=a+(i-a) by lia]
    exact hb.data _ (by lia)
def dummyA:=matrixBase+68090*32768
def dummyY:=rhsBase+68090*48
theorem reset_matrix (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) (hr:known s.M padded) :
    Blank s.M (semXIR I (zeros matrix).ir s).M (skip startMatrix) dummyA 196608 :=
  blank I hi hs matrix padded hr after_small (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem reset_rhs (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hr:known s.M (skip startMatrix)) :
    Blank s.M (semXIR I (zeros rhs).ir s).M constants dummyY 288 :=
  blank I hi hs rhs _ hr (skip_small (small_fold after_small (by decide +kernel))) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Boot
end SourceHybridDecoderPrepare
section SourceHybridDecoderPrepared
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Boot
open RecursionFast Lvm.X Lvm6.X Static Quad.Tasks.Inner.Physical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
attribute [local irreducible] semXIR entryK
variable {s t:St} {M N:Mem} {I:Array Word} {i j a n:Nat}
structure Prepared (M N:Mem):Prop where
  inv:Inv N
  space:2^34≤N.size
  info:known N constants
  root:Root N
  perm:Perm N
  spare : ∀ i,65536≤ i→(i < 9672065024∨9672065024+68096≤ i) →
    (i < dummyA∨dummyA+196608≤ i)→(i < rhsBase∨rhsBase+84192*48≤ i)→ rd N i=rd M i
  dummyM : ∀ i,dummyA≤ i→i < dummyA+196608→ rd N i=0
  dummyR : ∀ i,dummyY≤ i→i < dummyY+288→ rd N i=0
  padded : ∀ i,(i < 68090∨68096≤ i∧i < 84192) →
    ∀ k,k < 48→ rd N (Fills.row i+k)=Fills.update (rd M (Fills.row i+k)) k
theorem before_rhs {i:Nat} (h:i < rhsBase∨rhsBase+84192*48≤ i) :
    i < dummyY∨dummyY+288≤ i:=by
  rcases h with h|h
  · exact Or.inl (h.trans_le (by decide))
  · exact Or.inr (le_trans (by decide) h)
theorem init_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) :
    Prepared s.M (semXIR I initialPhase.ir s).M:=by
  obtain ⟨hi',hs',hk,hroot,hip,hf⟩:=boot I hi hs
  obtain ⟨hiv,hsv,hkv,hfv,hpad⟩:=prepare_ok I hi' hs' hk
  have hm:=reset_matrix I hiv hsv hkv
  have hy:=reset_rhs I hm.inv hm.room hm.info
  simp only [initialPhase,runPackedSeq]
  refine ⟨hy.inv,hy.room,hy.info,?_,?_,?_,?_,hy.data,?_⟩
  · intro i hi
    refine (hy.frame _ (Nat.le_add_right _ _) (Or.inl ?_)).trans
      ((hm.frame _ (Nat.le_add_right _ _) (Or.inl ?_)).trans ((hfv _ ?_).trans (hroot i hi)))
    all_goals first | (unfold dummyY rhsBase;lia) | (unfold dummyA matrixBase;lia) |
      (unfold untouched Fills.row rhsBase;lia)
  · intro i hi
    refine (hy.frame _ (Bounds.step (by decide)) (Or.inr ?_)).trans
      ((hm.frame _ (Bounds.step (by decide)) (Or.inr ?_)).trans ((hfv _ ?_).trans (hip i hi)))
    all_goals first | (unfold dummyY rhsBase;exact Bounds.step (by decide)) | (unfold dummyA matrixBase;exact Bounds.step (by decide)) |
      (unfold untouched Fills.row rhsBase;lia)
  · intro i ha hb hc hd
    refine (hy.frame _ (Nat.le_trans (by decide) ha) ?_).trans
      ((hm.frame _ (Nat.le_trans (by decide) ha) hc).trans ((hfv _ ?_).trans (hf i ha hb)))
    · exact before_rhs hd
    · clear * - hd ha;unfold untouched Fills.row;lia
  · intro i hlo hhi
    refine (hy.frame _ ?_ (Or.inl ?_)).trans (hm.data i hlo hhi)
    all_goals unfold dummyA matrixBase at hlo hhi
    · exact Nat.le_trans (by decide) hlo
    · unfold dummyY rhsBase;exact Nat.lt_trans hhi (by decide)
  · intro i hi k hk
    have hl:65536≤Fills.row i+k:=by unfold Fills.row rhsBase;exact Bounds.offset (by decide)
    refine (hy.frame _ (Nat.le_trans (by decide) hl) ?_).trans
      ((hm.frame _ (Nat.le_trans (by decide) hl) ?_).trans ((hpad i (by lia) k hk).trans ?_))
    · clear * - hi hk;unfold dummyY Fills.row;lia
    · clear * - hi hk;unfold dummyA Fills.row matrixBase rhsBase;lia
    · rw [hf _ hl (by unfold Fills.row rhsBase;lia)]
theorem Prepared.lanes (h:Prepared M N) (l:Fin 75) (i:Fin 84186) :
    lane N (rhsBase+48*atRow i) l.val=lane M (rhsBase+48*atRow i) l.val:=by
  unfold lane
  erw [h.padded _ (positions i) _ (by lia)]
  unfold Fills.update
  split
  · rfl
  split
  · rw [show l.val%2=0 by lia]
    simp [Fills.row,BitVec.and_assoc]
  lia
theorem Prepared.zero_lanes (h:Prepared M N) (l:Fin 96) (i:Fin 84192)
    (hl:75≤l.val) :
    lane N (rhsBase+48*i.val) l.val=0:=by
  unfold lane
  by_cases hi:68090≤ i.val∧i.val < 68096
  · rw [h.dummyR _ (by unfold dummyY;lia) (by unfold dummyY;lia)]
    simp
  erw [h.padded i.val (by lia) _ (by lia)]
  unfold Fills.update
  split
  · lia
  split
  · rw [show l.val%2=1 by lia]
    generalize rd M _=v
    change (v &&& 0xffffffff) >>> (32:Nat) &&& 0xffffffff=0
    rw [BitVec.ushiftRight_and_distrib,show (0xffffffff:Word) >>> (32:Nat)=0 by decide];simp
  simp
theorem Prepared.source (h:Prepared M N) {A:Fin 84186→Fin 65536→H}
    {y:Fin 75→Fin 84186→H} {w:Fin 18650→Fin 12→H} (hs:Source M A y w) :
    Source N A y w:=by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hi:=positions i
    refine Eq.trans ?_ (hs.1 i j)
    unfold lane
    rw [h.spare _ (by unfold matrixBase;exact Bounds.offset (by decide)) (by unfold matrixBase;lia)
      (by unfold dummyA;lia) (by unfold matrixBase rhsBase;lia)]
  · intro l i
    rw [h.lanes];exact hs.2.1 l i
  · intro i j
    rw [h.spare _ (by unfold probeBase;exact Bounds.offset (by decide)) (by unfold probeBase;lia)
      (by unfold probeBase dummyA matrixBase;lia) (by unfold probeBase rhsBase;lia)]
    exact hs.2.2 i j
theorem Prepared.backed (h:Prepared M N) {y:Fin 75→Fin 84186→H} (hb:Backed M y) :
    Backed N y:=by
  intro l i hi
  refine Eq.trans ?_ (hb l i hi)
  unfold lane
  rw [h.spare _ (by unfold Copies.backup;exact Bounds.offset (by decide)) (by unfold Copies.backup;lia)
    (by unfold Copies.backup dummyA matrixBase;lia) (by unfold Copies.backup rhsBase;lia)]
end Lvm6.Hybrid.Decoder.Walk.Dense.Boot
end SourceHybridDecoderPrepared
section SourceHybridDecoderLedgerPrepare
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem index_65 (h:Static.known M Boot.constants) (i:Nat) (hi:i≤64) :
    rd M (5200+i)=toWord i:=by
  have hv : ∀ n:Fin 65,Boot.constants (5200+n.val)=some (toWord n.val):=by decide +kernel
  exact h.get (hv ⟨i,Nat.lt_of_le_of_lt hi (by decide)⟩)
theorem prepared_run (h:Boot.Prepared P M):Run M 7000:=by
  have hv:=h.info
  refine ⟨⟨⟨h.inv,h.space,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,index_65 hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,le_rfl,by decide⟩
  all_goals exact hv.get (by decide +kernel)
theorem prepared_instr (h:Boot.Prepared P M):Instr M 7000 0 0 0 65536 0 0 0 0 :=
  ⟨h.root 0 (by decide),h.root 1 (by decide),h.root 2 (by decide),h.root 3 (by decide),
    h.root 4 (by decide),h.root 5 (by decide),h.root 6 (by decide),h.root 7 (by decide)⟩
theorem prepared_state (h:Boot.Prepared P M) (hn:Narrow T):State T M 0:=by
  have hi (i:Nat) (hi:i < 68096):id M i=i:=by
    have he:Scan.Index M i=toWord i:=h.perm i hi
    rw [id,he,toNat_toWord (Nat.lt_trans hi (by decide))]
  exact ⟨hn,fun i hu => by rw [hi i hu];exact hu,
    fun i j ha hb he => (hi i ha).symm.trans (he.trans (hi j hb)),
    fun i hu => ⟨i,hu,hi i hu⟩,fun _ h => False.elim (by lia),
    by rw [skipped];exact h.info.get (by decide +kernel)⟩
theorem coef (f:(Fin n→H) →ₗ[H] H) (x:Fin n→H) :
    (∑ j,f (Pi.single j 1) * x j)=f x:=by
  have hg:=dot_coeffs f x
  rw [dot_sum] at hg
  exact hg
theorem canon_lower (h:At T M 65536 65536)
    (hi:i < 68096) (hu:id M i < 68090) (hj:j < 65536) :
    Adjoint.lower M i j=lower T (id M i) j:=by
  unfold Adjoint.lower
  rcases lt_trichotomy i j with he|hij|he
  · rw [ite_eq_right (Nat.ne_of_lt he),ite_eq_right (by omega),lower,(h.prev i (Nat.lt_trans he hj)).zero he,mul_zero]
  · subst j
    have hp:=(h.prev _ hj).some hu
    have he:upper T i i=residual T i (id M i) i:=selected_eq hp _
    rw [ite_eq_left rfl,lower,← he,inv_mul_cancel₀ (nonzero T i)]
  rw [ite_eq_right (Nat.ne_of_gt he),ite_eq_left he]
  exact below h hi he hj hj
theorem canon_upper (h:At T M 65536 65536) (hj:j < 65536) (hk:k < 65536) :
    Adjoint.upper M j k=upper T j k:=by
  by_cases hl:j≤k
  · rw [Adjoint.upper,ite_eq_left hl]
    exact (h.cell j k (Nat.lt_trans hj (by decide)) hk).trans (top hj hl)
  rw [Adjoint.upper,ite_eq_right hl]
  cases he:choice T j with
  | none => rw [fallback he,ite_eq_right (by lia)]
  | some u => rw [selected_eq he,finished_column _ _ _ (by lia)]
theorem product (h:At T M 65536 65536) (hi:i < 68096) (hu:id M i < 68090)
    (k:Fin 65536) :
    (∑ j:Fin 65536,Adjoint.lower M i j.val * Adjoint.upper M j.val k.val) =
      T (Pi.single k 1) ⟨id M i,hu⟩:=by
  rw [Fin.sum_univ_eq_sum_range (fun j => Adjoint.lower M i j * Adjoint.upper M j k.val)]
  have hv:=flight T (id M i) k.val 0 65536
  rw [zero_add,finished_column _ _ _ k.isLt] at hv
  have hg:=congrArg (fun x => residual T 0 (id M i) k.val + x) hv
  simp only [add_zero,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at hg
  refine Eq.trans ?_ (hg.symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    rw [canon_lower h hi hu (Finset.mem_range.mp hj),canon_upper h (Finset.mem_range.mp hj) k.isLt]
  rw [residual,initial,dite_eq_left hu,dite_eq_left k.isLt]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerPrepare
section SourceV15RestorePackCell
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def labels:=9126805504
def flags:=9936306176
def ids:=9672065024
def order:=9940500480
abbrev Top:=Fin 68096
abbrev Perm:=Equiv.Perm Top
def IDs (M:Mem) (τ:Perm) := ∀ i,rd M (ids+i.val)=toWord (τ i).val
theorem save (h:Regs s.M) (hd:256≤d) (ha:256≤a)
    (hx:rd s.M d=toWord addr) (hl:65536≤addr) (hu:addr < 2^34) :
    let u:=run I [.store d a] s
    Shift s.M u.M (fun i => i=addr)∧rd u.M addr=rd s.M a:=by
  have hr:=h.ready
  obtain ⟨hh,he,hf⟩:=Tiny.write hr hd ha hx hl hu
  simp only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR]
  exact ⟨h.toGood.extend hh.inv (size_storeM ..) hf (by unfold protectedReg;intro;omega),he⟩
def piece (copy:Bool):Code:=if copy then [.load 6052 5316] ++ [.store 5317 6052] ++
    [inc 5316] ++ [inc 5317] else [.store 5317 3015] ++ [inc 5317]
def cell (a i:Nat):=i=6052∨i=5316∨i=5317∨i=a
def count (f:Bool) (n:Nat):=if f then n else 0
theorem piece_spec (f:Bool) (h:Regs s.M) (ha:rd s.M 5316=toWord a)
    (hb:rd s.M 5317=toWord b) (hu:a<2^34) (hl:65536≤b) (hh:b<2^34) :
    let u:=run I (piece f) s
    Shift s.M u.M (cell b)∧rd u.M 5316=toWord (a + count f 1) ∧
      rd u.M 5317=toWord (b+1)∧rd u.M b=(if f then rd s.M a else 0):=by
  cases f
  · obtain ⟨h1,he⟩:=save (I:=I) h (by decide) (by decide:256≤3015) hb hl hh
    obtain ⟨h2,hc⟩:=inc_spec (I:=I) h1.ok (by unfold tmp;decide)
      ((h1.frame _ (by decide) (Bounds.apart hl)).trans hb)
    rw [piece,ite_eq_right (by decide),append]
    refine ⟨h1.merge h2 (by unfold cell; intro;lia),?_,hc,?_⟩
    · rw [h2.frame _ (by decide) (by decide),h1.frame _ (by decide) (Bounds.apart hl),ha];rfl
    rw [h2.frame _ (Nat.le_trans (by decide) hl) (Bounds.above hl),he,h.zero];rfl
  · obtain ⟨h1,he⟩:=get_spec (I:=I) (d:=6052) h.toGood (by unfold tmp;decide) ha hu
    obtain ⟨h2,hx⟩:=save (I:=I) (regs h h1 (by unfold small;intro;lia))
      (by decide) (by decide:256≤6052) ((h1.frame _ (by decide) (by decide)).trans hb) hl hh
    obtain ⟨h3,hy⟩:=inc_spec (I:=I) h2.ok (by unfold tmp;decide)
      ((h2.frame _ (by decide) (Bounds.apart hl)).trans ((h1.frame _ (by decide) (by decide)).trans ha))
    obtain ⟨h4,hz⟩:=inc_spec (I:=I) h3.ok (by unfold tmp;decide)
      ((h3.frame _ (by decide) (by decide)).trans ((h2.frame _ (by decide) (Bounds.apart hl)).trans
        ((h1.frame _ (by decide) (by decide)).trans hb)))
    rw [piece,ite_eq_left rfl,append,append,append]
    have h12:=h1.merge h2 (Y:=fun i => i=6052∨i=b) (fun _ h => h)
    have h34:=h3.merge h4 (Y:=fun i => i=5316∨i=5317) (fun _ h => h)
    exact ⟨h12.merge h34 (by unfold cell;intro;lia),
      (h4.frame _ (by decide) (by decide)).trans hy,hz,
      (h34.frame _ (Nat.le_trans (by decide) hl) (by lia)).trans (hx.trans he)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackCell
section SourceV15RestorePackFlags
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def tab (k:Nat):=flags≤k∧k < flags+84192
def off (k:Nat):=k=5300∨tab k
def flagArea (k:Nat):=k=5300∨k=5302∨k=6052∨k=6018∨tab k
theorem off_safe (k:Nat) (h:off k) : ¬ constReg k ∧ ¬ protectedReg k:=by
  unfold off tab flags at h;unfold constReg protectedReg;omega
theorem flag_safe (k:Nat) (h:flagArea k) : ¬ constReg k ∧ ¬ protectedReg k:=by
  unfold flagArea tab flags at h;unfold constReg protectedReg;omega
theorem z15_spec (h:Regs s.M) (ha:rd s.M 5300=toWord (flags+i)) (hi:i<84192) :
    let u:=step I Dual.z15 s
    Shift s.M u.M (fun k => k=5300∨k=flags+i)∧rd u.M (flags+i)=0 ∧
      rd u.M 5300=toWord (flags+(i+1)):=by
  obtain ⟨h1,hx⟩:=save (I:=I) h (by decide) (by decide:256≤3015) ha
    (by unfold flags;exact Bounds.step (by decide)) (by unfold flags;lia)
  obtain ⟨h2,hy⟩:=inc_spec (I:=I) h1.ok (by unfold tmp;decide)
    ((h1.frame _ (by decide) (by unfold flags;exact Bounds.before (by decide))).trans ha)
  unfold step
  rw [flat_eq,show flat Dual.z15=[.store 5300 3015] ++ [inc 5300] from rfl,append]
  refine ⟨h1.merge h2 (by intro;lia),?_,?_⟩
  · rw [h2.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold flags;exact Bounds.after (by decide)),hx,h.zero]
  · rw [hy,Nat.add_assoc]
def clearFlags:Op := .repeatK 201 5321 84192 Dual.z15
theorem clear_spec (h:Regs s.M) (ha:rd s.M 5300=toWord flags)
    (hn:rd s.M 5321=toWord 84192) :
    let u:=step I clearFlags s
    Shift s.M u.M off ∧ ∀ i,i<84192→ rd u.M (flags+i)=0:=by
  let R:=fun i M => rd M 5300=toWord (flags+i) ∧ ∀ j,j < i→ rd M (flags+j)=0
  have h0:R 0 s.M:=⟨ha,fun _ h => by lia⟩
  have hm (i M N) (hx:R i M) (hf:Tiny.Pres M N):R i N :=
    ⟨(hf _ (by decide)).trans hx.1,fun j hj => (hf _ (by unfold flags;exact Bounds.step (by decide))).trans (hx.2 _ hj)⟩
  have go (i:Nat) (u:St) (hi:i<84192) (hu:Regs u.M) (_:Keep s.M u.M off)
      (hr:R i u.M):Shift u.M (step I Dual.z15 u).M off∧R (i+1) (step I Dual.z15 u).M:=by
    obtain ⟨h1,hx,hy⟩:=z15_spec (I:=I) hu hr.1 hi
    refine ⟨⟨h1.ok,h1.frame.simple (by unfold off tab;intro;lia)⟩,hy,?_⟩
    intro j hj
    by_cases he:j=i
    · subst j;exact hx
    rw [h1.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold flags;lia),hr.2 j (by lia)]
  obtain ⟨h1,_,hx⟩:=collect (I:=I) (c:=201) h (by decide) (by decide) (by decide)
    le_rfl (by decide) hn off_safe Dual.z15 R h0 hm go
  exact ⟨h1,hx⟩
def setFlag:Code:=[plus 5302 5304 6052] ++ [.store 5302 3006]
def tick (n i:Nat):=i=5302∨i=flags+n
theorem setFlag_spec (h:Regs s.M) (hx:rd s.M 5304=toWord flags)
    (ha:rd s.M 6052=toWord n) (hn:n<84192) :
    let u:=run I setFlag s
    Shift s.M u.M (tick n)∧rd u.M (flags+n)=1:=by
  obtain ⟨h1,he⟩:=plus_spec (I:=I) (d:=5302) h.toGood (by unfold tmp;decide) hx ha
  obtain ⟨h2,hy⟩:=save (I:=I) (regs h h1 (by unfold small;intro;lia)) (by decide)
    (by decide:256≤3006) he (by unfold flags;exact Bounds.step (by decide)) (by unfold flags;lia)
  rw [setFlag,append]
  exact ⟨h1.merge h2 (fun _ e => e),hy.trans h1.ok.one⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackFlags
section SourceV15RestorePackTick
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def tagSet (n i:Nat):=i=6018∨tick n i
def writeSet (n i:Nat):=i=5300∨i=6052∨tagSet n i
def eligible (filter:Bool) (n:Nat):=filter=false∨n<68090
def tag (f:Bool):Code:=if f then [op .ltu 6018 6052 6003] ++ [.branch 6018 Dual.z16 Dual.z2]
  else setFlag
theorem tag_spec (f:Bool) (h:Regs s.M) (hx:rd s.M 5304=toWord flags)
    (ha:rd s.M 6052=toWord n) (hn:n<84192) (hz:rd s.M 6003=toWord 68090) :
    let u:=run I (tag f) s
    Shift s.M u.M (tagSet n) ∧
      (rd u.M (flags+n)=0↔rd s.M (flags+n)=0 ∧ ¬eligible f n):=by
  cases f
  · obtain ⟨h1,he⟩:=setFlag_spec (I:=I) h hx ha hn
    rw [tag,ite_eq_right (by decide)]
    refine ⟨⟨h1.ok,h1.frame.simple (fun i hi => .inr hi)⟩,?_⟩
    simp [he,eligible]
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (a:=6052) (b:=6003) (d:=6018) .ltu h.toGood (by unfold tmp;decide)
  have hlt:toWord n < toWord 68090↔n<68090:=by
    change (toWord n).toNat < (toWord 68090).toNat↔_
    rw [toNat_toWord (Nat.lt_trans hn (by decide)),toNat_toWord (by decide)]
  have hp:=h.via h1 (by unfold constReg;intro;lia)
  have he':rd (run I [op .ltu 6018 6052 6003] s).M 6018=0↔68090≤n:=by
    simp [he,ha,hz,XOp.eval,hlt]
  rw [tag,ite_eq_left rfl,append]
  rw [show ∀ t,run I [.branch 6018 Dual.z16 Dual.z2] t =
      (if rd t.M 6018=0 then semXIR I Dual.z2.ir t else semXIR I Dual.z16.ir t)
      from fun _ => by simp only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR]]
  split
  · rename_i hzero
    have hj:=he'.mp hzero
    dsimp only
    rw [Tiny.empty_eq hp.ready]
    refine ⟨⟨h1.ok,h1.frame.simple (fun i hi => .inl hi)⟩,?_⟩
    rw [h1.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold flags;exact Bounds.after (by decide))]
    simp [eligible,Nat.not_lt.mpr hj]
  · rename_i hnon
    have hj:=lt_of_not_ge (mt he'.mpr hnon)
    obtain ⟨h2,hv⟩:=setFlag_spec (I:=I) hp ((h1.frame _ (by decide) (by decide)).trans hx)
      ((h1.frame _ (by decide) (by decide)).trans ha) hn
    rw [flat_eq,show flat Dual.z16=setFlag from rfl]
    refine ⟨h1.merge h2 (fun i hi => hi),?_⟩
    simp [eligible,hv,hj]
def loopOp (f:Bool):=if f then Dual.z17 else Dual.z18
theorem loop_flat (f:Bool):flat (loopOp f)=[.load 6052 5300] ++ [inc 5300] ++ tag f:=by
  cases f <;> rfl
theorem loop_spec (f:Bool) (h:Regs s.M) (hx:rd s.M 5304=toWord flags)
    (ha:rd s.M 5300=toWord a) (hn:rd s.M a=toWord n) (hu:a<2^34)
    (hl:n < 84192) (hz:rd s.M 6003=toWord 68090) :
    let u:=step I (loopOp f) s
    Shift s.M u.M (writeSet n)∧rd u.M 5300=toWord (a+1) ∧
      (rd u.M (flags+n)=0↔rd s.M (flags+n)=0 ∧ ¬eligible f n):=by
  obtain ⟨h1,he⟩:=get_spec (I:=I) (d:=6052) h.toGood (by unfold tmp;decide) ha hu
  obtain ⟨h2,hy⟩:=inc_spec (I:=I) h1.ok (by unfold tmp;decide) ((h1.frame _ (by decide) (by decide)).trans ha)
  have h12:=h1.merge h2 (Y:=fun i => i=6052∨i=5300) (fun _ h => h)
  obtain ⟨h3,hv⟩:=tag_spec (I:=I) f (regs h h12 (by unfold small;intro;lia))
    ((h12.frame _ (by decide) (by decide)).trans hx) ((h2.frame _ (by decide) (by decide)).trans (he.trans hn))
    hl ((h12.frame _ (by decide) (by decide)).trans hz)
  unfold step
  rw [flat_eq,loop_flat,append,append]
  refine ⟨h12.merge h3 (by unfold writeSet;intro;tauto),?_,?_⟩
  · exact (h3.frame _ (by decide) (by unfold tagSet tick flags;lia)).trans hy
  · rw [hv,h12.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold flags;lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackTick
section SourceV15RestorePackVisit
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def visit (f:Bool) (n:Nat):=Op.repeatK 201 5321 n (loopOp f)
def Hit (f:Bool) (r:Nat→Nat) (j i:Nat):=(∃ x,x < j∧r x=i)∧eligible f i
def Visiting (M:Mem) (f:Bool) (r:Nat→Nat) (a j:Nat) (N:Mem):Prop :=
  rd N 5300=toWord (a+j) ∧ ∀ i,i < 84192 →
   (rd N (flags+i)=0↔rd M (flags+i)=0 ∧ ¬Hit f r j i)
theorem visit_spec (f:Bool) (r:Nat→Nat) (h:Regs s.M)
    (hx:rd s.M 5304=toWord flags) (ha:rd s.M 5300=toWord a)
    (hz:rd s.M 6003=toWord 68090) (hn:rd s.M 5321=toWord n)
    (hn':n≤k) (hk:k<2^64) (hl:65536≤a) (hu:a+n≤flags∨flags+84192≤a)
    (hb:a+n≤2^34) (hs : ∀ j,j<n→ rd s.M (a+j)=toWord (r j)∧r j<84192) :
    let u:=step I (visit f k) s
    Shift s.M u.M flagArea ∧ ∀ i,i < 84192 →
     (rd u.M (flags+i)=0↔rd s.M (flags+i)=0 ∧ ¬Hit f r n i):=by
  have h0:Visiting s.M f r a 0 s.M:=⟨ha,by intro i _;simp [Hit]⟩
  have hm (j M N) (hv:Visiting s.M f r a j M) (hf:Tiny.Pres M N) :
      Visiting s.M f r a j N:=by
    refine ⟨(hf _ (by decide)).trans hv.1,?_⟩
    intro i hi
    rw [hf _ (by unfold flags;exact Bounds.step (by decide)),hv.2 i hi]
  have go (j:Nat) (u:St) (hj:j < n) (hg:Regs u.M)
      (hf:Keep s.M u.M flagArea) (hr:Visiting s.M f r a j u.M) :
      Shift u.M (step I (loopOp f) u).M flagArea∧Visiting s.M f r a (j+1) (step I (loopOp f) u).M:=by
    obtain ⟨hh,hj'⟩:=hs j hj
    have hv:=(hf (a+j) (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold flagArea tab;lia)).trans hh
    obtain ⟨h1,he,he'⟩:=loop_spec (I:=I) f hg
      ((hf _ (by decide) (by unfold flagArea tab flags;decide)).trans hx) hr.1
      hv (by lia) hj' ((hf _ (by decide) (by unfold flagArea tab flags;decide)).trans hz)
    refine ⟨⟨h1.ok,h1.frame.simple (by unfold writeSet tagSet tick flagArea tab;intro;lia)⟩,
      he.trans (by rw [Nat.add_assoc]),?_⟩
    intro i hi
    have heq:Hit f r (j+1) i↔Hit f r j i∨(r j=i∧eligible f i):=by
      unfold Hit
      constructor
      · rintro ⟨⟨l,hl,he⟩,e⟩
        by_cases he':l=j
        · subst l;exact .inr ⟨he,e⟩
        · exact .inl ⟨⟨l,by lia,he⟩,e⟩
      · rintro (⟨⟨l,hl,he⟩,e⟩|⟨he,e⟩)
        · exact ⟨⟨l,Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _),he⟩,e⟩
        · exact ⟨⟨j,Nat.lt_succ_self _,he⟩,e⟩
    rw [heq]
    by_cases hi':r j=i
    · subst i
      rw [he',hr.2 _ hj'];tauto
    rw [h1.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold writeSet tagSet tick flags;lia),hr.2 i hi]
    tauto
  obtain ⟨hh,_,hx⟩:=collect (I:=I) (c:=201) h (by decide) (by decide) (by decide)
    hn' hk hn flag_safe (loopOp f) (Visiting s.M f r a) h0 hm go
  exact ⟨hh,hx⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackVisit
section SourceV15RestorePackTransfer
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def transfer (f:Bool):=many (fun _ => piece f)
def region (a n i:Nat):=i=6052∨i=5316∨i=5317∨a≤ i∧i < a+n
theorem transfer_spec (f:Bool) (h:Regs s.M) (ha:rd s.M 5316=toWord a)
    (hb:rd s.M 5317=toWord b) (hl:65536≤a) (hu:a+n≤2^34) (hl':65536≤b)
    (hh:b+n≤2^34) (hs:a+n≤b∨b+n≤a) :
    let u:=run I (transfer f n) s
    Shift s.M u.M (region b n)∧rd u.M 5316=toWord (a+count f n) ∧
      rd u.M 5317=toWord (b+n) ∧ ∀ i,i<n→ rd u.M (b+i)=(if f then rd s.M (a+i) else 0):=by
  induction n with
  | zero =>
    rw [show run I (transfer f 0) s=s by simp [transfer,many,run]]
    exact ⟨⟨h.toGood,fun _ _ _ => rfl⟩,by simpa [count] using ha,hb,fun _ h => by lia⟩
  | succ n ih =>
    obtain ⟨h1,hx,hy,hz⟩:=ih (by lia) (by lia) (by lia)
    obtain ⟨h2,hx',hy',hz'⟩:=piece_spec (I:=I) f
      (h.via h1 (by unfold region constReg;intro;lia)) hx hy
      (by unfold count;split <;> lia) (Bounds.step hl') (by lia)
    rw [show transfer f (n+1)=transfer f n ++ piece f from rfl,append]
    refine ⟨h1.merge h2 (by unfold cell region;intro;lia),?_,?_,?_⟩
    · rw [hx',Nat.add_assoc,show count f n + count f 1=count f (n+1) by cases f <;>rfl]
    · rw [hy',Nat.add_assoc]
    · intro i hi
      by_cases he:i=n
      · subst i;rw [hz'];cases f
        · rfl
        · exact h1.frame (a+n) (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold region;lia)
      exact (h2.frame _ (Nat.le_trans (by decide) (Bounds.step hl')) (by unfold cell;lia)).trans (hz i (by lia))
theorem transfer_row (f:Bool) (h:Regs s.M) (ha:rd s.M 5316=toWord a)
    (hb:rd s.M 5317=toWord b) (hl:65536≤a) (hu:a+12≤2^34) (hl':65536≤b)
    (hh:b+12≤2^34) (hs:a+12≤b∨b+12≤a) (hv:f=true→Row s.M a v) :
    let u:=run I (transfer f 12) s
    Shift s.M u.M (region b 12)∧rd u.M 5316=toWord (a+count f 12) ∧
      rd u.M 5317=toWord (b+12)∧Row u.M b (if f then v else 0):=by
  obtain ⟨h1,hx,hy,hz⟩:=transfer_spec (I:=I) f h ha hb hl hu hl' hh hs
  refine ⟨h1,hx,hy,?_⟩
  intro j
  rw [hz j.val j.isLt]
  cases f
  · exact read_zero
  · exact hv rfl j
theorem z20_flat:flat Dual.z20=transfer true 12:=rfl
theorem z22_flat:flat Dual.z22=transfer false 12:=rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackTransfer
section SourceV15RestorePackRoute
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def route (d:Nat):Code:=[.load 6052 5300] ++ [inc 5300] ++
  [op .mul d 6052 5212] ++ [plus d d 5304]
theorem route_spec (h:Good s.M) (hd:d=5316∨d=5317) (ha:rd s.M 5300=toWord a)
    (_hl:65536≤a) (hu:a<2^34) (hb:rd s.M 5304=toWord b) (hn:rd s.M a=toWord n) :
    let u:=run I (route d) s
    Shift s.M u.M (fun k => k=5300∨k=6052∨k=d) ∧
      rd u.M 5300=toWord (a+1)∧rd u.M d=toWord (b+12*n):=by
  obtain ⟨h1,hx⟩:=get_spec (I:=I) (d:=6052) h (by unfold tmp;decide) ha hu
  obtain ⟨h2,hy⟩:=inc_spec (I:=I) h1.ok (by unfold tmp;decide)
    ((h1.frame _ (by decide) (by decide)).trans ha)
  obtain ⟨h3,hz⟩:=prim_spec (I:=I) (d:=d) (a:=6052) (b:=5212) .mul h2.ok (by unfold tmp;lia)
  obtain ⟨h4,hw⟩:=prim_spec (I:=I) (d:=d) (a:=d) (b:=5304) .add h3.ok (by unfold tmp;lia)
  have hg:=h1.merge h2 (Y:=fun k => k=6052∨k=5300) (fun _ h => h)
  have hh:=h3.merge h4 (Y:=fun k => k=d) (fun _ h => h.elim id id)
  rw [route,append,append,append,plus]
  refine ⟨hg.merge hh (by intro;lia),(hh.frame _ (by decide) (by lia)).trans hy,?_⟩
  rw [hw,hz,h2.frame 6052 (by decide) (by decide),hx,hn,h2.ok.width,
    h3.frame _ (by decide) (by rintro rfl;revert hd;decide),hg.frame _ (by decide) (by decide),hb]
  exact mulptr n 12 b
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackRoute
section SourceV15RestorePackIndex
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
theorem z26_flat:flat Dual.z26=route 5316 ++ transfer true 12:=rfl
theorem z31_flat:flat Dual.z31=route 5317 ++ transfer true 12:=rfl
def scatterOne (a i:Nat):=i=5300∨region a 12 i
theorem z26_spec (h:Regs s.M)
    (hi:rd s.M 5300=toWord a) (hl:65536≤a) (hu:a<2^34)
    (hd:rd s.M 5304=toWord ds) (hn:rd s.M a=toWord n) (hn':n<68096)
    (ho:rd s.M 5317=toWord (base+12*i)) (hi':i<68096)
    (hv:Row s.M (ds+12*n) v) :
    let u:=step I Dual.z26 s
    Shift s.M u.M (scatterOne (base+12*i))∧rd u.M 5300=toWord (a+1) ∧
      rd u.M 5317=toWord (base+12*(i+1))∧Row u.M (base+12*i) v:=by
  obtain ⟨h1,hx,hy⟩:=route_spec (I:=I) h.toGood (.inl rfl) hi hl hu hd hn
  obtain ⟨h2,_,hw,hz⟩:=transfer_row (I:=I) true (regs h h1 (by unfold small;intro;lia))
    hy ((h1.frame _ (by decide) (by decide)).trans ho)
    (by unfold ds;exact Bounds.step (by decide)) (by unfold ds;lia) (by unfold base;exact Bounds.step (by decide))
    (by unfold base;lia) (by unfold base ds;lia)
    (v:=v) (fun _ => hv.move (fun i hi _ => by unfold ds at hi;exact h1.frame _ (by lia) (by lia)))
  unfold step
  rw [flat_eq,z26_flat,append]
  refine ⟨h1.merge h2 (by unfold scatterOne region;intro;lia),
    (h2.frame _ (by decide) (by unfold region base;lia)).trans hx,?_,hz⟩
  rw [hw,show base+12*(i+1)=base+12*i+12 by lia]
theorem z31_spec (h:Regs s.M)
    (hi:rd s.M 5300=toWord a) (hl:65536≤a) (hu:a<2^34)
    (hd:rd s.M 5304=toWord ds) (hn:rd s.M a=toWord n) (hn':n<68096)
    (ho:rd s.M 5316=toWord (base+12*i)) (hi':i<68096)
    (hv:Row s.M (base+12*i) v) :
    let u:=step I Dual.z31 s
    Shift s.M u.M (scatterOne (ds+12*n))∧rd u.M 5300=toWord (a+1) ∧
      rd u.M 5316=toWord (base+12*(i+1))∧Row u.M (ds+12*n) v:=by
  obtain ⟨h1,hx,hy⟩:=route_spec (I:=I) h.toGood (.inr rfl) hi hl hu hd hn
  obtain ⟨h2,hw,_,hz⟩:=transfer_row (I:=I) true (regs h h1 (by unfold small;intro;lia))
    ((h1.frame _ (by decide) (by decide)).trans ho) hy
    (by unfold base;exact Bounds.step (by decide)) (by unfold base;lia) (by unfold ds;exact Bounds.step (by decide))
    (by unfold ds;lia) (by unfold base ds;lia)
    (v:=v) (fun _ => hv.move (fun i hi _ => by unfold base at hi;exact h1.frame _ (by lia) (by lia)))
  unfold step
  rw [flat_eq,z31_flat,append]
  refine ⟨h1.merge h2 (by unfold scatterOne region;intro;lia),
    (h2.frame _ (by decide) (by unfold region ds;lia)).trans hx,?_,hz⟩
  rw [hw,count,ite_eq_left rfl,show base+12*(i+1)=base+12*i+12 by lia]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackIndex
section SourceV15RestorePackGather
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {V:Top→Cure.Vec}
def lastTop (i:Fin 2560):Top:=⟨65536+i.val,by omega⟩
def firstTop (i:Fin 65536):Top:=⟨i.val,by lia⟩
def tail:=base+12*65536
def stage (i:Nat):=i=5300∨i=6052∨i=5316∨i=5317
def outTail (i:Nat):=stage i∨tail≤ i∧i < tail+12*2560
def gather:Op := .repeatK 201 5321 2560 Dual.z26
structure Gather (τ:Perm) (V:Top→Cure.Vec) (j:Nat) (M:Mem):Prop where
  src:rd M 5300=toWord (ids+(65536+j))
  dst:rd M 5317=toWord (base+12*(65536+j))
  rows : ∀ i:Fin 2560,i.val < j→Row M (base+12*(65536+i.val)) (V (τ (lastTop i)))
theorem Gather.move (h:Gather τ V j M) (hf:Tiny.Pres M N):Gather τ V j N :=
  ⟨(hf _ (by decide)).trans h.src,(hf _ (by decide)).trans h.dst,
   fun i hi => (h.rows i hi).move (fun k hk _ => hf _ (by unfold base at hk;lia))⟩
theorem gather_spec (h:Regs s.M) (ha:IDs s.M τ)
    (hv : ∀ i:Fin 2560,Row s.M (ds+12*(τ (lastTop i)).val) (V (τ (lastTop i))))
    (hy:rd s.M 5300=toWord (ids+65536)) (hd:rd s.M 5304=toWord ds)
    (hz:rd s.M 5317=toWord tail) (hn:rd s.M 5321=toWord 2560) :
    let u:=step I gather s
    Shift s.M u.M (outTail) ∧
       ∀ i:Fin 2560,Row u.M (base+12*(65536+i.val)) (V (τ (lastTop i))):=by
  have h0:Gather τ V 0 s.M:=⟨hy,hz,by intro i hi;lia⟩
  have go (j:Nat) (u:St) (hj:j < 2560) (hu:Regs u.M)
      (hf:Keep s.M u.M (outTail)) (hr:Gather τ V j u.M) :
      Shift u.M (step I Dual.z26 u).M (outTail)∧Gather τ V (j+1) (step I Dual.z26 u).M:=by
    let i:Fin 2560:=⟨j,hj⟩
    have hf0 (k:Nat) (hk:65536≤k) (hs:k < tail∨tail+12*2560≤k) :=
      hf k (Nat.le_trans (by decide) hk) (by unfold outTail stage;lia)
    have hx:rd u.M (ids+(65536+j))=toWord (τ (lastTop i)).val :=
      (hf0 _ (by unfold ids;exact Bounds.step (by decide)) (by unfold ids tail base;lia)).trans (ha (lastTop i))
    obtain ⟨h1,he1,he2,he3⟩:=z26_spec (I:=I) hu hr.src (by unfold ids;exact Bounds.step (by decide))
      (by unfold ids;lia) ((hf _ (by decide) (by unfold outTail stage tail base;decide)).trans hd)
      hx (Fin.isLt _) hr.dst (by lia) ((hv i).move fun k hk _ =>
        hf0 _ (by unfold ds at hk;lia) (by unfold ds at hk;unfold tail base;lia))
    refine ⟨⟨h1.ok,h1.frame.simple (by unfold scatterOne region outTail stage tail;intro;omega)⟩,?_,?_,?_⟩
    · rw [he1,Nat.add_assoc ids,Nat.add_assoc]
    · rw [he2,Nat.add_assoc]
    intro l hl
    by_cases he:l.val=j
    · have hel:l=i:=Fin.ext he
      subst l;exact he3
    exact (hr.rows l (by lia)).move (fun k hk hk' => h1.frame _ (by unfold base at hk;lia)
      (by unfold base at hk hk';unfold scatterOne region base;lia))
  obtain ⟨h1,h2⟩:=collect (I:=I) (c:=201) h (by decide) (by decide) (by decide) le_rfl
    (by decide) hn (W:=outTail) (by unfold outTail stage constReg protectedReg tail base;intro;omega)
    Dual.z26 (Gather τ V) h0 (fun _ _ _ h e => h.move e) go
  exact ⟨h1,fun i => h2.rows i i.isLt⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackGather
section SourceV15RestorePackScatter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {V:Fin 65536→Cure.Vec}
def scatter:Op := .repeatK 201 5321 65536 Dual.z31
def swrite (τ:Perm) (k:Nat):=stage k ∨
  ∃ i:Fin 65536,ds+12*(τ (firstTop i)).val≤k∧k < ds+12*(τ (firstTop i)).val+12
theorem scatter_safe (τ:Perm) (i:Nat) (hi:swrite τ i) : ¬constReg i ∧ ¬protectedReg i:=by
  rcases hi with h|⟨j,h,_⟩
  · unfold stage at h;unfold constReg protectedReg;omega
  · unfold ds at h;unfold constReg protectedReg;omega
structure Scatter (τ:Perm) (V:Fin 65536→Cure.Vec) (j:Nat) (M:Mem):Prop where
  src:rd M 5300=toWord (ids+j)
  dst:rd M 5316=toWord (base+12*j)
  rows : ∀ i:Fin 65536,i.val < j→Row M (ds+12*(τ (firstTop i)).val) (V i)
theorem Scatter.move (h:Scatter τ V j M) (hf:Tiny.Pres M N):Scatter τ V j N :=
  ⟨(hf _ (by decide)).trans h.src,(hf _ (by decide)).trans h.dst,
   fun i hi => (h.rows i hi).move (fun k hk _ => hf _ (by unfold ds at hk;lia))⟩
theorem scatter_spec (h:Regs s.M) (ha:IDs s.M τ)
    (hv : ∀ i:Fin 65536,Row s.M (base+12*i.val) (V i))
    (hy:rd s.M 5300=toWord ids) (hd:rd s.M 5304=toWord ds)
    (hz:rd s.M 5316=toWord base) (hn:rd s.M 5321=toWord 65536) :
    let u:=step I scatter s
    Shift s.M u.M (swrite τ) ∧
       ∀ i:Fin 65536,Row u.M (ds+12*(τ (firstTop i)).val) (V i):=by
  have h0:Scatter τ V 0 s.M:=⟨hy,hz,by intro i hi;lia⟩
  have go (j:Nat) (u:St) (hj:j < 65536) (hu:Regs u.M)
      (hf:Keep s.M u.M (swrite τ)) (hr:Scatter τ V j u.M) :
      Shift u.M (step I Dual.z31 u).M (swrite τ)∧Scatter τ V (j+1) (step I Dual.z31 u).M:=by
    let i:Fin 65536:=⟨j,hj⟩
    have hf0 (k:Nat) (hk:65536≤k) (hs:k < ds):=hf k (Nat.le_trans (by decide) hk) (by
      rintro (h|⟨t,h,_⟩)
      · unfold stage at h;lia
      · lia)
    have hx:rd u.M (ids+j)=toWord (τ (firstTop i)).val :=
      (hf0 _ (by unfold ids;exact Bounds.step (by decide)) (by unfold ids ds;lia)).trans (ha (firstTop i))
    have hd':rd u.M 5304=toWord ds:=by
      exact (hf _ (by decide) (by
        rintro (h|⟨t,h,_⟩)
        · unfold stage at h;lia
        · unfold ds at h;lia)).trans hd
    obtain ⟨h1,he1,he2,he3⟩:=z31_spec (I:=I) hu hr.src (by unfold ids;exact Bounds.step (by decide))
      (by unfold ids;lia) hd' hx (Fin.isLt _) hr.dst (Nat.lt_trans hj (by decide))
      ((hv i).move fun k hk hk' => hf0 _ (by unfold base at hk;lia)
        (by unfold base at hk';unfold ds;lia))
    refine ⟨⟨h1.ok,h1.frame.simple ?_⟩,?_,he2,?_⟩
    · intro k hk
      rcases hk with h|h|h|h|h
      · left;unfold stage;exact .inl h
      · left;unfold stage;exact .inr (.inl h)
      · left;unfold stage;exact .inr (.inr (.inl h))
      · left;unfold stage;exact .inr (.inr (.inr h))
      · exact .inr ⟨i,h⟩
    · rw [he1,Nat.add_assoc]
    intro l hl
    by_cases he:l.val=j
    · have hel:l=i:=Fin.ext he
      subst l;exact he3
    have hn':(τ (firstTop l)).val≠(τ (firstTop i)).val:=by
      intro hx'
      exact he (congrArg Fin.val (τ.injective (Fin.ext hx')))
    exact (hr.rows l (by lia)).move (fun k hk hk' => h1.frame _ (by unfold ds at hk;lia)
      (by unfold ds at hk hk';unfold scatterOne region ds;lia))
  obtain ⟨h1,h2⟩:=collect (I:=I) (c:=201) h (by decide) (by decide) (by decide) le_rfl
    (by decide) hn (scatter_safe τ) Dual.z31 (Scatter τ V) h0 (fun _ _ _ h e => h.move e) go
  exact ⟨h1,fun i => h2.rows i i.isLt⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackScatter
section SourceV15RestorePackRouteAll
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {V:Top→Cure.Vec} {Y:Fin 65536→Cure.Vec}
def gatherInit:Op := .block [.op .add 5300 6004 6002,.const 5304 9942597632,
      .const 5317 9939189760,.const 5321 2560]
def scatterInit:Op := .block [.op .xor 5300 6004 3015,.const 5304 9942597632,
      .const 5316 9938403328,.const 5321 65536]
def gatherAll:Op := .seq gatherInit gather
def scatterAll:Op := .seq scatterInit scatter
def regsOnly (i:Nat):=5300≤ i∧i≤5321
def scatterArea (τ:Perm) (i:Nat):=regsOnly i∨swrite τ i
theorem gatherInit_spec (h:Regs s.M) (hi:rd s.M 6004=toWord ids) :
    let u:=step I gatherInit s
    Shift s.M u.M regsOnly∧rd u.M 5300=toWord (ids+65536)∧rd u.M 5304=toWord ds ∧
      rd u.M 5317=toWord tail∧rd u.M 5321=toWord 2560:=by
  have hs:=h.room
  unfold step
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show semXIR I gatherInit.ir s=run I [gatherInit] s by simp [run]]
    apply shifted h.toGood (by decide)
    · intro i _ hn;unfold regsOnly at hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,gatherInit,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold regsOnly protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [gatherInit,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  · rw [hi,h.dim];exact toWord_add ..
  all_goals rfl
theorem scatterInit_spec (h:Regs s.M) (hi:rd s.M 6004=toWord ids) :
    let u:=step I scatterInit s
    Shift s.M u.M regsOnly∧rd u.M 5300=toWord ids∧rd u.M 5304=toWord ds ∧
      rd u.M 5316=toWord base∧rd u.M 5321=toWord 65536:=by
  have hs:=h.room
  unfold step
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show semXIR I scatterInit.ir s=run I [scatterInit] s by simp [run]]
    apply shifted h.toGood (by decide)
    · intro i _ hn;unfold regsOnly at hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,scatterInit,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold regsOnly protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [scatterInit,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  · rw [hi,h.zero];exact BitVec.xor_zero
  all_goals rfl
theorem IDs.move (ha:IDs M τ) (hf : ∀ i,ids≤ i→i < ids+68096→ rd N i=rd M i) :
    IDs N τ:=fun i => (hf _ (Nat.le_add_right _ _) (by lia)).trans (ha i)
theorem gatherAll_spec (h:Regs s.M) (hi:rd s.M 6004=toWord ids) (ha:IDs s.M τ)
    (hv : ∀ i:Fin 2560,Row s.M (ds+12*(τ (lastTop i)).val) (V (τ (lastTop i)))) :
    let u:=step I gatherAll s
    Shift s.M u.M (frame tail 2560) ∧
       ∀ i:Fin 2560,Row u.M (base+12*(65536+i.val)) (V (τ (lastTop i))):=by
  obtain ⟨h1,hy,hd,hz,hn⟩:=gatherInit_spec (I:=I) h hi
  have hg:=regs h h1 (by unfold regsOnly small;intro;lia)
  have hf (i:Nat) (hi:65536≤ i):=h1.frame i (Nat.le_trans (by decide) hi) (by unfold regsOnly;lia)
  obtain ⟨h2,hx⟩:=gather_spec (I:=I) (V:=V) hg (ha.move fun i hk _ => hf _ (by unfold ids at hk;exact Nat.le_trans (by decide) hk))
    (fun i => (hv i).move fun j hj _ => hf _ (by unfold ds at hj;lia)) hy hd hz hn
  unfold step at *
  rw [gatherAll,Op.ir,semXIR_seq]
  exact ⟨h1.merge h2 (by unfold regsOnly frame small outTail stage;intro;lia),hx⟩
theorem scatterAll_spec (h:Regs s.M) (hi:rd s.M 6004=toWord ids) (ha:IDs s.M τ)
    (hv : ∀ i:Fin 65536,Row s.M (base+12*i.val) (Y i)) :
    let u:=step I scatterAll s
    Shift s.M u.M (scatterArea τ) ∧
       ∀ i:Fin 65536,Row u.M (ds+12*(τ (firstTop i)).val) (Y i):=by
  obtain ⟨h1,hy,hd,hz,hn⟩:=scatterInit_spec (I:=I) h hi
  have hg:=regs h h1 (by unfold regsOnly small;intro;lia)
  have hf (i:Nat) (hi:65536≤ i):=h1.frame i (Nat.le_trans (by decide) hi) (by unfold regsOnly;lia)
  obtain ⟨h2,hx⟩:=scatter_spec (I:=I) hg (ha.move fun i hk _ => hf _ (by unfold ids at hk;exact Nat.le_trans (by decide) hk))
    (fun i => (hv i).move fun j hj _ => hf _ (by unfold base at hj;lia)) hy hd hz hn
  unfold step at *
  rw [scatterAll,Op.ir,semXIR_seq]
  exact ⟨h1.merge h2 (fun _ hi => hi),hx⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackRouteAll
section SourceV15RestorePackStart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def clearStart:Op := .block [.const 5300 9936306176,.const 5321 84192]
def topStart:Op := .block [.const 5304 9936306176,.op .add 5300 6004 6002,.op .sub 5321 6001 6002]
def heldStart:Op := .block [.const 5300 9940500480,.op .add 5300 5300 6115,.op .sub 5321 6309 6115]
def weightsStart:Op := .block [.const 5300 9936306176,.const 5316 9126805504,.const 5317 9942597632,.const 5321 84192]
theorem weightsStart_spec (h:Regs s.M) :
    let u:=step I weightsStart s
    Shift s.M u.M regsOnly∧rd u.M 5300=toWord flags∧rd u.M 5316=toWord labels∧rd u.M 5317=toWord ds∧rd u.M 5321=toWord 84192:=by
  have hs:=h.room
  unfold step
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show semXIR I weightsStart.ir s=run I [weightsStart] s by simp [run]]
    apply shifted h.toGood (by decide)
    · intro i _ hn;unfold regsOnly at hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,weightsStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold regsOnly protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [weightsStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  all_goals rfl
theorem clearStart_spec (h:Regs s.M) :
    let u:=step I clearStart s
    Shift s.M u.M regsOnly∧rd u.M 5300=toWord flags∧rd u.M 5321=toWord 84192:=by
  have hs:=h.room
  unfold step
  refine ⟨?_,?_,?_⟩
  · rw [show semXIR I clearStart.ir s=run I [clearStart] s by simp [run]]
    apply shifted h.toGood (by decide)
    · intro i _ hn;unfold regsOnly at hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,clearStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold regsOnly protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [clearStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  all_goals rfl
theorem topStart_spec (h:Regs s.M) (hi:rd s.M 6004=toWord ids) :
    let u:=step I topStart s
    Shift s.M u.M regsOnly∧rd u.M 5304=toWord flags∧rd u.M 5300=toWord (ids+65536)∧rd u.M 5321=toWord 2560:=by
  have hs:=h.room
  unfold step
  refine ⟨?_,?_,?_,?_⟩
  · rw [show semXIR I topStart.ir s=run I [topStart] s by simp [run]]
    apply shifted h.toGood (by decide)
    · intro i _ hn;unfold regsOnly at hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,topStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold regsOnly protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [topStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  · rfl
  · rw [hi,h.dim];exact toWord_add ..
  · rw [h.goals,h.dim];rfl
theorem heldStart_spec (h:Regs s.M) (hn:rd s.M 6115=toWord c) (hc:c≤6) :
    let u:=step I heldStart s
    Shift s.M u.M regsOnly∧rd u.M 5300=toWord (order+c)∧rd u.M 5321=toWord (16096-c):=by
  have hs:=h.room
  unfold step
  refine ⟨?_,?_,?_⟩
  · rw [show semXIR I heldStart.ir s=run I [heldStart] s by simp [run]]
    apply shifted h.toGood (by decide)
    · intro i _ hn;unfold regsOnly at hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,heldStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold regsOnly protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [heldStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  · rw [hn];exact toWord_add ..
  · rw [h.held,hn];exact sub_toWord (by decide) (Nat.le_trans hc (by decide))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackStart
section SourceV15RestorePackSelect
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {σ:Tiny.Order}
def TopHit (τ:Perm) (i:Nat):=(∃ p:Top,65536≤p.val∧(τ p).val=i)∧i<68090
def HeldHit (σ:Tiny.Order) (c i:Nat) :=
  ∃ p:Tiny.Idx,c≤p.val∧68096+(σ p).val=i
def selected (τ:Perm) (σ:Tiny.Order) (c i:Nat):=TopHit τ i∨HeldHit σ c i
def topMap (τ:Perm) (j:Nat):=if h:65536+j<68096 then (τ ⟨65536+j,h⟩).val else 0
def heldMap (σ:Tiny.Order) (c j:Nat):=if h:c+j<16096 then 68096+(σ ⟨c+j,h⟩).val else 0
theorem hit_top (τ:Perm) (i:Nat):Hit true (topMap τ) 2560 i↔TopHit τ i:=by
  constructor
  · rintro ⟨⟨j,hj,he⟩,e⟩
    rw [topMap,dite_eq_left (by omega)] at he
    exact ⟨⟨⟨65536+j,by omega⟩,by simp,he⟩,e.resolve_left (by decide)⟩
  · rintro ⟨⟨p,hl,he⟩,e⟩
    refine ⟨⟨p.val-65536,by omega,?_⟩,.inr e⟩
    rw [topMap,dite_eq_left (by omega),show (⟨65536+(p.val-65536),by omega⟩:Top)=p by
      apply Fin.ext;simp [Nat.add_sub_of_le hl],he]
theorem hit_hold (σ:Tiny.Order) (c i:Nat) :
    Hit false (heldMap σ c) (16096-c) i↔HeldHit σ c i:=by
  constructor
  · rintro ⟨⟨j,hj,he⟩,_⟩
    rw [heldMap,dite_eq_left (by omega)] at he
    exact ⟨⟨c+j,by omega⟩,by simp,he⟩
  · rintro ⟨p,hl,he⟩
    refine ⟨⟨p.val-c,by omega,?_⟩,.inl rfl⟩
    rw [heldMap,dite_eq_left (by omega),show (⟨c+(p.val-c),by omega⟩:Tiny.Idx)=p by
      apply Fin.ext;simp [Nat.add_sub_of_le hl],he]
theorem topVisit_spec (h:Regs s.M) (ha:IDs s.M τ) (hx:rd s.M 5304=toWord flags)
    (hy:rd s.M 5300=toWord (ids+65536)) (hz:rd s.M 6003=toWord 68090)
    (hn:rd s.M 5321=toWord 2560) :
    let u:=step I (.repeatK 201 5321 2560 Dual.z17) s
    Shift s.M u.M flagArea ∧ ∀ i,i < 84192 →
     (rd u.M (flags+i)=0↔rd s.M (flags+i)=0 ∧ ¬TopHit τ i):=by
  obtain ⟨h1,he⟩:=visit_spec (I:=I) true (topMap τ) h hx hy hz hn le_rfl (by decide)
    (by unfold ids;decide) (by unfold ids flags;decide) (by unfold ids;decide) (by
      intro j hj
      rw [topMap,dite_eq_left (by omega),Nat.add_assoc]
      exact ⟨ha ⟨65536+j,by omega⟩,by omega⟩)
  exact ⟨h1,fun i hi => (he i hi).trans (by rw [hit_top])⟩
theorem heldVisit_spec (h:Regs s.M) (ha:Tiny.Labelled s.M σ) (hx:rd s.M 5304=toWord flags)
    (hy:rd s.M 5300=toWord (order+c)) (hz:rd s.M 6003=toWord 68090)
    (hn:rd s.M 5321=toWord (16096-c)) (hc:c≤6) :
    let u:=step I (.repeatK 201 5321 16096 Dual.z18) s
    Shift s.M u.M flagArea ∧ ∀ i,i < 84192 →
     (rd u.M (flags+i)=0↔rd s.M (flags+i)=0 ∧ ¬HeldHit σ c i):=by
  obtain ⟨h1,he⟩:=visit_spec (I:=I) false (heldMap σ c) h hx hy hz hn (k:=16096) (by omega)
    (by decide) (by unfold order;exact Bounds.step (by decide)) (by unfold order flags;exact .inr (Bounds.step (by decide))) (by unfold order;omega) (by
      intro j hj
      rw [heldMap,dite_eq_left (by omega),Nat.add_assoc]
      exact ⟨ha ⟨c+j,by omega⟩,by omega⟩)
  exact ⟨h1,fun i hi => (he i hi).trans (by rw [hit_hold])⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackSelect
section SourceV15RestorePackBits
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {σ:Tiny.Order}
def clear:Op := .seq clearStart clearFlags
def top:Op := .seq topStart (.repeatK 201 5321 2560 Dual.z17)
def held:Op := .seq heldStart (.repeatK 201 5321 16096 Dual.z18)
def flagOp:Op := .seq clear (.seq top held)
def area (i:Nat):=regsOnly i∨flagArea i
def Flagged (M:Mem) (P:Nat→Prop) := ∀ i,i<84192→(rd M (flags+i)=0 ↔ ¬P i)
theorem areasafe (i:Nat) (hi:area i) : ¬constReg i ∧ ¬protectedReg i:=by
  rcases hi with h|h
  · unfold regsOnly at h;unfold constReg protectedReg;omega
  · exact flag_safe _ h
theorem area_regs (h:Regs M) (hf:Shift M N area):Regs N :=
  h.via hf (fun i hi => (areasafe i hi).1)
theorem flags_ne (hf:Keep M N area) (i:Nat) (hi:65536≤ i)
    (hn:i < flags∨flags+84192≤ i):rd N i=rd M i :=
  hf _ (Nat.le_trans (by decide) hi) (by unfold area regsOnly flagArea tab;omega)
theorem held_5304 (t:St) (I:Array Word):rd (step I heldStart t).M 5304=rd t.M 5304:=by
  simp (disch:=decide) only [step,heldStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem work_spec (h:Regs s.M) (ha:IDs s.M τ) (hl:Tiny.Labelled s.M σ)
    (hi:rd s.M 6004=toWord ids) (hz:rd s.M 6003=toWord 68090)
    (hn:rd s.M 6115=toWord c) (hc:c≤6) :
    let u:=step I flagOp s
    Shift s.M u.M area∧Flagged u.M (selected τ σ c):=by
  obtain ⟨h1,hx,hy⟩:=clearStart_spec (I:=I) h
  obtain ⟨h2,hz'⟩:=clear_spec (I:=I) (regs h h1 (by unfold regsOnly small;intro;lia)) hx hy
  have h12:=h1.merge h2 (Y:=area) (by unfold area off flagArea;intro;tauto)
  have g:=area_regs h h12
  obtain ⟨h3,hr,hb,hk⟩:=topStart_spec (I:=I) g
    ((h12.frame _ (by decide) (by unfold area regsOnly flagArea tab flags;decide)).trans hi)
  have h13:=h12.merge h3 (Y:=area) (fun i hn => hn.elim id .inl)
  obtain ⟨h4,hq⟩:=topVisit_spec (I:=I) (area_regs h h13)
    (ha.move fun i hi he => by
      unfold ids at hi he
      exact flags_ne h13.frame _ (Nat.le_trans (by decide) hi) (by unfold flags;exact .inl (Nat.lt_trans he (by decide))))
    hr hb ((h13.frame _ (by decide) (by unfold area regsOnly flagArea tab flags;decide)).trans hz) hk
  have h14:=h13.merge h4 (Y:=area) (fun i hn => hn.elim id .inr)
  obtain ⟨h5,hm,hc'⟩:=heldStart_spec (I:=I) (area_regs h h14)
    ((h14.frame _ (by decide) (by unfold area regsOnly flagArea tab flags;decide)).trans hn) hc
  have h15:=h14.merge h5 (Y:=area) (fun i hn => hn.elim id .inl)
  obtain ⟨h6,hq'⟩:=heldVisit_spec (I:=I) (area_regs h h15)
    (hl.move fun i hi _ => by
      unfold Tiny.idbase at hi
      exact flags_ne h15.frame _ (Nat.le_trans (by decide) hi) (by unfold flags;exact .inr (Nat.le_trans (by decide) hi)))
    ((held_5304 _ I).trans
      ((h4.frame _ (by decide) (by unfold flagArea tab flags;decide)).trans hr))
    hm ((h15.frame _ (by decide) (by unfold area regsOnly flagArea tab flags;decide)).trans hz) hc' hc
  unfold step at *
  simp only [flagOp,clear,top,held,Op.ir,semXIR_seq] at hq hq' h5 ⊢
  refine ⟨h15.merge h6 (fun i hn => hn.elim id .inr),?_⟩
  intro i hi
  rw [hq' i hi,h5.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold regsOnly flags;lia),hq i hi,
    h3.frame _ (by unfold flags;exact Bounds.step (by decide)) (by unfold regsOnly flags;lia),hz' i hi,selected]
  tauto
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackBits
section SourceV15RestorePackSpread
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {P:Nat→Prop} {V:Nat→Cure.Vec}
def position (P:Nat→Prop) (i:Nat):=((Finset.range i).filter P).card
def atPos (P:Nat→Prop) (V:Nat→Cure.Vec) (i:Nat):Cure.Vec:=if P i then V i else 0
def Given (M:Mem) (P:Nat→Prop) (V:Nat→Cure.Vec) :=
  ∀ i,i<84192→P i→Row M (labels+12*position P i) (V i)
theorem pos_le (P:Nat→Prop) (i:Nat):position P i≤ i :=
  (Finset.card_filter_le _ _).trans (Finset.card_range i).le
theorem pos_add (P:Nat→Prop) (i:Nat) :
    position P (i+1)=position P i + if P i then 1 else 0:=by
  simp only [position,Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp
def spreadOne (a i:Nat):=i=5300∨i=5311∨region a 12 i
def spreadAll (i:Nat):=i=5300∨i=5311∨region ds (12*84192) i
theorem spread_safe (k:Nat) (h:spreadAll k) : ¬ constReg k ∧ ¬ protectedReg k:=by
  unfold spreadAll region ds at h;unfold constReg protectedReg;omega
def loadBit:Op := .seq (.load 5311 5300) (.block [.op .add 5300 5300 3006])
theorem loadBit_spec (h:Good s.M) (ha:rd s.M 5300=toWord (flags+i)) (hi:i<84192) :
    let u:=step I loadBit s
    Shift s.M u.M (fun k => k=5311∨k=5300)∧rd u.M 5311=rd s.M (flags+i) ∧
      rd u.M 5300=toWord (flags+(i+1)):=by
  obtain ⟨h1,hx⟩:=get_spec (I:=I) (d:=5311) h (by unfold tmp;decide) ha (by unfold flags;omega)
  obtain ⟨h2,hy⟩:=inc_spec (I:=I) h1.ok (by unfold tmp;decide)
    ((h1.frame _ (by decide) (by decide)).trans ha)
  unfold step
  rw [flat_eq,show flat loadBit=[.load 5311 5300] ++ [inc 5300] from rfl,append]
  exact ⟨h1.merge h2 (fun _ e => e),(h2.frame _ (by decide) (by decide)).trans hx,
    hy.trans (by rw [Nat.add_assoc])⟩
theorem z23_eq (I:Array Word) (s:St) :
    step I Dual.z23 s=run I (transfer (decide (rd (step I loadBit s).M 5311≠0)) 12)
      (step I loadBit s):=by
  unfold step
  simp only [Dual.z23,Op.ir,semXIR_seq,loadBit]
  rw [show ∀ t,semXIR I (XIR.ite 5311 Dual.z20.ir Dual.z22.ir) t =
    (if rd t.M 5311=0 then semXIR I Dual.z22.ir t else semXIR I Dual.z20.ir t) from fun _ => by rw [semXIR]]
  split
  · rename_i hh
    rw [hh,show decide ((0:Word)≠0)=false by decide,flat_eq,z22_flat]
  · rename_i hh
    rw [decide_eq_true hh,flat_eq,z20_flat]
structure Loc (M:Mem) (P:Nat→Prop) (i:Nat):Prop where
  addr:rd M 5300=toWord (flags+i)
  src:rd M 5316=toWord (labels+12*position P i)
  dst:rd M 5317=toWord (ds+12*i)
theorem Loc.move (h:Loc M P i) (hf:Tiny.Pres M N):Loc N P i :=
  ⟨(hf _ (by decide)).trans h.addr,(hf _ (by decide)).trans h.src,(hf _ (by decide)).trans h.dst⟩
theorem z23_spec (h:Regs s.M) (hp:Loc s.M P i) (hi:i<84192)
    (hb:rd s.M (flags+i)=0 ↔ ¬P i)
    (hv:P i→Row s.M (labels+12*position P i) v) :
    let u:=step I Dual.z23 s
    Shift s.M u.M (spreadOne (ds+12*i))∧Loc u.M P (i+1) ∧
      Row u.M (ds+12*i) (if P i then v else 0):=by
  obtain ⟨h1,hx,hy⟩:=loadBit_spec (I:=I) h.toGood hp.addr hi
  let f:=decide (rd (step I loadBit s).M 5311≠0)
  have hf:f=true↔P i:=by simp only [f,hx,decide_eq_true_eq,ne_eq,hb,not_not]
  have hj:=pos_le P i
  obtain ⟨h2,ha,hb',ht⟩:=transfer_row (I:=I) f (regs h h1 (by unfold small;intro;lia))
    ((h1.frame _ (by decide) (by decide)).trans hp.src)
    ((h1.frame _ (by decide) (by decide)).trans hp.dst)
    (by unfold labels;exact Bounds.step (by decide)) (by unfold labels;lia) (by unfold ds;exact Bounds.step (by decide))
    (by unfold ds;lia) (by unfold labels ds;lia) (v:=v)
    (fun h' => (hv (hf.mp h')).move fun k hk _ => h1.frame _
      (by unfold labels at hk;lia) (by unfold labels at hk;lia))
  rw [z23_eq]
  refine ⟨h1.merge h2 (by unfold spreadOne;intro;tauto),⟨?_,?_,?_⟩,?_⟩
  · exact (h2.frame _ (by decide) (by unfold region ds;lia)).trans hy
  · rw [ha,pos_add];simp only [count,hf]
    split <;> congr 1
  · rw [hb',show ds+12*(i+1)=ds+12*i+12 by lia]
  · simpa only [hf] using ht
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackSpread
section SourceV15RestorePackFinal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {P:Nat→Prop} {V:Nat→Cure.Vec} {τ:Perm} {σ:Tiny.Order}
def spread:Op := .repeatK 201 5321 84192 Dual.z23
def assemble:Op := .seq weightsStart spread
def arrange:Op := .seq flagOp assemble
def allArea (i:Nat):=area i∨spreadAll i
def arranged (P:Nat→Prop) (V:Nat→Cure.Vec) (M:Mem) :=
  ∀ i,i<84192→Row M (ds+12*i) (atPos P V i)
theorem Given.move (h:Given M P V) (hf : ∀ i,labels≤ i→i < labels+12*84192→ rd N i=rd M i) :
    Given N P V:=fun i hi hp => (h i hi hp).move fun k hk he =>
      hf _ (by lia) (by have:=pos_le P i;lia)
theorem Flagged.move (h:Flagged M P)
    (hf : ∀ i,flags≤ i→i < flags+84192→ rd N i=rd M i):Flagged N P:=by
  intro i hi
  rw [hf _ (Nat.le_add_right _ _) (by lia),h _ hi]
structure Painted (P:Nat→Prop) (V:Nat→Cure.Vec) (n:Nat) (M:Mem):Prop where
  loc:Loc M P n
  ready : ∀ i,i<n→Row M (ds+12*i) (atPos P V i)
theorem Painted.move (h:Painted P V n M) (hf:Tiny.Pres M N):Painted P V n N :=
  ⟨h.loc.move hf,fun i hi => (h.ready i hi).move fun k hk _ => hf _ (by unfold ds at hk;lia)⟩
theorem spread_spec (h:Regs s.M) (hv:Given s.M P V) (hf:Flagged s.M P)
    (hl:Loc s.M P 0) (hn:rd s.M 5321=toWord 84192) :
    let u:=step I spread s
    Shift s.M u.M spreadAll∧arranged P V u.M:=by
  have h0:Painted P V 0 s.M:=⟨hl,fun _ h => by lia⟩
  have go (i:Nat) (u:St) (hi:i<84192) (hu:Regs u.M)
      (hk:Keep s.M u.M spreadAll) (hr:Painted P V i u.M) :
      Shift u.M (step I Dual.z23 u).M spreadAll∧Painted P V (i+1) (step I Dual.z23 u).M:=by
    have hfu:=hf.move (N:=u.M) (by
      intro k hl hu
      unfold flags at hl hu
      exact hk _ (Nat.le_trans (by decide) hl) (by unfold spreadAll region ds;lia))
    have hvu:=hv.move (N:=u.M) (by
      intro k hl hu
      unfold labels at hl hu
      exact hk _ (Nat.le_trans (by decide) hl) (by unfold spreadAll region ds;lia))
    obtain ⟨h1,he,hq⟩:=z23_spec (I:=I) hu hr.loc hi (hfu _ hi) (hvu _ hi)
    refine ⟨⟨h1.ok,h1.frame.simple (by unfold spreadOne spreadAll region;intro;lia)⟩,he,?_⟩
    intro j hj
    by_cases he:j=i
    · subst j;exact hq
    exact (hr.ready j (by lia)).move (fun k hl hu => by
      unfold ds at hl hu
      exact h1.frame _ (by lia) (by unfold spreadOne region ds;lia))
  obtain ⟨h1,hi⟩:=collect (I:=I) (c:=201) h (by decide) (by decide) (by decide)
    le_rfl (by decide) hn spread_safe Dual.z23 (Painted P V) h0 (fun _ _ _ h e => h.move e) go
  exact ⟨h1,hi.ready⟩
theorem arrange_spec (h:Regs s.M) (ha:IDs s.M τ) (hl:Tiny.Labelled s.M σ)
    (hi:rd s.M 6004=toWord ids) (hz:rd s.M 6003=toWord 68090)
    (hn:rd s.M 6115=toWord c) (hc:c≤6) (hv:Given s.M (selected τ σ c) V) :
    let u:=step I arrange s
    Shift s.M u.M allArea∧arranged (selected τ σ c) V u.M:=by
  obtain ⟨h1,hf⟩:=work_spec (I:=I) h ha hl hi hz hn hc
  obtain ⟨h2,hu,hr,hs,hb⟩:=weightsStart_spec (I:=I) (area_regs h h1)
  have h12:=h1.merge h2 (Y:=area) (fun _ h => h.elim id .inl)
  have hg:=area_regs h h12
  have hx:Loc (step I weightsStart (step I flagOp s)).M (selected τ σ c) 0:=by
    refine ⟨hu,?_,hs⟩
    simpa only [position,Finset.range_zero,Finset.filter_empty,Finset.card_empty,mul_zero,add_zero] using hr
  obtain ⟨h3,he⟩:=spread_spec (I:=I) hg
    (hv.move (by
      intro i hi hj
      unfold labels at hi hj
      exact flags_ne h12.frame _ (Nat.le_trans (by decide) hi) (by unfold flags;exact .inl (Nat.lt_trans hj (by decide)))))
    (hf.move (fun i hi _ => h2.frame _ (by unfold flags at hi;exact Nat.le_trans (by decide) hi)
      (by unfold flags at hi;unfold regsOnly;lia))) hx hb
  unfold step at *
  rw [arrange,Op.ir,semXIR_seq,assemble,Op.ir,semXIR_seq]
  exact ⟨h12.merge h3 (fun _ h => h),he⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackFinal
section SourceV15RestorePackColumns
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {P:Nat→Prop} {D:Eliminate.Matrix H 65536 84186}
variable {z:Probe.Triple F 20}
open Finset
def physical (p:Fin 84186):Nat:=if p.val < 68090 then p.val else p.val+6
theorem physical_lt (p:Fin 84186):physical p < 84192:=by unfold physical;split <;>omega
theorem physical_mono:StrictMono physical:=by
  intro a b hab
  unfold physical
  split <;> split <;> omega
def ord (D:Eliminate.Matrix H 65536 84186) (hD:Function.Injective D) (i:Fin 18650) :=
  physical (Probes.nonbasis D hD i)
theorem ord_mono (hD:Function.Injective D):StrictMono (ord D hD) :=
  fun _ _ h => physical_mono ((Probes.nonbasis D hD).strictMono h)
def Locations (D:Eliminate.Matrix H 65536 84186) (hD:Function.Injective D)
    (P:Nat→Prop) := ∀ i,P i ↔ ∃ j,ord D hD j=i
theorem loc_pos_aux {D:Fin 18650→Nat} (hD:StrictMono D) (hp : ∀ i,P i ↔ ∃ j,D j=i) (j:Fin 18650) :
    position P (D j)=j.val:=by
  let e:Fin j.val ↪ Nat :=
    ⟨fun i => D (Fin.castLE j.isLt.le i),fun _ _ he => Fin.ext (congrArg (Fin.val (n:=18650)) (hD.injective he))⟩
  have hx:(range (D j)).filter P=univ.map e:=by
    ext i
    rw [mem_filter,mem_range,hp i,mem_map]
    constructor
    · rintro ⟨hl,p,rfl⟩
      have he:p < j:=hD.lt_iff_lt.mp hl
      exact ⟨⟨p.val,he⟩,mem_univ _,rfl⟩
    · rintro ⟨p,_,rfl⟩
      exact ⟨hD (show Fin.castLE j.isLt.le p < j from p.isLt),⟨Fin.castLE j.isLt.le p,rfl⟩⟩
  rw [position,hx,card_map,card_univ,Fintype.card_fin]
theorem loc_pos {hD:Function.Injective D} (hp:Locations D hD P) (j:Fin 18650) :
    position P (ord D hD j)=j.val:=loc_pos_aux (ord_mono hD) hp j
def weight (P:Nat→Prop) (z:Probe.Triple F 20) (i:Nat):Cure.Vec :=
  if h:position P i < 18650 then Probes.weights z ⟨position P i,h⟩ else 0
theorem exact_fin {n:Nat} (j:Fin n) (i:Nat) (h:i<n) (e:i=j.val):(⟨i,h⟩:Fin n)=j:=Fin.ext e
theorem at_loc {hD:Function.Injective D} (hp:Locations D hD P) (j:Fin 18650) :
    atPos P (weight P z) (ord D hD j)=Probes.weights z j:=by
  have he:P (ord D hD j):=(hp _).mpr ⟨j,rfl⟩
  rw [atPos,ite_eq_left he,weight,dite_eq_left (by rw [loc_pos hp];exact j.isLt)]
  have hx:(⟨position P (ord D hD j),by rw [loc_pos hp];exact j.isLt⟩:Fin 18650)=j :=
    exact_fin j _ _ (loc_pos hp j)
  rw [hx]
theorem weight_given {hD:Function.Injective D} (hp:Locations D hD P)
    (hz : ∀ i,Probes.Results M z i):Given M P (weight P z):=by
  intro i _ hi
  obtain ⟨j,rfl⟩:=(hp i).mp hi
  have he:=at_loc (z:=z) hp j
  rw [atPos,ite_eq_left hi] at he
  rw [loc_pos hp,he]
  intro k
  unfold Read
  have hx:rd M (labels+12*j.val+k.val)=Lut.encode32 (Probes.weights z j k):=hz j k
  rw [hx];exact ⟨Lut.encode32_lt _,Lut.eval32_encode _⟩
theorem arranged_span {V:Nat→Cure.Vec} (ha:arranged P V M):span M ds 84192 :=
  fun i hi j => read_elem ((ha i hi j).1)
theorem arranged_eq {V:Nat→Cure.Vec} (ha:arranged P V M) (hi:i<84192) :
    reg M (ds+12*i)=atPos P V i:=funext (fun j => elem_eq (ha i hi j))
theorem arranged_weight {hD:Function.Injective D} (hp:Locations D hD P)
    (ha:arranged P (weight P z) M) (j:Fin 18650) :
    reg M (ds+12*ord D hD j)=Probes.weights z j :=
  (arranged_eq ha (physical_lt _)).trans (at_loc hp j)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackColumns
section SourceV15RestorePackLocation
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Eliminate
variable {τ:Perm} {σ:Tiny.Order}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090} {W':Eliminate.Matrix H c 16096}
variable {A B:Tiny.Block} {he:c≤16096}
def FirstPivots (T:Eliminate.Matrix H 65536 68090) (τ:Perm) :=
  ∀ i:Top,∀ hi:(τ i).val < 68090,
    (⟨(τ i).val,hi⟩:Fin 68090)∈basisSet T↔i.val < 65536
def topID:Fin 68090 ↪o Fin 84186 :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val,i.isLt.trans (by decide)⟩) (by intro i j h;exact h)
def bottomID:Tiny.Idx ↪o Fin 84186 :=
  OrderEmbedding.ofStrictMono (fun i => ⟨68090+i.val,Nat.add_lt_add_left i.isLt 68090⟩)
    (by intro i j h;exact Nat.add_lt_add_left h _)
theorem sep (i:Fin 68090) (j:Tiny.Idx):topID i < bottomID j:=by
  change i.val < 68090+j.val;omega
theorem all_ids (p:Fin 84186):(∃ i,topID i=p) ∨ ∃ j,bottomID j=p:=by
  by_cases hi:p.val < 68090
  · exact .inl ⟨⟨p.val,hi⟩,rfl⟩
  exact .inr ⟨⟨p.val-68090,by omega⟩,Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))⟩
theorem top_phys (i:Fin 68090):physical (topID i)=i.val:=by
  unfold physical;rw [ite_eq_left (show (topID i).val < 68090 from i.isLt)];rfl
theorem bot_phys (i:Tiny.Idx):physical (bottomID i)=68096+i.val:=by
  unfold physical
  rw [ite_eq_right (by change ¬68090+i.val<68090;lia)]
  change 68090+i.val+6=68096+i.val;lia
theorem nonbasis_iff_aux {k n:Nat} (D:Eliminate.Matrix H k n) (hD:Function.Injective D)
    (p:Fin n):p∉basisSet D ↔ ∃ j,Eliminate.nonbasis D hD j=p:=by
  constructor
  · intro hn
    obtain ⟨i,hi⟩:=((basisSet D)ᶜ.orderIsoOfFin (nonbasis_card D hD)).surjective
      ⟨p,Finset.mem_compl.mpr hn⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨j,rfl⟩
    exact nonbasis_notMem D hD j
theorem nonbasis_iff (D:Eliminate.Matrix H 65536 84186) (hD:Function.Injective D)
    (p:Fin 84186):p∉basisSet D ↔ ∃ j:Fin 18650,Probes.nonbasis D hD j=p :=
  nonbasis_iff_aux D hD p
theorem held_nonbasis (hv:Tiny.Valid he W' A c σ B) (p:Tiny.Idx) :
    σ p∉basisSet W'↔c≤p.val:=by
  rw [← hv.basis_eq,Finset.mem_map]
  constructor
  · intro h
    by_contra! hp
    exact h ⟨⟨p.val,hp⟩,Finset.mem_univ _,rfl⟩
  · rintro hp ⟨i,_,e⟩
    have he:(Fin.castLE he i).val=p.val:=congrArg Fin.val (σ.injective e)
    simp only [Fin.val_castLE] at he
    lia
theorem loc_complete (hD:Function.Injective D) (ht:FirstPivots T τ)
    (hv:Tiny.Valid he W' A c σ B)
    (htop : ∀ i,topID i∈basisSet D↔i∈basisSet T)
    (hbot : ∀ i,bottomID i∈basisSet D↔i∈basisSet W') :
    Locations D hD (selected τ σ c):=by
  have ht' (p:Top) (hp:(τ p).val<68090) :
      topID ⟨(τ p).val,hp⟩∉basisSet D↔65536≤p.val:=by
    rw [htop,ht p hp,not_lt]
  have hb' (p:Tiny.Idx):bottomID (σ p)∉basisSet D↔c≤p.val:=by
    rw [hbot,held_nonbasis hv]
  intro i
  constructor
  · rintro (⟨⟨p,hp,rfl⟩,hi⟩|⟨p,hp,rfl⟩)
    · obtain ⟨j,hj⟩:=(nonbasis_iff D hD _).mp ((ht' p hi).mpr hp)
      exact ⟨j,(congrArg physical hj).trans (top_phys _)⟩
    · obtain ⟨j,hj⟩:=(nonbasis_iff D hD _).mp ((hb' p).mpr hp)
      exact ⟨j,(congrArg physical hj).trans (bot_phys _)⟩
  · rintro ⟨j,rfl⟩
    have hj:=(nonbasis_iff D hD (Probes.nonbasis D hD j)).mpr ⟨j,rfl⟩
    unfold ord
    rcases all_ids (Probes.nonbasis D hD j) with ⟨k,hk⟩|⟨k,hk⟩
    · rw [← hk,top_phys]
      rw [← hk] at hj
      obtain ⟨p,hp⟩:=τ.surjective ⟨k.val,by lia⟩
      have hx:(τ p).val=k.val:=congrArg Fin.val hp
      have hl:(τ p).val < 68090:=hx ▸ k.isLt
      have heq:(⟨(τ p).val,hl⟩:Fin 68090)=k:=Fin.ext hx
      rw [← heq] at hj
      exact .inl ⟨⟨p,(ht' p hl).mp hj,hx⟩,k.isLt⟩
    · obtain ⟨p,rfl⟩:=σ.surjective k
      rw [← hk,bot_phys]
      rw [← hk] at hj
      exact .inr ⟨p,(hb' p).mp hj,rfl⟩
theorem loc_from_split (hD:Function.Injective D) (ht:FirstPivots T τ)
    (hv:Tiny.Valid he W' A c σ B) (V:(Fin c→H)→(Fin 65536→H))
    (top : ∀ x i,D x (topID i)=T x i)
    (bot : ∀ y b,D (V y) (bottomID b)=W' y b)
    (ker : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x) :
    Locations D hD (selected τ σ c) :=
  loc_complete hD ht hv (Eliminate.top_basisSet sep all_ids top)
    (Eliminate.held_basisSet V sep all_ids top bot ker)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackLocation
section SourceV15RestorePackSeed
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Quad.Eliminate
variable {τ:Perm} {σ:Tiny.Order}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090} {W':Eliminate.Matrix H c 16096}
variable {A B:Tiny.Block} {he:c≤16096}
variable {z:Probe.Triple F 20}
def tinyArea (i:Nat) := ¬Tiny.safe i
theorem tiny_safe (i:Nat) (hi:constReg i∨protectedReg i) : ¬tinyArea i:=by
  unfold tinyArea Tiny.safe Tiny.pristine Tiny.stable Tiny.outer Tiny.heldFrame Tiny.clean Tiny.origin Tiny.idbase
  unfold constReg protectedReg at hi;omega
theorem tinyShift (h:Regs M) (hr:Tiny.Ready N) (hs:N.size=M.size)
    (hf : ∀ i,Tiny.safe i→ rd N i=rd M i):Shift M N tinyArea :=
  h.toGood.extend hr.inv hs (fun i _ hi => hf i (by unfold tinyArea at hi;tauto))
    (fun _ hp => tiny_safe _ (.inr hp))
theorem safe_regs (h:Regs M) (hf:Shift M N tinyArea):Regs N :=
  h.via hf (fun _ hi hx => tiny_safe _ (.inl hx) hi)
theorem all_safe (i:Nat) (hi:allArea i) : ¬ constReg i ∧ ¬ protectedReg i :=
  hi.elim (areasafe i) (spread_safe i)
theorem all_high (hf:Keep M N allArea) (i:Nat) (hi:65536≤ i)
    (hz:i < flags∨flags+84192≤ i) (hd:i < ds∨ds+12*84192≤ i) :
    rd N i=rd M i :=
  hf _ (Nat.le_trans (by decide) hi) (by unfold allArea area regsOnly flagArea tab spreadAll region;omega)
def beginOp:Op := .seq Tiny.tiny arrange
def startArea (i:Nat):=tinyArea i∨allArea i
structure Prelude (M:Mem) (τ:Perm) (c:Nat):Prop where
  regs:Regs M
  idsPtr:rd M 6004=toWord ids
  idsVal:IDs M τ
  bound:rd M 6003=toWord 68090
  check:rd M 6115=toWord c
  root:rd M 6311=toWord Tiny.origin
  val38:rd M 5238=toWord 38
  val41:rd M 5241=toWord 41
theorem safe_start (i:Nat) (hi:startArea i) : ¬ constReg i ∧ ¬ protectedReg i:=by
  rcases hi with h|h
  · exact ⟨fun he => tiny_safe _ (.inl he) h,fun he => tiny_safe _ (.inr he) h⟩
  · exact all_safe i h
theorem pre_start (i:Nat)
    (hi:i=6004∨i=6003∨i=6115∨i=6311∨i=5238∨i=5241) : ¬startArea i:=by
  unfold startArea tinyArea Tiny.safe Tiny.pristine Tiny.stable Tiny.outer Tiny.heldFrame Tiny.clean Tiny.origin Tiny.idbase
  unfold allArea area regsOnly flagArea tab spreadAll region ds flags
  omega
theorem ids_start (i:Nat) (hl:ids≤ i) (hu:i < ids+68096) : ¬startArea i:=by
  unfold ids at hl hu
  intro h
  rcases h with h|h
  · exact h (Tiny.safe_of_high (Nat.le_trans (by decide) hl) (by unfold Tiny.finish Tiny.origin;exact .inr (Nat.le_trans (by decide) hl))
      (by unfold Tiny.idbase;exact .inl (Nat.lt_trans hu (by decide))))
  · unfold allArea area regsOnly flagArea tab spreadAll region ds flags at h;omega
theorem Prelude.move (h:Prelude M τ c) (hf:Shift M N startArea):Prelude N τ c :=
  ⟨h.regs.via hf (fun _ h => (safe_start _ h).1),
    (hf.frame _ (by decide) (pre_start _ (by decide))).trans h.idsPtr,
    h.idsVal.move fun i hi hj => hf.frame _ (by unfold ids at hi;exact Nat.le_trans (by decide) hi) (ids_start _ hi hj),
    (hf.frame _ (by decide) (pre_start _ (by decide))).trans h.bound,
    (hf.frame _ (by decide) (pre_start _ (by decide))).trans h.check,
    (hf.frame _ (by decide) (pre_start _ (by decide))).trans h.root,
    (hf.frame _ (by decide) (pre_start _ (by decide))).trans h.val38,
    (hf.frame _ (by decide) (pre_start _ (by decide))).trans h.val41⟩
def Marked (D:Eliminate.Matrix H 65536 84186) (hD:Function.Injective D)
    (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20) (M:Mem) :=
  Locations D hD (selected τ σ c)∧arranged (selected τ σ c) (weight (selected τ σ c) z) M
theorem begin_spec (h:Prelude s.M τ c) (hc:c≤6) (he:c≤16096)
    (hW:Function.Injective W') (ha:Tiny.Stored s.M A)
    (hw : ∀ x i,W' x i=Tiny.action A x i) (hz : ∀ a:Fin c,∀ i,A i (82+a.val)=0)
    (hD:Function.Injective D) (ht:FirstPivots T τ) (V:(Fin c→H)→(Fin 65536→H))
    (top : ∀ x i,D x (topID i)=T x i)
    (bot : ∀ y b,D (V y) (bottomID b)=W' y b)
    (ker : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x)
    (hq : ∀ i,Probes.Results s.M z i) :
    let u:=step I beginOp s
    Shift s.M u.M startArea ∧ ∃ B σ,Tiny.Running u.M he W' A c B σ∧Marked D hD τ σ c z u.M:=by
  have hi:Tiny.Inputs s.M:=⟨h.regs.stride,h.val38,h.val41,h.regs.held,h.root⟩
  obtain ⟨h1,⟨B,σ,hv⟩,hf⟩:=Tiny.tiny_spec I h.regs.ready hi h.regs.goals h.check hc he hW ha hw hz
  have hq':=tinyShift h.regs h1 (size_sem ..) hf
  have hu:=h.move ⟨hq'.ok,hq'.frame.simple (fun _ h => .inl h)⟩
  have hl:=loc_from_split hD ht hv.valid V top bot ker
  have hg:=(weight_given hl hq).move (N:=(semXIR I Tiny.tiny.ir s).M) (by
    intro i hi hj
    unfold labels at hi hj
    exact hf _ (Tiny.safe_of_high (Nat.le_trans (by decide) hi) (by unfold Tiny.finish Tiny.origin;exact .inr (Nat.le_trans (by decide) hi))
      (by unfold Tiny.idbase;exact .inl (Nat.lt_trans hj (by decide)))))
  obtain ⟨h2,hy⟩:=arrange_spec (I:=I) hu.regs hu.idsVal hv.labels hu.idsPtr hu.bound hu.check hc hg
  unfold step at *
  rw [beginOp,Op.ir,semXIR_seq]
  refine ⟨hq'.merge h2 (fun _ h => h),B,σ,⟨?_,?_,?_,?_,?_,hv.valid⟩,hl,hy⟩
  · exact (h2.frame _ (by decide) (by unfold allArea area regsOnly flagArea tab spreadAll region ds flags;decide)).trans hv.count
  · exact (h2.frame _ (by decide) (by unfold allArea area regsOnly flagArea tab spreadAll region ds flags;decide)).trans hv.addr
  · exact (h2.frame _ (by decide) (by unfold allArea area regsOnly flagArea tab spreadAll region ds flags;decide)).trans hv.iter
  · exact hv.hold.move (by
      intro i hi hj;unfold Tiny.finish Tiny.origin at hj;unfold Tiny.origin at hi
      exact all_high h2.frame _ (Nat.le_trans (by decide) hi) (by unfold flags;exact .inl (Nat.lt_trans hj (by decide))) (by unfold ds;exact .inl (Nat.lt_trans hj (by decide))))
  · exact hv.labels.move (by
      intro i hi hj;unfold Tiny.idend Tiny.idbase at hj;unfold Tiny.idbase at hi
      exact all_high h2.frame _ (Nat.le_trans (by decide) hi) (by unfold flags;exact .inr (Nat.le_trans (by decide) hi)) (by unfold ds;exact .inl (Nat.lt_trans hj (by decide))))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackSeed
section SourceV15RestorePackJoin
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {σ:Tiny.Order} {B:Tiny.Block}
variable {z:Probe.Triple F 20}
def initial (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20) :=
  atPos (selected τ σ c) (weight (selected τ σ c) z)
def raw (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20) (p:Tiny.Idx) :=
  initial τ σ c z (68096+p.val)
def solved (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20)
    (B:Tiny.Block) (p:Tiny.Idx):Cure.Vec :=
  if (σ.symm p).val < c then heldValue B σ (raw τ σ c z) c (σ.symm p).val else raw τ σ c z p
def mainTop (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20) (p:Top) :=
  initial τ σ c z p.val
structure Source (M:Mem) (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20)
    (B:Tiny.Block):Prop where
  data:Inputs M σ B (raw τ σ c z) c
  top : ∀ i:Top,Row M (ds+12*i.val) (mainTop τ σ c z i)
structure Joined (M:Mem) (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20)
    (B:Tiny.Block):Prop where
  tail : ∀ i:Tiny.Idx,Row M (slot i) (solved τ σ c z B i)
  top : ∀ i:Top,Row M (ds+12*i.val) (mainTop τ σ c z i)
structure Prepared (M:Mem) (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20)
    (B:Tiny.Block):Prop extends Joined M τ σ c z B where
  queue : ∀ i:Fin 2560,Row M (base+12*(65536+i.val)) (mainTop τ σ c z (τ (lastTop i)))
theorem from_labels (hl:Tiny.Labelled M σ) (ha:Tiny.Stored M B)
    (hy:arranged (selected τ σ c) (weight (selected τ σ c) z) M):Source M τ σ c z B :=
  ⟨⟨hl,ha,fun i _ => hy _ (by lia)⟩,fun i => hy _ (by lia)⟩
theorem Joined.span (h:Joined M τ σ c z B):Adjoint.span M (ds+12*68096) 16096:=by
  intro i hi j
  rw [show ds+12*68096+12*i=slot ⟨i,hi⟩ by change _=ds+12*(68096+i);lia]
  exact read_elem (h.tail _ j).1
theorem Prepared.span (h:Prepared M τ σ c z B):Adjoint.span M (base+12*65536) 2560:=by
  intro i hi j
  rw [show base+12*65536+12*i=base+12*(65536+i) by lia]
  exact read_elem (h.queue ⟨i,hi⟩ j).1
theorem Source.join (h:Source M τ σ c z B) (hf:Keep M N (changes σ c))
    (hp : ∀ i:Tiny.Idx,i.val < c →
       Row N (slot (σ i)) (heldValue B σ (raw τ σ c z) c i.val)) :
    Joined N τ σ c z B:=by
  constructor
  · intro p
    obtain ⟨i,rfl⟩:=σ.surjective p
    rw [solved,Equiv.symm_apply_apply]
    split
    · exact hp i (by assumption)
    · exact (h.data.preserve hf).2.2 i (by lia)
  · intro p
    apply (h.top p).move
    intro i hl hu
    apply hf i (by unfold ds at hl;lia)
    rintro (hs|⟨j,_,hs,_⟩)
    · unfold small at hs;unfold ds at hl;lia
    · unfold slot at hs;lia
theorem Joined.move (h:Joined M τ σ c z B)
    (hf : ∀ i,ds≤ i→i < ds+12*84192→ rd N i=rd M i):Joined N τ σ c z B:=by
  constructor
  · intro p
    exact (h.tail p).move fun i hl hu => by unfold slot at hl hu;exact hf i (by lia) (by lia)
  · intro p
    exact (h.top p).move fun i hl hu => hf i (by lia) (by lia)
def link:Code:=Adjoint.held ++ [gatherAll]
def linkArea (k:Nat):=frame tail 2560 k∨ds+12*68096≤k∧k<ds+12*84192
theorem link_safe (k:Nat) (hk:linkArea k) : ¬constReg k ∧ ¬protectedReg k:=by
  unfold linkArea frame small tail base ds at hk;unfold constReg protectedReg;omega
theorem link_spec (h:Prelude s.M τ c) (hc:c≤6) (hh:Source s.M τ σ c z B) :
    let u:=run I link s
    Shift s.M u.M linkArea∧Prepared u.M τ σ c z B:=by
  obtain ⟨h1,hs⟩:=held_spec (I:=I) h.regs hh.data hc h.check h.root h.val41
  have h2:=hh.join h1.frame hs
  have g:=h.regs.via h1 (fun _ h => (changes_safe _ h).1)
  have ha:=h.idsVal.move (N:=(run I Adjoint.held s).M) fun i hl hu =>
    not_yet h1.frame (by unfold ids at hl;exact Nat.le_trans (by decide) hl) (by unfold ids at hu;unfold ds;exact Nat.lt_trans hu (by decide))
  have hi:=(const_change h1.frame 6004 (by decide) (by decide) (by unfold small;decide)).trans h.idsPtr
  obtain ⟨h3,hg⟩:=gatherAll_spec (I:=I) (V:=mainTop τ σ c z) g hi ha
    (fun _ => h2.top _)
  have hm : ∀ i,changes σ c i∨frame tail 2560 i→linkArea i:=by
    rintro i ((h|⟨j,_,hl,hu⟩)|hf)
    · exact .inl (.inl h)
    · unfold slot at hl hu;exact .inr ⟨by lia,by lia⟩
    · exact .inl hf
  rw [link,append,step_single]
  refine ⟨h1.merge h3 hm,⟨h2.move ?_,hg⟩⟩
  intro i hl _
  unfold ds at hl
  exact h3.frame _ (Nat.le_trans (by decide) hl) (by unfold frame tail base small;lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackJoin
section SourceV15RestorePackPrepared
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {σ:Tiny.Order}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090} {W':Eliminate.Matrix H c 16096}
variable {A B:Tiny.Block} {he:c≤16096}
variable {z:Probe.Triple F 20}
def prepare:=[beginOp] ++ link
def prepareArea (i:Nat):=startArea i∨linkArea i
theorem prepare_safe (i:Nat) (hi:prepareArea i) : ¬constReg i ∧ ¬protectedReg i :=
  hi.elim (safe_start i) (link_safe i)
theorem prepared_high (hf:Keep M N prepareArea) (i:Nat) (hi:65536≤ i)
    (ht:i < Tiny.origin∨Tiny.finish≤ i)
    (hf':i < flags∨flags+84192≤ i)
    (hd:i < ds∨ds+12*84192≤ i) (ha:i < Tiny.idbase∨Tiny.idend≤ i)
    (hb:i < tail∨tail+12*2560≤ i):rd N i=rd M i:=by
  apply hf _ (Nat.le_trans (by decide) hi)
  rintro ((h|h)|h)
  · exact h (Tiny.safe_of_high hi ht ha)
  · unfold allArea area regsOnly flagArea tab spreadAll region at h;omega
  · unfold linkArea frame small at h;omega
theorem Prelude.link (h:Prelude M τ c) (hf:Shift M N linkArea):Prelude N τ c:=by
  have hh (i:Nat) (hi:i=6004∨i=6003∨i=6115∨i=6311∨i=5238∨i=5241) :=
    hf.frame i (by omega) (by unfold linkArea frame tail base small ds;omega)
  refine ⟨h.regs.via hf (fun _ he => (link_safe _ he).1),
    (hh _ (by decide)).trans h.idsPtr,h.idsVal.move ?_,(hh _ (by decide)).trans h.bound,
    (hh _ (by decide)).trans h.check,(hh _ (by decide)).trans h.root,
    (hh _ (by decide)).trans h.val38,(hh _ (by decide)).trans h.val41⟩
  intro i hi hj
  unfold ids at hi hj
  exact hf.frame _ (Nat.le_trans (by decide) hi) (by unfold linkArea frame tail base small ds;omega)
theorem injective_held (hD:Function.Injective D)
    (V:(Fin c→H)→(Fin 65536→H)) (hV:Function.Injective V)
    (top : ∀ x i,D x (topID i)=T x i)
    (bot : ∀ y b,D (V y) (bottomID b)=W' y b)
    (ker : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x):Function.Injective W':=by
  intro a b he
  apply hV;apply hD
  funext i
  rcases all_ids i with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [top,top,(ker _).mpr ⟨a,rfl⟩ p,(ker _).mpr ⟨b,rfl⟩ p]
  · rw [bot,bot,he]
theorem prepared_spec (h:Prelude s.M τ c) (hc:c≤6) (he:c≤16096)
    (ha:Tiny.Stored s.M A)
    (hw : ∀ x i,W' x i=Tiny.action A x i) (hz : ∀ a:Fin c,∀ i,A i (82+a.val)=0)
    (hD:Function.Injective D) (ht:FirstPivots T τ)
    (V:(Fin c→H)→(Fin 65536→H)) (hV:Function.Injective V)
    (top : ∀ x i,D x (topID i)=T x i)
    (bot : ∀ y b,D (V y) (bottomID b)=W' y b)
    (ker : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x)
    (hq : ∀ i,Probes.Results s.M z i) :
    let u:=run I prepare s
    Shift s.M u.M prepareArea∧Prelude u.M τ c ∧
    ∃ B σ,Tiny.Valid he W' A c σ B∧Locations D hD (selected τ σ c)∧Prepared u.M τ σ c z B:=by
  have hW:=injective_held hD V hV top bot ker
  obtain ⟨h1,B,σ,hv,hl,hy⟩:=begin_spec (I:=I) h hc he hW ha hw hz hD ht V top bot ker hq
  obtain ⟨h2,hu⟩:=link_spec (I:=I) (h.move h1) hc (from_labels hv.labels hv.hold hy)
  rw [prepare,append,step_single]
  exact ⟨h1.merge h2 (fun _ h => h),(h.move h1).link h2,B,σ,hv.valid,hl,hu⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackPrepared
