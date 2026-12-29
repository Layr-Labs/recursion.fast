import PackedMidSolve
section SourceFrontCheckSolveRepair
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def repairIR (k:Nat):=XIR.seq (scaleIR k) Last.z286.ir
def spare (j:Nat):=locked j∨j=1162
theorem repair_run (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1140=toWord (row (k+32) i))
    (hy:rd s.M 1156=toWord i) (hz:rd s.M 1162=toWord (errorIndex z)) :
    let N:=(semXIR I (repairIR k) s).M
    Config k r N∧rd N 1140=toWord (row (k+32) (i+1))∧rd N 1156=toWord (i+1) ∧
    U N i=update s.M z i ∧
    (∀ j < 32,buf N (k+32) i (k+j) =
      buf s.M (k+32) i (k+j) - update s.M z i * scalar (rd s.M (errors+j))) ∧
    ∀ j,spare j→j≠corrections+i→(j < cell (k+32) i k∨cell (k+32) i k+32≤j) →
      rd N j=rd s.M j:=by
  obtain ⟨hc,hp,hq,he,hu,hf⟩:=change_run I g h hi hx hy hz
  have hs:cell (k+32) i k+32≤2^34:=by
    have:=g.cap;unfold row at this
    have:=row_bound (by omega:work+(k+r)*(k+32)≤2^34) (by omega:i < k+r)
    unfold cell;omega
  have hl:work≤cell (k+32) i k:=by unfold cell row;omega
  have hh:=scaleSpan I hc.valid hc.size (by unfold dstOK;decide) (by unfold dstOK;decide)
    (by decide) (by decide) (by decide) hq hp hc.one (by unfold work at hl;omega)
    (n:=32) (by decide) hs (by decide) (Or.inl (by unfold errors;unfold work at hl;omega))
    (c:=202) (d:=1104) (by decide) (by decide) hc.cs.step (m:=32) le_rfl (by decide)
    (by decide) (by decide)
  have hh':=hc.move hh.valid hh.size
    (fun j hj hj' => hh.frame _ (by unfold Pivot.guard;omega) (by unfold work at hl;omega))
  obtain ⟨hv,hx',hy',hg⟩:=incRow I hh'
    ((hh.frame _ (by unfold Pivot.guard;decide) (by unfold work at hl;omega)).trans
      ((hf _ (by unfold clean kept used;decide) (by unfold corrections;omega)).trans hx))
    ((hh.frame _ (by unfold Pivot.guard;decide) (by unfold work at hl;omega)).trans
      ((hf _ (by unfold clean kept used;decide) (by unfold corrections;omega)).trans hy))
  rw [show semXIR I (repairIR k) s =
    semXIR I Last.z284.ir (semXIR I (.loopK 202 1104 (toWord 32) (scaleCell 1135 1131))
      (semXIR I (changeIR k) s)) by
      simp only [repairIR,Last.z286,Last.z285,Op.ir,changeIR,semXIR_seq];rfl]
  have hm:=g.short
  unfold work at hl
  refine ⟨hv,hx',hy',?_,?_,?_⟩
  · unfold U at hu ⊢
    rw [hg _ (by unfold corrections;omega) (by unfold corrections;omega),
       hh.frame _ (by unfold Pivot.guard corrections;omega) (by unfold corrections;omega),hu]
  · intro j hj
    have h₁:=hh.updated j hj
    rw [he,hf _ (by unfold clean kept used;omega) (by unfold corrections;omega),
        hf _ (by unfold clean kept used errors;omega) (by unfold errors corrections;omega)] at h₁
    rw [buf,buf,show cell (k+32) i (k+j)=cell (k+32) i k+j by rw [cell,cell,add_assoc],
        hg _ (by omega) (by omega),h₁]
  intro j hj hj' hptr;unfold spare locked at hj
  rw [hg _ (by omega) (by omega),hh.frame _ (by unfold Pivot.guard;omega) hptr,
    hf _ (by unfold clean kept used;omega) hj']
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveRepair
section SourceFrontCheckSolveProgress
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
noncomputable def recurrence (Q:Buf K) (z:Fin k ⊕ Fin r) (u:Nat→K) (i:Nat) :=
   ((if i=errorIndex z then (1:K) else 0) - ∑ j∈range i,Q i j * u j) * Q i i
theorem recurrence_eq {f g:Nat→K} {R:Buf K}
    (h : ∀ j≤ i,Q i j=R i j) (hu : ∀ j < i,f j=g j) :
    recurrence Q z f i=recurrence R z g i:=by
  rw [recurrence,recurrence,h i le_rfl]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [h _ hj.le,hu _ hj]
def notRow (k i j:Nat):=j < cell (k+32) i k∨cell (k+32) i k+32≤j
theorem notRow_of (hp:p≠i∨j < k) (hj:j < k+32) :
    notRow k i (cell (k+32) p j):=by
  unfold notRow
  by_cases he:p=i
  · subst p;unfold cell;lia
  have:=sep_cell (w:=k+32) he hj
  unfold cell at *;lia
theorem notRow_small (hx:x < work):notRow k i x:=by
  unfold notRow cell row;lia
def confined (k j:Nat):=(j < corrections∨corrections+k≤j) ∧
  (j < work∨work+k*(k+32)≤j)
theorem confined.safe (hi:i < k) (hj:confined k j):notRow k i j:=by
  have:=sep_row (k+32) hi
  unfold confined at hj;unfold notRow cell;unfold row at *;lia
variable {amp:Nat→K}
structure Progress (Q:Buf K) (M:Mem) (z:Fin k ⊕ Fin r) (amp:Nat→K)
    (n:Nat) (N:Mem):Prop where
  cfg:Config k r N
  idx:rd N 1156=toWord n
  ptr:rd N 1140=toWord (row (k+32) n)
  err:rd N 1162=toWord (errorIndex z)
  errors_at : ∀ j < 32,scalar (rd N (errors+j))=amp j
  frame : ∀ j,locked j→confined k j→ rd N j=rd M j
  coeff : ∀ p < k,∀ j < k,buf N (k+32) p j=Q p j
  eq : ∀ i < n,U N i=recurrence Q z (U N) i
  hit : ∀ i < n,∀ j < 32,buf N (k+32) i (k+j)=Q i (k+j) - amp j * U N i
  rest : ∀ i,n≤ i→i < k → ∀ j < 32,buf N (k+32) i (k+j)=Q i (k+j)
theorem Progress.shift (h:Progress Q M z amp n N) (hc:Config k r P)
    (hf : ∀ j,held j→ rd P j=rd N j):Progress Q M z amp n P:=by
  have hq:buf P (k+32)=buf N (k+32):=by
    funext i j;exact congrArg scalar (hf _ (by unfold held;have:=cell_lo (k+32) i j;lia))
  have hu:U P=U N:=by
    funext j;exact congrArg scalar (hf _ (by unfold held corrections;lia))
  refine ⟨hc,(hf _ (by unfold held;decide)).trans h.idx,(hf _ (by unfold held;decide)).trans h.ptr,
    (hf _ (by unfold held;decide)).trans h.err,
    fun j hj => (congrArg scalar (hf _ (by unfold held errors;lia))).trans (h.errors_at _ hj),
    fun j hj hj' => (hf _ ⟨hj.1,hj.2.1⟩).trans (h.frame _ hj hj'),?_,?_,?_,?_⟩
  · rw [hq];exact h.coeff
  · rw [hu];exact h.eq
  · rw [hq,hu];exact h.hit
  rw [hq];exact h.rest
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveProgress
section SourceFrontCheckSolveProgressStep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {amp:Nat→K}
theorem progress (I:Array Word) (g:Small k r) (hi:i < k)
    (h:Progress Q M z amp i s.M) :
    Progress Q M z amp (i+1) (semXIR I (repairIR k) s).M:=by
  let N:=(semXIR I (repairIR k) s).M
  obtain ⟨hc,hx,hy,hu,hh,hf⟩:=repair_run I g h.cfg hi h.ptr h.idx h.err
  have hm:=g.short
  have hU (j:Nat) (hj:j < i):U N j=U s.M j :=
    congrArg scalar (hf _ (by unfold spare locked corrections;lia)
       (by lia) (notRow_small (by unfold work corrections;lia)))
  have hold (p c:Nat) (hp:p≠i∨c < k) (hl:c < k+32) :
      buf N (k+32) p c=buf s.M (k+32) p c:=by
    have h₀:work≤cell (k+32) p c:=by unfold cell row;lia
    unfold work at h₀
    exact congrArg scalar (hf _ (by unfold spare locked;lia)
      (by unfold corrections;lia) (notRow_of hp hl))
  refine ⟨hc,hy,hx,(hf _ (by unfold spare;exact Or.inr rfl)
    (by unfold corrections;lia) (notRow_small (by decide))).trans h.err,
    fun j hj => (congrArg scalar (hf _ (by unfold spare locked errors;lia)
      (by unfold errors corrections;lia) (notRow_small (by unfold work errors;lia)))).trans
      (h.errors_at _ hj),?_,?_,?_,?_,?_⟩
  · intro j hj hj'
    exact (hf j (Or.inl hj) (by have:=hj'.1;lia) (hj'.safe hi)).trans (h.frame _ hj hj')
  · intro p hp c hc'
    exact (hold p c (Or.inr hc') (by lia)).trans (h.coeff p hp c hc')
  · intro p hp
    by_cases he:p=i
    · subst p;rw [hu]
      exact recurrence_eq (Q:=buf s.M (k+32)) (f:=U s.M) (R:=Q) (g:=U N)
        (fun j hj => h.coeff i hi j (by lia)) (fun j hj => (hU _ hj).symm)
    rw [hU p (by lia),h.eq p (by lia)]
    exact recurrence_eq (fun _ _ => rfl) (fun j hj => (hU _ (by lia)).symm)
  · intro p hp j hj
    by_cases he:p=i
    · subst p;rw [hh _ hj,h.rest i le_rfl hi j hj,hu,h.errors_at j hj,mul_comm]
    rw [hold _ _ (Or.inl he) (by lia),hU _ (by lia),h.hit _ (by lia) j hj]
  intro p hp hp' j hj
  rw [hold _ _ (Or.inl (by lia)) (by lia),h.rest _ (by lia) hp' _ hj]
def propagation (k:Nat):=XIR.seq Last.z259.ir (.loopK 201 1100 (toWord k) (repairIR k))
theorem last_propagate:Last.z289.ir=propagation 256:=rfl
theorem middle_propagate:Middle.z349.ir=propagation 4096:=rfl
theorem propagate (I:Array Word) (g:Small k r) (hv:Verified M D L z s.M) :
    Progress (buf M (k+32)) s.M z (magnitude M D z) k (semXIR I (propagation k) s).M:=by
  have h:=hv.pin.live
  have h₀:Config k r s.M:=⟨h.valid,h.size,h.cs,h.one⟩
  have hs:=h.size
  have hf (j:Nat) (hj:j≠1140) (hj':j≠1156) :
      rd (semXIR I Last.z259.ir s).M j=rd s.M j:=by
    simp (disch:=omega) only [Last.z259,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hb:buf (semXIR I Last.z259.ir s).M (k+32)=buf M (k+32):=by
    funext p c
    have:=cell_lo (k+32) p c
    exact congrArg scalar ((hf _ (by lia) (by lia)).trans (h.cell p c))
  have hp:Progress (buf M (k+32)) s.M z (magnitude M D z) 0 (semXIR I Last.z259.ir s).M:=by
    refine ⟨h₀.move (inv_sem I (by simp +decide [Last.z259,Op.ir,WF]) h.valid)
      ((size_sem ..).symm ▸ hs) (fun j hj hj' => hf _ (by lia) (by lia)),?_,?_,
      (hf _ (by decide) (by decide)).trans hv.pin.index,
      fun j hj => (congrArg scalar (hf _ (by unfold errors;lia)
        (by unfold errors;lia))).trans (hv.amp _ hj),?_,
      by rw [hb];intros;rfl,by intros;lia,by intros;lia,by rw [hb];intros;rfl⟩
    · simp only [Last.z259,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
        rd_set_ne (by decide:1140≠1156),rd_set_self (by lia:1156 < s.M.size)]
      rfl
    · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [Last.z259,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
         rd_set_ne,h.cs.buf,dup,row,Nat.zero_mul,Nat.add_zero]
    intro j hj _;unfold locked at hj;exact hf _ (by lia) (by lia)
  rw [propagation,semXIR_seq]
  exact loop I (repairIR k) (Progress _ _ _ _) hp (fun h => h.cfg) (fun h => h.shift)
    (by decide) (by decide) (by have:=g.short;lia) (fun _ _ hi => progress I g hi)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveProgressStep
section SourceFrontCheckSolveReduce
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def dest (i:Nat):=result+i*32
noncomputable def X (M:Mem) (p c:Nat):=scalar (rd M (dest p+c))
theorem dest_step (p:Nat):dest (p+1)=dest p+32:=by unfold dest;lia
theorem dest_bound (hi:i≤k) (g:Small k r):65536≤dest i∧dest i+32 < work:=by
  have:=g.short;unfold dest result work;lia
def shield (j:Nat) :=
  8 < j∧j≠202∧j≠203∧j≠1131∧j≠1135∧j≠1139∧j≠1141∧j≠1142∧j≠1177
def frontIR (k:Nat):=XIR.seq Last.z291.ir (.loopK 202 1132 (toWord (k-1)) Last.z305.ir)
theorem reducePre (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i+1+n=k) (hx:rd s.M 1140=toWord (row (k+32) (i+1)))
    (hy:rd s.M 1132=toWord n) (hz:rd s.M 1176=toWord (dest (i+1))) :
    let N:=(semXIR I Last.z291.ir s).M
    Config k r N∧rd N 1140=toWord (row (k+32) i)∧rd N 1133=toWord (cell (k+32) i k) ∧
    rd N 1135=toWord (cell (k+32) i (i+1))∧rd N 1177=toWord (dest (i+1)) ∧
    ∀ j,j≠1140→j≠1133→j≠1135→j≠1177→ rd N j=rd s.M j:=by
  have hs:=h.size
  have hm:=g.short
  have hcap:=g.cap;unfold row at hcap
  have hl:=row_bound (by omega:work+(k+r)*(k+32)≤2^34) (by omega:i < k+r)
  have hq:row (k+32) i+k-n=row (k+32) i+(i+1):=by omega
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z291,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    try intro hj'' hj'''
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z291,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hy,hz,h.cs.width,sub_toWord,plusWord,dup,row_next,h.cs.dim,
        Nat.add_sub_cancel,hq,cell]
def getScale:=XIR.seq Last.z292.ir Last.z293.ir
theorem getScale_run (I:Array Word) (h:Config k r s.M)
    (hx:rd s.M 1135=toWord x) (hy:rd s.M 1133=toWord y) (hu:x < 2^64) :
    let N:=(semXIR I getScale s).M
    Config k r N∧rd N 1139=rd s.M x∧rd N 1135=toWord (x+1) ∧
    rd N 1131=toWord y ∧ ∀ j,j≠1139→j≠1135→j≠1131→ rd N j=rd s.M j:=by
  have hs:=h.size
  have ho:rd s.M 1101=toWord 1:=h.one
  refine ⟨h.move (inv_sem I (by simp +decide [getScale,Last.z292,Last.z293,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    try intro hj''
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [getScale,Last.z292,Last.z293,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hx,hy,ho,plusWord,dup,toNat_toWord]
theorem reduceStep (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i < p) (hp:p < k) (hx:rd s.M 1135=toWord (cell (k+32) i p))
    (hy:rd s.M 1133=toWord (cell (k+32) i k)) (hz:rd s.M 1177=toWord (dest p)) :
    let N:=(semXIR I Last.z305.ir s).M
    Config k r N∧rd N 1135=toWord (cell (k+32) i (p+1)) ∧
    rd N 1177=toWord (dest (p+1)) ∧
    (∀ c < 32,buf N (k+32) i (k+c)=buf s.M (k+32) i (k+c) -
      buf s.M (k+32) i p * X s.M p c) ∧
    ∀ j,shield j→notRow k i j→ rd N j=rd s.M j:=by
  obtain ⟨hc,he,hp',hy',hf⟩:=getScale_run I h hx hy
    (cell_bound g.toGeometry (by omega) (by omega))
  have hr:=(hf _ (by decide) (by decide) (by decide)).trans hz
  have hs:cell (k+32) i k+32≤2^34:=by
    have:=g.cap;unfold row at this
    have:=row_bound (by omega:work+(k+r)*(k+32)≤2^34) (by omega:i < k+r)
    unfold cell;omega
  have hl:work≤cell (k+32) i k:=by unfold cell row;omega
  have hd:=dest_bound hp.le g
  have hh:=scaleSpan I hc.valid hc.size (by unfold dstOK;decide) (by unfold dstOK;decide)
    (by decide) (by decide) (by decide) hr hy' hc.one (by unfold work at hl;omega)
    (n:=32) (by unfold work at hd;omega) hs hd.1 (Or.inl (by omega))
    (c:=203) (d:=1104) (by decide) (by decide) hc.cs.step (m:=32) le_rfl (by decide)
    (by decide) (by decide)
  rw [show semXIR I Last.z305.ir s=semXIR I (.loopK 203 1104 (toWord 32) (scaleCell 1177 1131))
      (semXIR I getScale s) by simp only [Last.z305,Last.z304,Op.ir,semXIR_seq,getScale];rfl]
  unfold work at hl
  refine ⟨hc.move hh.valid hh.size
    (fun j hj hj' => hh.frame _ (by unfold Pivot.guard;omega) (by omega)),
    ?_,by rw [dest_step];exact hh.x,?_,?_⟩
  · rw [hh.frame _ (by unfold Pivot.guard;decide) (by omega),hp',cell,cell];congr 1
  · intro c hcl
    have he':=hh.updated c hcl
    rw [he,hf _ (by omega) (by omega) (by omega),hf _ (by omega) (by omega) (by omega)] at he'
    rw [buf,buf,show cell (k+32) i (k+c)=cell (k+32) i k+c by rw [cell,cell,add_assoc]]
    exact he'
  intro j hj hj';unfold shield at hj
  exact (hh.frame _ (by unfold Pivot.guard;omega) hj').trans (hf _ (by omega) (by omega) (by omega))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveReduce
section SourceFrontCheckSolveReduced
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def saved (j:Nat):=shield j∧j≠1140∧j≠1133
structure Reduced (M:Mem) (k r i n:Nat) (N:Mem):Prop where
  cfg:Config k r N
  row:rd N 1140=toWord (Pivot.row (k+32) i)
  rhs:rd N 1133=toWord (cell (k+32) i k)
  ptr:rd N 1135=toWord (cell (k+32) i (i+1+n))
  out:rd N 1177=toWord (dest (i+1+n))
  done : ∀ c < 32,buf N (k+32) i (k+c)=buf M (k+32) i (k+c) -
    ∑ j∈Ico (i+1) (i+1+n),buf M (k+32) i j * X M j c
  frame : ∀ j,saved j→notRow k i j→ rd N j=rd M j
theorem Reduced.low (h:Reduced M k r i n N) (hj:saved j) (hl:j < work) :
    rd N j=rd M j:=h.frame _ hj (notRow_small hl)
theorem reduce (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i+1+n=k) (hx:rd s.M 1140=toWord (row (k+32) (i+1)))
    (hy:rd s.M 1132=toWord n) (hz:rd s.M 1176=toWord (dest (i+1))) :
    Reduced s.M k r i n (semXIR I (frontIR k) s).M:=by
  obtain ⟨hc,hr,hh,hp,hq,hf⟩:=reducePre I g h hi hx hy hz
  have hm:=g.short
  rw [frontIR,semXIR_seq]
  refine run_prefix I Last.z305.ir (fun j q => Reduced s.M k r i j q.M)
    hc.valid (by decide) (by decide) (by decide) (by lia) (by decide)
    ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hy) (by lia) ?_ ?_
  · refine ⟨hc.start (by decide) (by decide) _ _,?_,?_,?_,?_,?_,?_⟩
    · rw [entryK_frame _ (by decide) (by decide),hr]
    · rw [entryK_frame _ (by decide) (by decide),hh]
    · rw [entryK_frame _ (by decide) (by decide),hp]
    · rw [entryK_frame _ (by decide) (by decide),hq]
    · intro c hc'
      have:=cell_lo (k+32) i (k+c)
      simp only [Nat.add_zero,Ico_self,Finset.sum_empty,sub_zero,buf]
      rw [entryK_frame _ (by lia) (by unfold cTmp;lia),
         hf _ (by lia) (by lia) (by lia) (by lia)]
    intro j hj _;unfold saved shield at hj
    exact (entryK_frame _ (by lia) (by unfold cTmp;lia)).trans
      (hf _ (by lia) (by lia) (by lia) (by lia))
  intro j q hj ht
  obtain ⟨hc',hp',hq',hv,hf'⟩:=reduceStep I g ht.cfg (by lia) (by lia)
    ht.ptr ht.rhs ht.out
  refine ⟨hc'.after (by decide) (by decide),?_,?_,?_,?_,?_,?_⟩
  · rw [rd_decS (by decide),hf' _ (by unfold shield;decide) (notRow_small (by decide)),ht.row]
  · rw [rd_decS (by decide),hf' _ (by unfold shield;decide) (notRow_small (by decide)),ht.rhs]
  · rw [rd_decS (by decide),hp',add_assoc (i+1) j 1]
  · rw [rd_decS (by decide),hq',add_assoc (i+1) j 1]
  · intro c hc₀
    have hd:=dest_bound (by lia:i+1+j≤k) g
    have hl:=cell_lo (k+32) i (k+c)
    have hl':=cell_lo (k+32) i (i+1+j)
    have e₁:buf q.M (k+32) i (i+1+j)=buf s.M (k+32) i (i+1+j) :=
      congrArg scalar (ht.frame _ (by unfold saved shield;omega)
        (notRow_of (Or.inr (by lia)) (by lia)))
    have e₂:X q.M (i+1+j) c=X s.M (i+1+j) c :=
      congrArg scalar (ht.low (by unfold saved shield;omega) (by lia))
    have e₃:=hv c hc₀
    rw [ht.done c hc₀,e₁,e₂,← sub_add_eq_sub_sub] at e₃
    rw [← add_assoc (i+1) j 1,sum_Ico_succ_top (by lia)]
    exact (congrArg scalar (rd_decS (by lia:202≠cell (k+32) i (k+c)) _)).trans e₃
  intro x hh₁ hnr
  exact (rd_decS (by unfold saved shield at hh₁;lia) _).trans
    ((hf' _ hh₁.1 hnr).trans (ht.frame _ hh₁ hnr))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveReduced
section SourceFrontCheckSolveExport
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def slot (j:Nat):=held j∧j≠1117∧j≠1121∧j≠1133
theorem cp (I:Array Word) (h:Config k r s.M) (hx:rd s.M 1133=toWord x)
    (hy:rd s.M 1117=toWord y) (hu:x < 2^64) (hl:65536≤y) (hm:y < 2^34) :
    let N:=(semXIR I Last.z313.ir s).M
    Config k r N∧rd N 1133=toWord (x+1)∧rd N 1117=toWord (y+1) ∧
    rd N y=rd s.M x ∧ ∀ j,slot j→j≠y→ rd N j=rd s.M j:=by
  have hs:=h.size
  let t:=semXIR I Last.z309.ir s
  have hv:Inv t.M:=inv_sem I (by simp +decide [Last.z309,Op.ir,WF]) h.valid
  have ht:2^34≤t.M.size:=(size_sem ..).symm ▸ hs
  have hf (j:Nat) (hj:j≠1121):rd t.M j=rd s.M j:=by
    simp only [t,Last.z309,Op.ir,semXIR,rd_set_ne hj.symm]
  have he:rd t.M 1121=rd s.M x:=by
    simp only [t,Last.z309,Op.ir,semXIR,rd_set_self (by lia:1121 < s.M.size),hx,toNat_toWord hu]
  obtain ⟨hz,hg,hv'⟩:=store_sem I t hv (v:=1121) (by decide) (by decide)
    ((hf _ (by decide)).trans hy) (by unfold regs;lia) (by lia) (hm.trans_le ht)
  let q:=semXIR I (.store 1117 1121) t
  have hq:2^34≤q.M.size:=(size_sem ..).symm ▸ ht
  have hh (j:Nat) (hj:8 < j) (hj':j≠y) (hj₀:j≠1121) :
      rd q.M j=rd s.M j:=(hg _ hj' (by unfold cTmp;lia)).trans (hf _ hj₀)
  have hf' (j:Nat) (hj:j≠1117) (hj':j≠1133) :
      rd (semXIR I Last.z311.ir q).M j=rd q.M j:=by
    simp (disch:=omega) only [Last.z311,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have ho:rd q.M 1101=toWord 1:=(hh _ (by decide) (by lia) (by decide)).trans h.one
  have hp:=(hh _ (by decide) (by lia) (by decide)).trans hx
  have hd:=(hh _ (by decide) (by lia) (by decide)).trans hy
  rw [Last.z313,Last.z312,Op.ir,Op.ir,semXIR_seq,semXIR_seq,
      show Last.z310.ir = .store 1117 1121 by rfl]
  change Config _ _ (semXIR I Last.z311.ir q).M∧_
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z311,Op.ir,WF]) hv')
    ((size_sem ..).symm ▸ hq) ?_,?_,?_,?_,?_⟩
  · intro j hj hj'
    exact (hf' _ (by lia) (by lia)).trans (hh _ (by lia) (by lia) (by lia))
  · change rd (semXIR I Last.z311.ir q).M _=_
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z311,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ho,hp,plusWord]
  · change rd (semXIR I Last.z311.ir q).M _=_
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z311,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ho,hd,plusWord]
  · exact (hf' _ (by lia) (by lia)).trans (hz.trans he)
  intro j hj hj';unfold slot held at hj
  exact (hf' _ (by lia) (by lia)).trans (hh _ (by lia) hj' (by lia))
structure Copying (M:Mem) (k r i n:Nat) (N:Mem):Prop where
  cfg:Config k r N
  x:rd N 1133=toWord (cell (k+32) i k+n)
  y:rd N 1117=toWord (dest i+n)
  pos:rd N 1176=toWord (dest i)
  done : ∀ j < n,rd N (dest i+j)=rd M (cell (k+32) i k+j)
  frame : ∀ j,slot j→j≠1176→(j < dest i∨dest i+n≤j)→ rd N j=rd M j
theorem Copying.shift (h:Copying M k r i n N) (hc:Config k r P)
    (hf : ∀ j,held j→ rd P j=rd N j):Copying M k r i n P :=
  ⟨hc,(hf _ (by unfold held;decide)).trans h.x,(hf _ (by unfold held;decide)).trans h.y,
    (hf _ (by unfold held;decide)).trans h.pos,
    fun j hj => (hf _ (by unfold held dest result;lia)).trans (h.done _ hj),
    fun j hj hz hptr => (hf _ hj.1).trans (h.frame _ hj hz hptr)⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveExport
section SourceFrontCheckSolveEmit
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem startCp (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1133=toWord (cell (k+32) i k))
    (hy:rd s.M 1176=toWord (dest (i+1))) :
    Copying s.M k r i 0 (semXIR I Last.z308.ir s).M:=by
  have hs:=h.size
  have hc:rd s.M 1104=toWord 32:=h.cs.step
  have hu:=(dest_bound hi.le g).2;unfold work at hu
  refine ⟨h.move (inv_sem I (by simp +decide [Last.z308,Op.ir,WF]) h.valid)
    ((size_sem ..).symm ▸ hs) ?_,?_,?_,?_,by intros;lia,?_⟩
  all_goals
    try intro j hj hj';try unfold slot held at hj
    try intro hpos
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z308,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        hx,hy,hc,dest_step,sub_toWord,Nat.add_sub_cancel,Nat.add_zero,dup]
theorem stepCp (I:Array Word) (g:Small k r) (hi:i < k)
    (hn:n < 32) (h:Copying M k r i n s.M) :
    Copying M k r i (n+1) (semXIR I Last.z313.ir s).M:=by
  have hu:=g.cap;unfold row at hu
  have hs:=row_bound (by omega:work+(k+r)*(k+32)≤2^34) (by omega:i < k+r)
  have hx:work≤cell (k+32) i k:=by unfold cell row;omega
  have hd:=dest_bound hi.le g
  obtain ⟨hc,hx',hy',he,hf⟩:=cp I h.cfg h.x h.y (by unfold cell;omega)
    (by omega) (by unfold work at hd;omega)
  refine ⟨hc,hx',hy',(hf _ (by unfold slot held;decide) (by omega)).trans h.pos,?_,?_⟩
  · intro j hj
    by_cases hn':j=n
    · subst j;rw [he]
      have hl:=cell_lo (k+32) i k
      exact h.frame _ (by unfold slot held;omega) (by omega) (by omega)
    exact (hf _ (by unfold slot held;omega) (by omega)).trans (h.done _ (by omega))
  intro j hj hj' hp
  exact (hf _ hj (by omega)).trans (h.frame _ hj hj' (by omega))
theorem emit (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i < k) (hx:rd s.M 1133=toWord (cell (k+32) i k))
    (hy:rd s.M 1176=toWord (dest (i+1))) (hc:rd s.M 1132=toWord n) :
    let N:=(semXIR I Last.z317.ir s).M
    Config k r N∧rd N 1132=toWord (n+1)∧rd N 1176=toWord (dest i) ∧
    (∀ c < 32,X N i c=buf s.M (k+32) i (k+c)) ∧
    ∀ j,slot j→j≠1132→j≠1176→(j < dest i∨dest i+32≤j)→ rd N j=rd s.M j:=by
  have h₀:=startCp I g h hi hx hy
  have h₁:=loop I Last.z313.ir (Copying s.M k r i) h₀ (fun h => h.cfg)
    (fun h => h.shift) (c:=202) (n:=32) (by decide) (by decide) (by decide)
    (fun _ _ hn => stepCp I g hi hn)
  obtain ⟨hv,hs,hp,hf⟩:=bumpPtr_run I h₁.cfg.valid h₁.cfg.size (p:=1132)
    (by decide) (by decide) h₁.cfg.one
    ((h₁.frame _ (by unfold slot held;decide) (by decide)
      (by unfold dest result;lia)).trans hc)
  rw [Last.z317,Last.z316,Op.ir,Op.ir,semXIR_seq,semXIR_seq,
    show Last.z315.ir=bumpPtr 1132 by rfl,
    show Last.z314.ir = .loopK 202 1100 (toWord 32) Last.z313.ir by rfl]
  refine ⟨h₁.cfg.move hv hs (fun j hj hj' => hf _ (by lia)),hp,
     (hf _ (by decide)).trans h₁.pos,?_,fun j hj hj' hz hr =>
       (hf _ hj').trans (h₁.frame _ hj hz hr)⟩
  intro c hc
  rw [X,hf _ (by unfold dest result;lia),h₁.done _ hc,buf,cell,cell,add_assoc]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveEmit
section SourceFrontCheckSolveRow
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def rowIR (k:Nat):=XIR.seq (frontIR k) Last.z317.ir
def away (i j:Nat):=j < dest i∨dest i+32≤j
def rowKeep (j:Nat):=locked j∨j=1140
theorem row_run (I:Array Word) (g:Small k r) (h:Config k r s.M)
    (hi:i+1+n=k) (hx:rd s.M 1140=toWord (row (k+32) (i+1)))
    (hy:rd s.M 1132=toWord n) (hz:rd s.M 1176=toWord (dest (i+1))) :
    let N:=(semXIR I (rowIR k) s).M
    Config k r N∧rd N 1140=toWord (row (k+32) i)∧rd N 1132=toWord (n+1) ∧
    rd N 1176=toWord (dest i) ∧
    (∀ c < 32,X N i c=buf s.M (k+32) i (k+c) -
       ∑ j∈Ico (i+1) k,buf s.M (k+32) i j * X s.M j c) ∧
    ∀ j,locked j→away i j→notRow k i j→ rd N j=rd s.M j:=by
  have h₀:=reduce I g h hi hx hy hz
  obtain ⟨hv,hp,hq,he,hf⟩:=emit I g h₀.cfg (by lia:i < k) h₀.rhs
    ((h₀.low (by unfold saved shield;decide) (by decide)).trans hz)
    ((h₀.low (by unfold saved shield;decide) (by decide)).trans hy)
  rw [rowIR,semXIR_seq]
  refine ⟨hv,(hf _ (by unfold slot held;decide) (by decide) (by decide)
    (by unfold dest result;lia)).trans h₀.row,hp,hq,?_,?_⟩
  · intro c hc
    have:=h₀.done c hc
    rw [hi] at this
    exact (he _ hc).trans this
  intro j hj ha hn;unfold locked at hj
  exact (hf _ (by unfold slot held;lia) (by lia) (by lia) ha).trans
    (h₀.frame _ (by unfold saved shield;omega) hn)
def exported (k j:Nat):=j < result∨result+k*32≤j
def resident (k j:Nat):=j < work∨work+k*(k+32)≤j
structure Solved (M:Mem) (k r n:Nat) (N:Mem):Prop where
  cfg:Config k r N
  row:rd N 1140=toWord (Pivot.row (k+32) (k-n))
  cnt:rd N 1132=toWord n
  out:rd N 1176=toWord (dest (k-n))
  done : ∀ i,k-n≤ i→i < k → ∀ c < 32,X N i c=buf M (k+32) i (k+c) -
    ∑ j∈Ico (i+1) k,buf M (k+32) i j * X N j c
  rest : ∀ i < k-n,∀ c < k+32,buf N (k+32) i c=buf M (k+32) i c
  frame : ∀ j,locked j→exported k j→ resident k j→ rd N j=rd M j
theorem Solved.shift (h:Solved M k r n N) (hc:Config k r P)
    (hf : ∀ j,held j→ rd P j=rd N j):Solved M k r n P:=by
  have hx:X P=X N:=by
    funext i c;exact congrArg scalar (hf _ (by unfold held dest result;lia))
  have hb:buf P (k+32)=buf N (k+32):=by
    funext i c;exact congrArg scalar (hf _ (by unfold held;have:=cell_lo (k+32) i c;lia))
  refine ⟨hc,(hf _ (by unfold held;decide)).trans h.row,(hf _ (by unfold held;decide)).trans h.cnt,
    (hf _ (by unfold held;decide)).trans h.out,by rw [hx];exact h.done,by rw [hb];exact h.rest,
    fun j hj hx hy => (hf _ ⟨hj.1,hj.2.1⟩).trans (h.frame _ hj hx hy)⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveRow
section SourceFrontCheckSolveStep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
theorem solvedStep (I:Array Word) (g:Small k r) (hn:n < k)
    (h:Solved M k r n s.M):Solved M k r (n+1) (semXIR I (rowIR k) s).M:=by
  let i:=k-(n+1)
  let N:=(semXIR I (rowIR k) s).M
  have hi:i+1+n=k:=by unfold i;lia
  have hr:k-n=i+1:=by lia
  obtain ⟨hc,hx,hy,hz,he,hf⟩:=row_run I g h.cfg hi (hr ▸ h.row) h.cnt (hr ▸ h.out)
  have same (p:Nat) (hp:p≤ i) (c:Nat) (hc':c < k+32) (hz:p < i∨c < k) :
      buf N (k+32) p c=buf M (k+32) p c:=by
    have hs:work≤cell (k+32) p c:=by unfold cell row;lia
    have hd:=dest_bound (by lia:i≤k) g
    exact (congrArg scalar (hf _ (by unfold work at hs;unfold locked;lia)
      (by unfold away;lia) (notRow_of (by lia) hc'))).trans (h.rest _ (by lia) _ hc')
  have keep (p c:Nat) (hp:i < p) (hp':p < k) (hc':c < 32) :
      X N p c=X s.M p c:=by
    have hd:=dest_bound hp'.le g
    exact congrArg scalar (hf _ (by unfold locked;lia) (by unfold away dest;lia)
      (notRow_small (by lia)))
  refine ⟨hc,hx,hy,hz,?_,fun p hp c hc' => same _ (by unfold i;lia) _ hc'
    (Or.inl hp),?_⟩
  · intro p hp hp' c hc'
    have hz : ∀ j∈Ico (p+1) k,X N j c=X s.M j c:=by
      intro j hj;rw [mem_Ico] at hj;exact keep j c (by unfold i;lia) hj.2 hc'
    have hsum:(∑ j∈Ico (p+1) k,buf M (k+32) p j * X N j c) =
        ∑ j∈Ico (p+1) k,buf M (k+32) p j * X s.M j c :=
      sum_congr rfl (fun j hj => by rw [hz _ hj])
    rw [hsum]
    by_cases hi':p=i
    · subst p
      rw [he _ hc',h.rest _ (by lia) _ (by lia)]
      congr 1
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_Ico] at hj
      rw [h.rest _ (by lia) j (by lia)]
    rw [keep _ _ (by unfold i;lia) hp' hc',h.done _ (by change i≤p at hp;lia) hp' _ hc']
  intro j hj he' hr'
  have h₁:away i j:=by unfold exported at he';unfold away dest;lia
  have h₂:notRow k i j:=by
    have:=sep_row (k+32) (by lia:i < k)
    unfold resident at hr';unfold notRow cell;unfold row at *;lia
  exact (hf _ hj h₁ h₂).trans (h.frame _ hj he' hr')
def outputIR (k:Nat):=XIR.blk [.op .or 1140 1109 1109,.const 1132 0,.const 1176 (toWord (dest k))]
def solveIR (k:Nat):=XIR.seq (outputIR k) (.loopK 201 1100 (toWord k) (rowIR k))
theorem last_solve:Last.z320.ir=solveIR 256:=rfl
theorem middle_solve:Middle.z380.ir=solveIR 4096:=rfl
theorem solve (I:Array Word) (g:Small k r) (h:Config k r s.M) :
    Solved s.M k r k (semXIR I (solveIR k) s).M:=by
  have hs:=h.size
  have hf (j:Nat) (hj:j≠1140) (hj':j≠1132) (hj'':j≠1176) :
      rd (semXIR I (outputIR k) s).M j=rd s.M j:=by
    simp (disch:=omega) only [outputIR,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have h₀:Solved s.M k r 0 (semXIR I (outputIR k) s).M:=by
    refine ⟨h.move (inv_sem I (by simp +decide [outputIR,WF,Prim.dst]) h.valid)
      ((size_sem ..).symm ▸ hs) (fun j hj hj' => hf _ (by lia) (by lia) (by lia)),
      ?_,?_,?_,by intros;lia,?_,?_⟩
    · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [outputIR,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
         rd_set_ne,h.cs.low,dup,row,Nat.sub_zero]
    · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [outputIR,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne];rfl
    · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [outputIR,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,Nat.sub_zero]
    · intro i _ c _
      have:=cell_lo (k+32) i c
      exact congrArg scalar (hf _ (by lia) (by lia) (by lia))
    intro j hj _ _;unfold locked at hj;exact hf _ (by lia) (by lia) (by lia)
  rw [solveIR,semXIR_seq]
  exact loop I (rowIR k) (Solved s.M k r) h₀ (fun h => h.cfg)
    (fun h => h.shift) (by decide) (by decide) (by have:=g.short;lia)
    (fun _ _ hn => solvedStep I g hn)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveStep
section SourceFrontCheckSolveFinish
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
open RecursionFast Lvm.X Pivot LU Correct Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri
open Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b:Nat} {M N P:Mem} {Q:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
def scratchFree (k j:Nat):=locked j∧exported k j∧confined k j
theorem combine {amp:Nat→K} (h:Progress Q M z amp k N) (hs:Solved N k r k P) :
    Repaired k r Q (X P) z (U N) amp:=by
  refine ⟨h.eq,?_⟩
  intro i hi c hc
  rw [hs.done _ (by lia) hi c hc,h.hit _ hi c hc]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [h.coeff _ hi j (mem_Ico.mp hj).2]
def postIR (k:Nat):=XIR.seq (propagation k) (.seq (solveIR k) Last.z321.ir)
theorem last_post:Last.z323.ir=postIR 256:=rfl
theorem middle_post:Middle.z383.ir=postIR 4096:=rfl
structure Result (M:Mem) (k r:Nat) (N:Mem):Prop where
  cfg:Config k r N
  flag:rd N 1114=1
  frame : ∀ j,scratchFree k j→j≠1114→ rd N j=rd M j
theorem post (I:Array Word) (g:Small k r) (hv:Verified M D L z s.M) :
    let N:=(semXIR I (postIR k) s).M
    Result s.M k r N ∧ ∃ u,Repaired k r (buf M (k+32)) (X N) z u (magnitude M D z):=by
  have h₀:=propagate I g hv
  have h₁:=solve I g h₀.cfg
  let q:=semXIR I (solveIR k) (semXIR I (propagation k) s)
  have hs:2^34≤q.M.size:=h₁.cfg.size
  have hf (j:Nat) (hj:j≠1114) :
      rd (semXIR I Last.z321.ir q).M j=rd q.M j:=by
    simp only [Last.z321,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne hj.symm]
  have hX:X (semXIR I Last.z321.ir q).M=X q.M:=by
    funext p c
    exact congrArg scalar (hf _ (by unfold dest result;lia))
  rw [postIR,semXIR_seq,semXIR_seq]
  refine ⟨⟨h₁.cfg.move (inv_sem I (by simp +decide [Last.z321,Op.ir,WF]) h₁.cfg.valid)
    ((size_sem ..).symm ▸ hs) (fun j hj hj' => hf _ (by lia)),?_,?_⟩,
      U (semXIR I (propagation k) s).M,?_⟩
  · change rd (semXIR I Last.z321.ir q).M 1114=1
    simp only [Last.z321,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self (by lia:1114 < q.M.size)]
  · intro j hj he
    exact (hf _ he).trans ((h₁.frame j hj.1 hj.2.1 hj.2.2.2).trans
       (h₀.frame _ hj.1 hj.2.2))
  rw [hX]
  exact combine h₀ h₁
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Solve
end SourceFrontCheckSolveFinish
section SourceFrontCheckOuterLoop
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control
open RecursionFast Lvm.X Quad.Recovery.Masks
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500
variable {P Q:Mem→Prop} {good:Nat→Prop} {n k m:Nat} {I:Array Word}
    {p:XIR} {s:St}
def Initial (P:Mem→Prop):Prop :=
  ∀ M N:Mem,N.size=M.size →
    (∀ i,(i < 1100∨1115 < i)→ rd N i=rd M i)→P M→P N
theorem bootstrap_search (hp:Stable P) (hq:Stable Q) (hi:Initial P)
    (ha:Action I p (fun M => Constants k m M∧P M) Q good n)
    (h:Inv s.M) (hs:1116 < s.M.size) (hn:n < 2^64)
    (src:P s.M) (he : ∃ i < n,good i) :
    Q (semXIR I (.seq (bootstrap k m) (run n p)) s).M:=by
  obtain ⟨hr,hc,hz,heq,hf⟩:=initialized I k m h hs
  rw [semXIR_seq]
  refine search ?_ hq ha hr hn hc.max hz ⟨hc,hi _ _ heq hf src⟩ he
  exact fun M N hmn h => ⟨keep_constants _ _ M N hmn h.1,hp M N hmn h.2⟩
def favorable {g r m:Nat} (family:Fin r→Finset (Fin g))
    (bad:Finset (Fin g × Fin m)) (i:Nat) :=
  ∃ hi:i < r,(bad.filter fun p => p.1∈family ⟨i,hi⟩).card≤1
theorem run_middle (bad:Finset (Fin 7 × Fin 1728)) (hb:bad.card≤4)
    (hp:Stable P) (hq:Stable Q) (hi:Initial P)
    (ha:Action I Middle.z387.ir (fun M => Constants 4096 5184 M∧P M) Q
      (favorable middle bad) 5)
    (h:Inv s.M) (hs:1116 < s.M.size) (src:P s.M) :
    Q (semXIR I solveMiddle s).M:=by
  rw [shape_middle,bootstrap_middle]
  obtain ⟨i,he⟩:=middle_one bad hb
  exact bootstrap_search hp hq hi ha h hs (by decide) src ⟨i.val,i.isLt,i.isLt,he⟩
theorem run_last (bad:Finset (Fin 3 × Fin 348)) (hb:bad.card≤5)
    (hp:Stable P) (hq:Stable Q) (hi:Initial P)
    (ha:Action I Last.z327.ir (fun M => Constants 256 352 M∧P M) Q
      (favorable last bad) 3)
    (h:Inv s.M) (hs:1116 < s.M.size) (src:P s.M) :
    Q (semXIR I solveLast s).M:=by
  rw [shape_last,bootstrap_last]
  obtain ⟨i,he⟩:=last_one bad hb
  exact bootstrap_search hp hq hi ha h hs (by decide) src ⟨i.val,i.isLt,i.isLt,he⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control
end SourceFrontCheckOuterLoop
section SourceFrontCheckTrialMap
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
structure Rows (r:Nat) (C:Site g→V K k) (obs:Fin 32→Site g→K)
    (mask:Finset (Index g m)) (A:Buf K) where
  addr:Nat→Option (Index g m)
  covers : ∀ s∈mask,∃ i < k+r,addr i=some s
  contained : ∀ i < k+r,∀ s,addr i=some s→s∈mask
  distinct : ∀ i < k+r,∀ j < k+r,∀ s,addr i=some s→addr j=some s→i=j
  coeff : ∀ i < k+r,∀ s,addr i=some s → ∀ a:Fin k,A i a.val=C (point s) a
  value : ∀ i < k+r,∀ s,addr i=some s → ∀ l:Fin 32,A i (k+l.val)=obs l (point s)
  zero : ∀ i < k+r,addr i=none → ∀ j < k+32,A i j=0
theorem swap_bound {i j p n:Nat} (hi:i < n) (hj:j < n) (hp:p < n) :
    Equiv.swap i j p < n:=by
  by_cases h:p=i
  · subst p;simpa using hj
  by_cases h':p=j
  · subst p;simpa using hi
  rw [Equiv.swap_apply_of_ne_of_ne h h'];exact hp
def Rows.swap (h:Rows r C obs mask A) (i j:Nat) (hi:i < k+r) (hj:j < k+r) :
    Rows r C obs mask (exchange i j A) where
  addr p:=h.addr (Equiv.swap i j p)
  covers s hs:=by
    obtain ⟨p,hp,he⟩:=h.covers s hs
    exact ⟨Equiv.swap i j p,swap_bound hi hj hp,by simpa using he⟩
  contained p hp:=h.contained _ (swap_bound hi hj hp)
  distinct p hp q hq s h₁ h₂ :=
    (Equiv.swap i j).injective (h.distinct _ (swap_bound hi hj hp) _ (swap_bound hi hj hq) s h₁ h₂)
  coeff p hp:=h.coeff _ (swap_bound hi hj hp)
  value p hp:=h.value _ (swap_bound hi hj hp)
  zero p hp:=h.zero _ (swap_bound hi hj hp)
theorem Rows.reorder (h:Rows r C obs mask A) (hb:Reordered (k+r) A B) :
    Nonempty (Rows r C obs mask B):=by
  induction hb with
  | refl => exact ⟨h⟩
  | swap _ i j hi hj ih =>
    obtain ⟨h'⟩:=ih;exact ⟨h'.swap i j (by lia) hj⟩
def ix:Fin k ⊕ Fin r→Nat
  | .inl j => j.val
  | .inr j => k+j.val
theorem ix_bound (p:Fin k ⊕ Fin r):ix p < k+r:=by
  cases p <;> simp only [ix] <;> omega
theorem ix_inj:Function.Injective (@ix k r):=by
  intro p q h
  cases p <;> cases q <;> simp only [ix,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at * <;> lia
theorem ix_surj (hi:i < k+r) : ∃ p:Fin k ⊕ Fin r,ix p=i:=by
  by_cases h:i < k
  · exact ⟨.inl ⟨i,h⟩,rfl⟩
  exact ⟨.inr ⟨i-k,by lia⟩,by simp only [ix];lia⟩
theorem raw_ix (A:Buf K) (p:Fin k ⊕ Fin r) (j:Fin k) :
    raw A k r p j=A (ix p) j.val:=by cases p <;> rfl
theorem val_ix (A:Buf K) (p:Fin k ⊕ Fin r) (l:Fin 32) :
    received A k r l p=A (ix p) (k+l.val):=by cases p <;> rfl
def Rows.sample (h:Rows r C obs mask A) :
    Sample C obs mask (raw A k r) (received A k r) where
  row p:=h.addr (ix p)
  covers s hs:=by
    obtain ⟨i,hi,he⟩:=h.covers _ hs
    obtain ⟨p,rfl⟩:=ix_surj hi
    exact ⟨p,he⟩
  contained i:=h.contained _ (ix_bound i)
  distinct i j s hi hj:=ix_inj (h.distinct _ (ix_bound i) _ (ix_bound j) s hi hj)
  selected i s he:=by
    refine ⟨?_,?_⟩
    · funext a;rw [raw_ix];exact h.coeff _ (ix_bound i) s he a
    intro l;rw [val_ix];exact h.value _ (ix_bound i) s he l
  padded i he:=by
    refine ⟨?_,?_⟩
    · funext a;rw [raw_ix];exact h.zero _ (ix_bound i) he _ (by lia)
    intro l;rw [val_ix];exact h.zero _ (ix_bound i) he _ (by lia)
theorem Rows.full (h:Rows r C obs mask A)
    {v:V K k} {bad:Finset (Site g)} {obs':Site g→K}
    (hc:Conditions C obs' v bad m a b) (hm:a < mask.card) :
    Full k (k+r) A:=by
  intro x y he
  apply h.sample.independent hc hm
  funext p
  have hp:=congrFun he (⟨ix p,ix_bound p⟩:Fin (k+r))
  cases p <;> exact hp
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialMap
section SourceFrontCheckTrialInput
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
structure Input (g m k:Nat) (C:Site g→V K k) (obs:Fin 32→Site g→K) (M:Mem):Prop where
  coeff : ∀ s:Index g m,∀ a:Fin k,
    scalar (rd M (source + (s.1.val*m+s.2.val)*(k+32) + a.val))=C (point s) a
  value : ∀ s:Index g m,∀ l:Fin 32,
    scalar (rd M (source + (s.1.val*m+s.2.val)*(k+32) + (k+l.val)))=obs l (point s)
def Output (truth:Fin 32→V K k) (M:Mem):Prop :=
  ∀ (l:Fin 32) (a:Fin k),X M a.val l.val=truth l a
theorem Input.move (h:Input g m k C obs M)
    (hf : ∀ j,source≤j→j < source+g*m*(k+32)→ rd N j=rd M j) :
    Input g m k C obs N:=by
  have hb (s:Index g m) (j:Nat) (hj:j < k+32) :
      source + (s.1.val*m+s.2.val)*(k+32) + j < source+g*m*(k+32):=by
    have hx:=Nat.mul_le_mul_right m s.1.isLt
    rw [Nat.succ_mul] at hx
    have h:=Nat.mul_le_mul_right (k+32) (show s.1.val*m+s.2.val+1≤g*m by lia)
    rw [Nat.add_mul,one_mul] at h
    lia
  constructor
  · intro s a; rw [hf _ (by lia) (hb _ _ (by lia)),h.coeff]
  · intro s l; rw [hf _ (by lia) (hb _ _ (by lia)),h.value]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialInput
section SourceFrontCheckTrialMiddle
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
open Copy
def groups (n:Nat) (j:Fin 3):Nat :=
  if j.val=0 then groupA n else if j.val=1 then groupB n else groupC n
theorem group_lt : ∀ n:Fin 5,∀ j:Fin 3,groups n.val j < 7:=by decide +kernel
def group (n:Fin 5) (j:Fin 3):Fin 7:=⟨groups n.val j,group_lt n j⟩
theorem group_inj (n:Fin 5):Function.Injective (group n) :=
  fun x y => (by decide +kernel : ∀ a:Fin 5,∀ b c:Fin 3,group a b=group a c→b=c) n x y
theorem group_mem : ∀ n:Fin 5,∀ p:Fin 7,p∈middle n ↔ ∃ j,group n j=p:=by decide +kernel
def triple (i:Nat) (hi:i < 5184):Fin 3:=⟨i/1728,by lia⟩
def middleIx (n:Fin 5) (i:Nat):Option (Index 7 1728) :=
  if h:i < 5184 then some (group n (triple i h),⟨i%1728,by lia⟩) else none
theorem middleIx_some {n:Fin 5} {s:Index 7 1728} (h:i < 5184) :
    middleIx n i=some s↔s.1=group n (triple i h)∧s.2.val=i%1728:=by
  rw [middleIx,dif_pos h]
  simp [Prod.ext_iff,Fin.ext_iff,eq_comm]
theorem middle_buffer (n:Fin 5) (h:Copy.Selected n.val M N) (hi:i < 5184) (hj:j < 4128) :
    buf N 4128 i j =
    scalar (rd M (source + ((group n (triple i hi)).val * 1728 + i%1728)*4128+j)):=by
  unfold buf cell row
  by_cases h₀:i < 1728
  · rw [Nat.add_assoc,h.a _ (by lia),show (group n (triple i hi)).val=groupA n.val
       by simp [group,groups,triple,Nat.div_eq_of_lt h₀]]
    congr 2;unfold midAddr;lia
  by_cases h₁:i < 3456
  · rw [show work+i*4128+j=work+7133184+((i-1728)*4128+j) by lia,h.b _ (by lia),
       show (group n (triple i hi)).val=groupB n.val
       by simp [group,groups,triple,show i/1728=1 by lia]]
    congr 2;unfold midAddr;lia
  rw [show work+i*4128+j=work+2*7133184+((i-3456)*4128+j) by lia,h.c _ (by lia),
      show (group n (triple i hi)).val=groupC n.val
      by simp [group,groups,triple,show i/1728=2 by lia]]
  congr 2;unfold midAddr;lia
def middle_rows {C:Site 7→V K 4096} {obs:Fin 32→Site 7→K}
    (n:Fin 5) (h:Copy.Selected n.val M N) (hin:Input 7 1728 4096 C obs M) :
    Rows 1088 C obs (cols (middle n) 1728) (buf N 4128) where
  addr:=middleIx n
  covers s hs:=by
    obtain ⟨j,ej⟩:=(group_mem _ _).mp (mem_product.mp hs).1
    have h':j.val*1728+s.2.val < 5184:=by lia
    refine ⟨_,h',(middleIx_some h').mpr ⟨?_,by lia⟩⟩
    rw [←ej,show triple _ h'=j by ext; unfold triple;simp;lia]
  contained i hi s he:=by
    apply mem_product.mpr
    exact ⟨(group_mem _ _).mpr ⟨_,(middleIx_some hi |>.mp he).1.symm⟩,mem_univ _⟩
  distinct i hi j hj s ha hb:=by
    obtain ⟨h₁,h₂⟩:=(middleIx_some hi).mp ha
    obtain ⟨h₃,h₄⟩:=(middleIx_some hj).mp hb
    have:=congrArg Fin.val (group_inj n (h₁.symm.trans h₃))
    change i/1728=j/1728 at this
    lia
  coeff i hi s hs a:=by
    obtain ⟨h₁,h₂⟩:=(middleIx_some hi).mp hs
    rw [middle_buffer n h hi (by lia),←hin.coeff s a,h₁,h₂]
  value i hi s hs l:=by
    obtain ⟨h₁,h₂⟩:=(middleIx_some hi).mp hs
    rw [middle_buffer n h hi (by lia),←hin.value s l,h₁,h₂]
  zero i hi he:=by
    have:i < 5184:=hi
    simp [middleIx,this] at he
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialMiddle
section SourceFrontCheckTrialCore
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
variable {E:Finset (Site g)} {zc loss:Nat}
abbrev Laws (C:Site g→V K k) (obs:Fin 32→Site g→K) (truth:Fin 32→V K k)
    (E:Finset (Site g)) (m zc loss:Nat) :=
  ∀ l,Conditions C (obs l) (truth l) E m zc loss
theorem valid (hc:Laws C obs truth E m zc loss) :
    ∀ s∈mask,s∉Masks.errors E → ∀ l,code C (truth l) (point s)=obs l (point s):=by
  intro p _ hp l
  exact ((hc l).valid _ (fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)) p.2.isLt).symm
theorem unique (hc:Laws C obs truth E m zc loss) (l:Fin 32) :
    ∀ x (S:Finset (Index g m)),zc < S.card →
      (∀ s∈S,code C x (point s)=code C (truth l) (point s))→x=truth l:=by
  intro x S hs h
  refine (hc l).distance _ _ (S.map point) ?_ (by rwa [card_map]) ?_
  · intro i hi
    obtain ⟨p,_,rfl⟩:=mem_map.mp hi
    exact p.2.isLt
  · intro i hi
    obtain ⟨p,hp,rfl⟩:=mem_map.mp hi
    exact h p hp
theorem combined {Z:Mem}
    (hc:Laws C obs truth E m zc loss) (hm:zc+loss+1 < mask.card)
    (hrow:Rows r C obs mask (buf M (k+32))) (hf:Factors M N k r)
    (hv:Verified N D L z Z) :
    ((mask∩Masks.errors E).card≤1→ rd Z 1172≠0) ∧
    (rd Z 1172≠0 → ∀ P:Mem,∀ u,Repaired k r (buf N (k+32)) (X P) z u (magnitude N D z) →
      Output truth P):=by
  obtain ⟨A,B,horder,hfwd,hrev⟩:=hf.algebra
  obtain ⟨hrows⟩:=hrow.reorder horder
  have hfull:=hrows.full (hc 0) (by lia)
  have hchar : ∀ x:K,-x=x:=fun x =>
    neg_eq_of_add_eq_zero_left (Quad.Tasks.OuterSetup.Geometry.EC.twice x)
  have hok:=valid (mask:=mask) hc
  refine ⟨fun h => hv.accepted.mpr
    (complete_mask hfwd hrev hfull hchar hv.choice hrows.sample hok h),?_⟩
  intro h P u hr l a
  have he:=(errors_le (m:=m) E).trans (hc l).few
  exact congrFun (correct_mask hfwd hrev hfull hchar hv.choice hrows.sample hok l hr
    (hv.accepted.mp h) (by lia) (unique hc l)) a
theorem few_eq (sel:Finset (Fin g)) (b:Finset (Index g m)) :
    cols sel m∩b=b.filter (fun p => p.1∈sel):=by
  ext s;simp only [mem_inter,cols,mem_product,mem_univ,true_and,mem_filter,and_comm]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialCore
section SourceFrontCheckTrialFrame
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
def kept (j:Nat):=(190≤j∧j≤198) ∨
  (1178≤j∧(j < result∨result+131072≤j) ∧
    (j < Control.errors∨Control.errors+32≤j) ∧
    (j < corrections∨corrections+4096≤j) ∧
    (j < work∨work+21399552≤j))
def safe (j:Nat):=kept j∨(1100≤j∧j≤1115)
def Frame (M N:Mem) := ∀ j,kept j→ rd N j=rd M j
theorem safe_bound (hj:safe j):(j < work∨work+21399552≤j):=by
  unfold safe kept work at hj; unfold work;lia
theorem safe_copy (hj:safe j):Copy.frozen j:=by
  unfold safe kept at hj; unfold Copy.frozen;lia
theorem safe_fixed (hj:safe j):Correct.fixed j:=by
  unfold safe kept Control.errors at hj
  unfold Correct.fixed Correct.locked Control.errors;lia
theorem safe_not (hj:safe j):j≠1124∧j≠1116∧j≠4∧j≠200:=by
  unfold safe kept at hj;lia
theorem safe_lu (hj:safe j) (h:(k+r)*(k+32)≤21399552) :
    noTouch (k+r) (k+32) j:=by
  have:=safe_bound hj
  unfold safe kept at hj
  unfold noTouch okCell;lia
theorem safe_post (hj:safe j) (h:k≤4096):scratchFree k j:=by
  have hl:=(safe_fixed hj).1
  have hw:=safe_bound hj
  have hk:k*(k+32)≤21399552 :=
    le_trans (Nat.mul_le_mul h (Nat.add_le_add_right h 32)) (by decide)
  refine ⟨hl,?_,?_,?_⟩
  · unfold safe kept result at hj; unfold exported result;lia
  · unfold safe kept corrections at hj;unfold corrections;lia
  · lia
theorem frame_control (hj:kept j) :
    (j < 1100∨1115 < j)∧j≠4∧j≠200∧j≠1115∧j≠1116∧j≠1114:=by
  unfold kept at hj;lia
theorem frame_end (h:Frame M N) (h':Frame N P):Frame M P :=
  fun i hi => (h' i hi).trans (h i hi)
theorem safe_constants (hc:Constants k m M)
    (h : ∀ j,safe j→j≠1114→ rd N j=rd M j):Constants k m N:=by
  cases hc
  constructor <;> rw [h _ (.inr (by decide)) (by decide)] <;> assumption
theorem source_frame (h:g*m*(k+32)≤2^26) (hf:Frame M N) (hp:Input g m k C obs M) :
    Input g m k C obs N:=by
  apply hp.move
  intro j hl hu
  apply hf
  unfold kept result Control.errors corrections work
  unfold source at hl hu
  lia
structure Ran (n:Nat) (truth:Fin 32→V K k) (good:Prop) (M N:Mem):Prop where
  ready:Ready n N
  frame:Frame M N
  miss:rd N 1114=0 → ¬good
  hit:rd N 1114≠0→Output truth N
  constants : ∀ m,Constants k m M→Constants k m N
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialFrame
section SourceFrontCheckTrialSearch
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Quad.Recovery.Masks
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {P Q:Mem→Prop} {good:Nat→Prop} {j n k m:Nat} {M N:Mem}
  {s:St} {I:Array Word} {p:XIR}
def SizedAction (I:Array Word) (p:XIR) (P Q:Mem→Prop) (good:Nat→Prop) (n:Nat) :=
  ∀ j < n,∀ s:St,2^34≤s.M.size→Ready j s.M→P s.M→ rd s.M 1114=0 →
    let M:=(semXIR I p s).M
    Ready j M∧(rd M 1114=0→P M ∧ ¬good j)∧(rd M 1114≠0→Q M)
theorem nextSized (hp:Stable P) (hq:Stable Q) (ha:SizedAction I p P Q good n)
    (hj:j < n) (hsz:2^34≤s.M.size) (h:Condition P Q good j s.M) :
    Condition P Q good (j+1) (decS 200 (semXIR I (body p) s)).M:=by
  rw [body,semXIR_seq,semXIR]
  split
  · rename_i h0
    obtain ⟨hs,hm⟩:=h.miss h0
    obtain ⟨h₁,h₂,h₃⟩:=ha j hj s hsz h.ready hs h0
    obtain ⟨hr,hc⟩:=bump_ok I h₁
    have e:=hc 1114 (by decide) (by decide) (by decide) (by decide)
    refine ⟨hr,?_,fun hn => hq _ _ hc (h₃ (fun hz => hn (e.trans hz)))⟩
    intro hz
    obtain ⟨h',hj'⟩:=h₂ (e.symm.trans hz)
    refine ⟨hp _ _ hc h',?_⟩
    intro i hi
    by_cases he:i=j
    · subst i;exact hj'
    exact hm i (by lia)
  · rename_i h0
    obtain ⟨hs,hc⟩:=skip_ok I h.ready
    obtain ⟨hr,hb⟩:=bump_ok I hs
    have hne:=(hb 1114 (by decide) (by decide) (by decide) (by decide)).trans
      (hc 1114 (by decide) (by decide) (by decide) (by decide))
    exact ⟨hr,fun hz => False.elim (h0 (hne.symm.trans hz)),
      fun _ => hq _ _ hb (hq _ _ hc (h.hit h0))⟩
theorem searchSized (hp:Stable P) (hq:Stable Q) (ha:SizedAction I p P Q good n)
    (hsz:2^34≤s.M.size) (h:Ready 0 s.M) (hn:n < 2^64) (hc:rd s.M 1100=0xffffffffffffffff)
    (hz:rd s.M 1114=0) (hs:P s.M) (he : ∃ i < n,good i) :
    Inv (semXIR I (run n p) s).M∧Q (semXIR I (run n p) s).M:=by
  obtain ⟨hc',h₁,h₂⟩:=entry h hn hc
  have h₀:Condition P Q good 0 s.M :=
    ⟨h,fun _ => ⟨hs,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,fun h => (h hz).elim⟩
  have hb:=transfer hp hq h₂ h₁ h₀
  have ht:2^34≤(semXIR I (run n p) s).M.size∧Condition P Q good n (semXIR I (run n p) s).M:=by
    rw [run,semXIR,hc',toNat_toWord hn]
    simpa only [Nat.zero_add] using iterL_ind (f:=semXIR I (body p)) (c:=200) (m:=n)
      (fun i t => 2^34≤t.M.size∧Condition P Q good i t.M)
      (fun _ _ h' h'' => ⟨by simp only [decS,size_set,size_sem];exact h''.1,nextSized hp hq ha h' h''.1 h''.2⟩)
      n 0 ⟨entryK 200 1100 (toWord n) s.M,s.o⟩ (by lia) ⟨by simp only [size_entryK];exact hsz,hb⟩
  refine ⟨ht.2.ready.valid,ht.2.hit ?_⟩
  intro hm
  obtain ⟨i,hi,hg⟩:=he
  exact (ht.2.miss hm).2 i hi hg
theorem bootstrapSized (hp:Stable P) (hq:Stable Q) (hi:Initial P)
    (ha:SizedAction I p (fun M => Constants k m M∧P M) Q good n)
    (h:Inv s.M) (hs:2^34≤s.M.size) (hn:n < 2^64)
    (src:P s.M) (he : ∃ i < n,good i) :
    Inv (semXIR I (.seq (bootstrap k m) (run n p)) s).M∧Q (semXIR I (.seq (bootstrap k m) (run n p)) s).M:=by
  obtain ⟨hr,hc,hz,heq,hf⟩:=initialized I k m h (lt_of_lt_of_le (by decide) hs)
  rw [semXIR_seq]
  refine searchSized ?_ hq ha (heq.symm ▸ hs) hr hn hc.max hz ⟨hc,hi _ _ heq hf src⟩ he
  exact fun M N hmn h => ⟨keep_constants _ _ M N hmn h.1,hp M N hmn h.2⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialSearch
section SourceFrontCheckTrialStage
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
theorem stable_frame (M:Mem):Stable (Frame M):=by
  intro N P h h' j hj
  obtain ⟨_,h₁,h₂,h₃,h₄,_⟩:=frame_control hj
  exact (h j h₁ h₂ h₃ h₄).trans (h' j hj)
theorem initial_frame (M:Mem):Initial (Frame M):=by
  intro N P _ h h' j hj
  exact (h j (frame_control hj).1).trans (h' j hj)
def Solution (M:Mem) (truth:Fin 32→V K k) (N:Mem):=Frame M N∧Output truth N
theorem stable_solution (M:Mem) (truth:Fin 32→V K k):Stable (Solution M truth):=by
  intro N P h h'
  refine ⟨stable_frame M N P h h'.1,?_⟩
  intro l a
  unfold X dest result
  rw [h _ (by lia) (by lia) (by lia) (by lia)]
  exact h'.2 l a
variable {E:Finset (Site g)} {zc loss:Nat} {I:Array Word} {q:XIR}
    {good:Nat→Prop}
theorem solve_family (hsrc:Input g m k C obs s.M) (hb:g*m*(k+32)≤2^26)
    (h:Inv s.M) (hs:2^34≤s.M.size) (hn:n < 2^64) (he : ∃ i < n,good i)
    (runA : ∀ j < n,∀ t:St,Ready j t.M→2^34≤t.M.size →
      Constants k r t.M→Input g m k C obs t.M→ rd t.M 1114=0 →
      Ran j truth (good j) t.M (semXIR I q t).M) :
    let N:=(semXIR I (.seq (bootstrap k r) (run n q)) s).M
    Inv N∧Frame s.M N∧Output truth N:=by
  refine bootstrapSized (stable_frame s.M) (stable_solution s.M truth) (initial_frame s.M)
    ?_ h hs hn (fun _ _ => rfl) he
  rintro j hj t ht hr ⟨hc,hfr⟩ hz
  have hrn:=runA j hj t hr ht hc (source_frame hb hfr hsrc) hz
  have hf:=frame_end hfr hrn.frame
  exact ⟨hrn.ready,fun h' => ⟨⟨hrn.constants r hc,hf⟩,hrn.miss h'⟩,
    fun h' => ⟨hf,hrn.hit h'⟩⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialStage
section SourceFrontCheckTrialRun
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
variable {E:Finset (Site g)} {zc loss:Nat}
theorem ran (h:Inv N) (hs:2^34≤N.size)
    (hi:Ready n M) (hf : ∀ j,safe j→j≠1114→ rd N j=rd M j)
    {good:Prop} (hm:rd N 1114=0 → ¬good) (hh:rd N 1114≠0→Output truth N) :
    Ran n truth good M N:=by
  refine ⟨⟨h,lt_of_lt_of_le (by decide) hs,?_,?_⟩,
    fun j hj => hf j (.inl hj) (frame_control hj).2.2.2.2.2,hm,hh,fun _ hc => safe_constants hc hf⟩
  · exact (hf _ (.inr (by decide)) (by decide)).trans hi.index
  · exact (hf _ (.inr (by decide)) (by decide)).trans hi.one
def finish (k r:Nat):=XIR.seq (correctIR k r) (.ite 1172 (postIR k) skipBody)
theorem final_step (I:Array Word) (hk:Small k r) (hr:0 < r)
    (hb:(k+r)*(k+32)≤21399552)
    (hc:Laws C obs truth E m zc loss) (hm:zc+loss+1 < mask.card)
    (hrow:Rows r C obs mask (buf M (k+32))) (hf:Factors M s.M k r)
    (hi:Ready n P) (hz:rd P 1114=0) (hpre : ∀ j,safe j→ rd M j=rd P j)
    {good:Prop} (hg:good→(mask∩Masks.errors E).card≤1) :
    Ran n truth good P (semXIR I (finish k r) s).M:=by
  let t':=semXIR I (correctIR k r) s
  obtain ⟨D,L,z,hv⟩:=certified I hk.toGeometry hr (s:=s) hf.valid hf.size hf.cs hf.one
  obtain ⟨hgood,hok⟩:=combined hc hm hrow hf hv
  have hfr (j:Nat) (hj:safe j):rd t'.M j=rd P j :=
    ((hv.pin.live.frame j (safe_fixed hj)).trans
      (hf.frame j (safe_lu hj hb) (safe_not hj).1)).trans (hpre j hj)
  rw [finish,semXIR_seq,semXIR]
  split
  · rename_i hr'
    have hready:Ready n t'.M :=
      ⟨hv.pin.live.valid,lt_of_lt_of_le (by decide) hv.pin.live.size,
      (hfr _ (.inr (by decide))).trans hi.index,hv.pin.live.one⟩
    obtain ⟨hvalid,hskip⟩:=skip_ok I (s:=t') hready
    have hw (j:Nat) (hj:safe j) :
        rd (semXIR I skipBody t').M j=rd P j:=by
      simp only [skipBody,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (safe_not hj).2.1.symm,hfr j hj]
    refine ran hvalid.valid (by rw [size_sem];exact hv.pin.live.size) hi
      (fun j hj _ => hw j hj) (fun _ h => hgood (hg h) hr') ?_
    exact fun h => False.elim (h ((hw _ (.inr (by decide))).trans hz))
  · rename_i hr'
    obtain ⟨hsolve,u,hu⟩:=post I hk (s:=t') hv
    refine ran hsolve.cfg.valid hsolve.cfg.size hi
      (fun j hj hne => (hsolve.frame j (safe_post hj hk.short) hne).trans (hfr j hj))
      ?_ (fun _ => hok hr' _ u hu)
    intro h
    exact False.elim ((by decide:(1:Word)≠0) (hsolve.flag.symm.trans h))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialRun
section SourceFrontCheckTrialBody
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
theorem middle_body {C:Site 7→V K 4096} {obs:Fin 32→Site 7→K}
    {truth:Fin 32→V K 4096} {E:Finset (Site 7)} (I:Array Word)
    (hc:Laws C obs truth E 1728 5171 4) (i:Fin 5) (h:Ready i.val s.M) (hs:2^34≤s.M.size)
    (hcs:Constants 4096 5184 s.M) (hin:Input 7 1728 4096 C obs s.M) (hz:rd s.M 1114=0) :
    Ran i.val truth (favorable middle (Masks.errors (m:=1728) E) i.val) s.M
      (semXIR I Middle.z387.ir s).M:=by
  have hs':=Copy.selected_middle I (s:=s) h hcs i.isLt (le_trans (by decide) hs)
  have hrows:=middle_rows i hs' hin
  have hm:(cols (middle i) 1728).card=5184:=by
    rw [cols,card_product,card_univ,Fintype.card_fin]
    have hcard : ∀ j,(middle j).card=3:=by decide +kernel
    rw [hcard]
  have hfr (j:Nat) (hj:safe j):rd (semXIR I Middle.z53.ir s).M j=rd s.M j :=
    hs'.frame j (safe_copy hj) (safe_bound hj)
  have hconst:=safe_constants hcs (N:=(semXIR I Middle.z53.ir s).M) (fun j hj _ => hfr j hj)
  have hready:=hs'.post.ready
  have hf:=middle_pass I (s:=semXIR I Middle.z53.ir s) hready.valid
    (by rw [hs'.size];exact hs) hconst hready.one (hrows.full (hc 0) (by rw [hm];decide))
  have he:Middle.z387.ir = .seq (.seq Middle.z53.ir Middle.z184.ir) (.seq Middle.z222.ir (finish 4096 1088)):=rfl
  rw [he,semXIR_seq,semXIR_seq,semXIR_seq]
  refine final_step I (k:=4096) (r:=1088)
    (s:=semXIR I Middle.z222.ir (semXIR I Middle.z184.ir (semXIR I Middle.z53.ir s)))
    ⟨middle_geometry,by decide⟩ (by decide) (by decide) hc (by rw [hm];decide) hrows hf h hz hfr ?_
  rintro ⟨_,h⟩
  rw [few_eq]
  exact h
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialBody
section SourceFrontCheckTrialSolve
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
open RecursionFast Lvm.X Pivot LU Correct Solve Finset
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Eliminate
open Quad.Recovery Quad.Recovery.Masks Quad.Recovery.Masks.Tri Quad.Recovery.Masks.Tri.Block
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9000
variable {s u:St} {i j n k x y p d r t c l a b g m:Nat} {M N P:Mem} {Q A B:Buf K}
attribute [local irreducible] scalar semXIR product
variable {D:Fin r} {L:Fin 32} {z:Fin k ⊕ Fin r}
variable {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g m)}
  {truth:Fin 32→V K k}
theorem solve_middle {C:Site 7→V K 4096} {obs:Fin 32→Site 7→K}
    {truth:Fin 32→V K 4096} {E:Finset (Site 7)} (I:Array Word)
    (hc:Laws C obs truth E 1728 5171 4) (h:Inv s.M) (hs:2^34≤s.M.size)
    (hin:Input 7 1728 4096 C obs s.M) :
    let N:=(semXIR I solveMiddle s).M
    Inv N∧Frame s.M N∧Output truth N:=by
  rw [shape_middle,bootstrap_middle]
  obtain ⟨i,hi⟩:=middle_one (Masks.errors (m:=1728) E) ((errors_le E).trans (hc 0).few)
  exact solve_family (good:=favorable middle (Masks.errors (m:=1728) E)) hin (by decide)
    h hs (by decide) ⟨i.val,i.isLt,i.isLt,hi⟩
    (fun j hj t => middle_body (s:=t) I hc ⟨j,hj⟩)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Trials
end SourceFrontCheckTrialSolve
