import LogGuard

-- LogLocate.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
def responsePos (π:Proof) (L:Log) (i:Nat) (h:i < L.length) :=
  posE4 (pos π) L i + 1 + (L[i].1.size+7)/8
variable {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells}
  {b:Snapshot} {i:Nat} {z:Location}
theorem answer (h:Represents x π L mm m s) (hi:i < L.length)
    (ha:rd s.M 160=toWord (responsePos π L i hi)) (j:Nat) (hj:j < 4) :
    (crTape x π L).getD (rd s.M 160 + toWord j).toNat 0 =
      (packBytes L[i].2.toList).getD j 0:=by
  have hl:=h.domain.posE_lt hi
  rw [ha,responsePos,toWord_add,toNat_toWord (by omega),crTape,getD_toArray]
  exact tape_answer4 x π L rfl hi hj
theorem child_slice {q:ByteArray} {a:Nat} (h:8*a + 32≤q.size) :
    (slice q (8*a)).toList=(q.data.toList.drop (8*a)).take 32:=by
  apply List.ext_getElem
  · simp only [Vector.length_toList,List.length_take,List.length_drop,cr_size_toList]
    omega
  · intro j hj hj'
    have hi:8*a+j < q.data.toList.length:=by
      rw [cr_size_toList]
      rw [Vector.length_toList] at hj
      omega
    simp only [slice,Lvm.FS.win,Lvm.FS.dg,Lvm.FS.qb,List.getD_eq_getElem?_getD,List.getElem?_drop,Vector.toList_ofFn,List.getElem_ofFn,List.getElem?_eq_getElem hi,
      Option.getD_some,List.getElem_take,List.getElem_drop]
def parentOffset (z:Location):=1 + 4 * (z.pos % 2)
theorem child_word (h:Represents x π L mm m s) (hi:i < L.length)
    (hv:z.Valid) (hd:0 < z.depth) (he:parse L[i].1=some z.parent)
    (j:Nat) (hj:j < 4) :
    (crTape x π L).getD (posE4 (pos π) L i + 1 + parentOffset z + j) 0 =
      (packBytes (slice L[i].1 (8 + 32 * (z.pos % 2))).toList).getD j 0:=by
  have hn:=parse_size he
  have hp:parentOffset z + j < (L[i].1.size+7)/8:=by unfold parentOffset;omega
  have hl:8 * parentOffset z + 32≤L[i].1.size:=by unfold parentOffset;omega
  rw [Nat.add_assoc _ (parentOffset z) j,cr_tp_q h.domain hi hp,
    show 8+32*(z.pos%2)=8*parentOffset z by unfold parentOffset;omega,child_slice hl,
    show (32:Nat)=8*4 by rfl,cr_pk_take8 _ hj,cr_pk_drop8]
namespace Zone
variable (u:Zone)
def locate:XIR :=
  .seq (.blk [.const 158 (toWord (slot (u.point 0))),.op .add 158 158 153,
    .const 160 (toWord (1+(u.n+7)/8)),.op .add 160 rP 160]) (.load 159 158)
theorem fixed_locate:Fixed u.locate:=by
  constructor
  · simp +decide [locate,WF,Prim.dst]
  · simp +decide [locate,Lo,Prim.dst]
  · simp [locate,NoLoopT]
  · intro k hk
    simp [locate,Writes,Prim.dst]
    unfold rP rCW at hk
    omega
theorem locate_sem (h:Represents x π L mm m s) (hi:i < L.length)
    (ha:rd s.M rP=toWord (posE4 (pos π) L i)) (hp:parse L[i].1=some (u.point z.pos))
    (hn:L[i].1.size=u.n) (hz:rd s.M 153=toWord z.pos) :
    let v:=semXIR (crTape x π L) u.locate s
    rd v.M 153=toWord z.pos∧rd v.M 158=toWord (slot (u.point z.pos)) ∧
    rd v.M 159=rd s.M (slot (u.point z.pos)) ∧
    rd v.M 160=toWord (responsePos π L i hi):=by
  have hv:=parsed hp
  have hm:=h.ptr.1.1
  have he:slot (u.point 0) + z.pos=slot (u.point z.pos):=by simp [slot,point]
  obtain ⟨hl,hu⟩:=slot_range hv
  have hl':2^31≤slot (u.point z.pos):=hl
  have hu':slot (u.point z.pos) < 2^64:=hu.trans (by decide)
  simp only [locate,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,ha,hz,add_toWord,he,toNat_toWord hu',responsePos,hn]
  simp only [Nat.add_assoc,and_self]
end Zone
end ProjectedRow.LogTree.Depth
end

-- LogRef.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth.Zone
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
variable (u:Zone)
variable {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells} {b:Snapshot}
  {z:Location} {i:Nat}
def rootRef:XIR :=
  if u.level=0 then
  .blk [.op .or rQ0 249 249,.op .or rQ1 250 250,.op .or rQ2 251 251,
    .op .or rQ3 252 252,.const 168 1]
  else .blk [.op .or rQ0 244 244,.op .or rQ1 245 245,.op .or rQ2 246 246,
    .op .or rQ3 247 247,.const 168 1]
def goParent:XIR :=
  .seq (.blk [.const 169 (toWord (slot (u.point 0).parent)),
    .op .shr 170 153 cOne,.op .add 169 169 170]) (.load 168 169)
def loadChild:XIR :=
  .seq (.blk [.const 171 2,.op .and 170 153 cOne,.op .shl 170 170 171,
    .op .add 170 170 171,.op .add crTA 168 170]) crLd4
def ref:XIR:=if u.depth=0 then u.rootRef else .seq u.goParent loadChild
theorem fixed_ref:Fixed u.ref:=by
  unfold ref
  split <;> (try unfold rootRef; split) <;> constructor
  all_goals first
    | solve | simp +decide [goParent,loadChild,crLd4,WF,Lo,NoLoopT,Prim.dst]
    | intro k hk
      simp [goParent,loadChild,crLd4,Writes,Prim.dst,rQ0,rQ1,rQ2,rQ3,crTA]
      unfold rP rCW at hk
      omega
theorem keep_ref (I:Array Word) (hs:Inv s.M) (k:Nat)
    (hk:k=158∨k=160):rd (semXIR I u.ref s).M k=rd s.M k:=by
  refine frame I _ _ u.fixed_ref.wf hs _ (by unfold regs;omega) ?_
  unfold ref
  split <;> (try unfold rootRef; split) <;> rcases hk with rfl|rfl <;>
    simp +decide [goParent,loadChild,crLd4,Writes,Prim.dst]
theorem rootRef_sem (I:Array Word) (h:Inv s.M) (hb:Params b s) :
    rd (semXIR I u.rootRef s).M 168=1 ∧
      targetWords (semXIR I u.rootRef s)=packBytes (b.root.value (u.point 0)).toList:=by
  have hm:=h.1
  unfold rootRef Clock.value point
  split <;> simp only [semXIR,runPrims,List.foldl,Prim.run,targetWords]
  all_goals simp (disch:=first | decide | (simp only [size_set,regs,rQ0,rQ1,rQ2,rQ3] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,or_self_eval]
  · exact ⟨trivial,hb.2.1⟩
  · exact ⟨trivial,hb.2.2⟩
theorem goParent_sem (I:Array Word) (h:Inv s.M) (k:Nat) (hv:(u.point k).Valid)
    (hd:0 < u.depth) (hp:rd s.M 153=toWord k) :
    rd (semXIR I u.goParent s).M 168=rd s.M (slot (u.point k).parent) ∧
      rd (semXIR I u.goParent s).M 153=toWord k:=by
  have hm:=h.1
  have h1:rd s.M cOne=1:=h.2 0 (by decide)
  have hk:k < 2^64:=(bounded hv).2.trans (by decide)
  have he:XOp.shr.eval (toWord k) 1=toWord (k/2):=by
    rw [eval_shr1,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      toNat_toWord hk,toNat_toWord (by omega)]
  have hs:slot (u.point 0).parent + k/2=slot (u.point k).parent:=by
    simp [slot,point,Location.parent]
  obtain ⟨hl,hu⟩:=slot_range (parent_valid hv hd)
  have hlt:slot (u.point k).parent < 2^64:=hu.trans (by decide)
  simp only [goParent,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,h1,hp,he,add_toWord,hs,toNat_toWord hlt,and_self]
theorem child_address (h:Inv s.M) (k j:Nat) (hp:rd s.M 153=toWord k)
    (hk:k < 2^64) (hc:rd s.M 168=toWord j) :
    rd (runPrims [.const 171 2,.op .and 170 153 cOne,.op .shl 170 170 171,
      .op .add 170 170 171,.op .add crTA 168 170] s.M) crTA =
      toWord (j + 1 + (1 + 4*(k%2))):=by
  have hm:=h.1
  have h1:rd s.M cOne=1:=h.2 0 (by decide)
  have he:XOp.shl.eval (XOp.and.eval (toWord k) 1) 2=toWord (4*(k%2)):=by
    rw [XOp.eval,XOp.eval,← BitVec.toNat_inj,BitVec.toNat_shiftLeft,BitVec.toNat_and,
      toNat_toWord hk,show (1:Word).toNat=2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.shiftLeft_eq,Nat.pow_one,show (2:Word).toNat % 64=2 by rfl,
      toNat_toWord (by omega:4*(k%2) < 2^64)]
    omega
  simp only [runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,crTA] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,h1,hp,hc,he]
  rw [show (2:Word)=toWord 2 by rfl,add_toWord,add_toWord]
  congr 1
  omega
end ProjectedRow.LogTree.Depth.Zone
end
