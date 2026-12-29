import LogDepth
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 600000
def limitReg:=248
def clamp:XIR := .seq (.blk [.op .ltu rT2 limitReg rN])
  (.ite rT2 (.blk [.op .or rN limitReg limitReg]) (.blk []))
def start:XIR := .seq (.seq walkStart (read rN)) clamp
def advance:XIR := .seq (.input rQL rP)
  (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1,.const rKc 5,.op .add rP rP rKc]))
def visit (p:XIR):=XIR.seq start (.loopT rCW rN ⟨0,1,5⟩ (.seq p advance))
theorem wf_start:WF start:=by simp +decide [WF,start,walkStart,read,clamp]
theorem wf_advance:WF advance:=by simp +decide [WF,advance,ceil8Ps]
theorem lo_start:Lo start:=by simp +decide [Lo,start,walkStart,read,clamp]
theorem lo_advance:Lo advance:=by simp +decide [Lo,advance,ceil8Ps]
variable {I:Array Word} {s t:St} {p:XIR} {x:Digest} {π:Proof} {L:Log}
  {m:Cells} {i:Nat}
theorem high_start (I:Array Word) (hi:Inv s.M) (hr:240≤ i) (hr':i < regs) :
    rd (semXIR I start s).M i=rd s.M i:=by
  refine frame I _ s wf_start hi _ hr' ?_
  simp [start,walkStart,read,clamp,Writes,Prim.dst,rP,rXA,rA,rN,rT2]
  omega
theorem high_advance (I:Array Word) (hi:Inv s.M) (hr:240≤ i) (hr':i < regs) :
    rd (semXIR I advance s).M i=rd s.M i:=by
  refine frame I _ s wf_advance hi _ hr' ?_
  simp [advance,ceil8Ps,Writes,Prim.dst,rP,rQL,rT1,rT2,rKc]
  omega
theorem clamp_sem (I:Array Word) (hi:Inv s.M) :
    (rd (semXIR I clamp s).M rN).toNat =
      min (rd s.M limitReg).toNat (rd s.M rN).toNat ∧
    rd (semXIR I clamp s).M rP=rd s.M rP:=by
  have hm:=hi.1
  simp only [clamp,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,rT2,rN] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,XOp.eval,BitVec.lt_def]
  split
  · rename_i h
    simp (disch:=first | decide | (simp only [size_set,regs,rN] at hm ⊢;omega)) [rd_set_self,rd_set_ne,min_eq_left h.le]
  · rename_i h
    simp (disch:=decide) [rd_set_ne,min_eq_right (le_of_not_gt h)]
theorem start_sem (h:Ptr (pos π) s) (hπ:π.size≤8*outCap)
    (I:Array Word) :
    (rd (semXIR I start s).M rN).toNat=min (rd s.M limitReg).toNat (I.getD (pos π) 0).toNat ∧
    rd (semXIR I start s).M rP=toWord (pos π + 1):=by
  have hw:WF (walkPre4 base (pos π)):=(wf_walkIR4 _ _).1
  have hp:pos π < 2^64:=(pos_le hπ).trans_lt (by decide)
  have he:=((walkStart_eq (pos π)).seq (read_eq _ rN (by decide) (by decide))) I 0 s h
  have hc:=clamp_sem I (s:=semXIR I (walkPre4 base (pos π)) s) (inv_sem I hw h.1)
  have hn:rd (semXIR I (walkPre4 base (pos π)) s).M rN=I.getD (pos π) 0 :=
    rd_seq_readAt I _ s hw.1 h.1 (by decide) hp
  have hl:rd (semXIR I (walkPre4 base (pos π)) s).M limitReg=rd s.M limitReg:=by
    refine frame I _ _ hw h.1 _ (by decide) ?_
    simp +decide [walkPre4,readAt,Writes,Prim.dst]
  rw [start,Lvm.X.semXIR_seq,he.1]
  refine ⟨hc.1.trans (by rw [hn,hl]),hc.2.trans ?_⟩
  have hm:=h.1.1
  simp only [walkPre4,readAt,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,rP] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne]
  rfl
theorem advance_sem (h:Represents x π L mm m s) (hi:i < L.length)
    (ha:rd s.M rP=toWord (posE4 (pos π) L i)) :
    rd (semXIR (crTape x π L) advance s).M rP=toWord (posE4 (pos π) L (i+1)):=by
  have hm:=h.ptr.1.1
  have hw:=h.domain.hq _ (List.getElem_mem hi)
  have hp:posE4 (pos π) L i < 2^64:=by have:=h.domain.posE_lt hi;omega
  have hv:posE4 (pos π) L (i+1)=posE4 (pos π) L i + 5 +
      (ceil8 ((crTape x π L).getD (posE4 (pos π) L i) 0)).toNat:=by
    rw [cr_tp_len h.domain hi,toNat_ceil8 hw]
    simp only [posE4,entryOff_succ L hi,qWords]
    omega
  rw [hv]
  simp only [advance,ceil8Ps,semXIR,runPrims,List.cons_append,List.nil_append,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,rP,rQL,rT1,rT2,rKc,regs] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,ha,toNat_toWord hp,XOp.eval]
  change toWord _ + ceil8 _ + 5=toWord _
  rw [show (5:Word)=toWord 5 by rfl]
  generalize ceil8 _=c
  have hc:c=toWord c.toNat:=by simp [toWord]
  exact (congrArg (fun v => toWord (posE4 (pos π) L i) + v + toWord 5) hc).trans
    (by rw [toWord_add,toWord_add];congr 1;omega)
end ProjectedRow.LogTree.Depth
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
variable {I:Array Word} {s u:St} {p:XIR} {x:Digest} {π:Proof} {L:Log}
  {m:Cells} {i:Nat}
def High (s u:St) := ∀ i,240≤ i→i < regs→ rd u.M i=rd s.M i
theorem High.trans {w:St} (h:High s u) (g:High u w):High s w :=
  fun i hi hj => (g i hi hj).trans (h i hi hj)
theorem Represents.frame (h:Represents x π L mm m s)
    (hi:Inv u.M) (hz:u.M.size=s.M.size) (hr:High s u)
    (hh : ∀ i,regs≤ i→ rd u.M i=rd s.M i):Represents x π L mm m u:=by
  refine ⟨h.tape,⟨hi,(hr _ (by decide) (by decide)).trans h.ptr.2⟩,hz.symm ▸ h.roomy,?_,h.located,fun k hk hb => (hh k hk).trans (h.keep k hk hb)⟩
  intro z hv
  rw [hh (slot z) (le_trans (by decide:regs≤2^31) (slot_range hv).1)]
  exact h.record z hv
def enter (s:St):St:=⟨entryT rCW rN s.M,s.o⟩
theorem inv_enter (hi:Inv s.M):Inv (enter s).M :=
  inv_of_frame hi (size_entryT rCW rN s.M) fun _ hi => entryT_frame _ (by unfold rCW;omega)
theorem enter_high (s:St):High s (enter s) :=
  fun _ hi _ => entryT_frame _ (by unfold rCW;omega)
theorem dec_high (s:St):High s (decS rCW s) :=
  fun _ hi _ => rd_decS (by unfold rCW;omega) _
theorem Represents.entered_aux (h:Represents x π L mm m s):Represents x π L mm m (enter s):=by
  exact h.frame (u:=enter s) (inv_enter h.ptr.1) (size_entryT rCW rN s.M)
    (enter_high s) (fun _ hi => entryT_frame _ (by unfold rCW;unfold regs at hi;omega))
theorem Represents.entered (h:Represents x π L mm m s) :
    Represents x π L mm m (enter (semXIR I start s)):=by
  let u:=semXIR I start s
  have hu:Represents x π L mm m u :=
    h.frame (inv_sem I wf_start h.ptr.1) (size_sem ..)
      (fun _ hi hi' => high_start _ h.ptr.1 hi hi') (hframe _ _ _ lo_start)
  exact hu.entered_aux
theorem Represents.next (h:Represents x π L mm m s) :
    Represents x π L mm m (decS rCW (semXIR I advance s)):=by
  let u:=semXIR I advance s
  have hu:Represents x π L mm m u :=
    h.frame (inv_sem I wf_advance h.ptr.1) (size_sem ..)
      (fun _ hi hi' => high_advance _ h.ptr.1 hi hi') (hframe _ _ _ lo_advance)
  exact hu.frame (Lvm.X.inv_decS hu.ptr.1 (by decide)) (size_decS ..)
    (dec_high u) (fun _ hi => rd_decS (by unfold rCW;unfold regs at hi;omega) _)
theorem wf_visit (hw:WF p) (hc : ¬Writes p rCW):WF (visit p):=by
  refine ⟨wf_start,⟨by decide,by decide,by decide⟩,by decide,
    not_or.mpr ⟨hc,?_⟩,hw,wf_advance⟩
  simp +decide [advance,ceil8Ps,Writes]
theorem size_visit (p:XIR):sizeIR (visit p)=sizeIR p + 41:=by
  rw [visit,sizeIR,sizeIR,sizeIR]
  change 13 + (sizeIR p + 21 + 1 + 5) + 1=_
  omega
theorem cost_visit (p:XIR) (t:Nat) :
    cost (visit p) t=16 + t / 5 * (cost p t + 25):=by
  rw [visit,cost,cost,cost]
  change 12 + (3 + (0 + 1 * t / 5) * (cost p t + 21 + 1 + 3)) + 1=_
  simp only [Nat.one_mul,Nat.zero_add,Nat.add_assoc]
  rw [show (21:Nat) + (1+3)=25 by rfl]
  omega
theorem out_visit (t:Nat) (ho:outs p t=0):outs (visit p) t=0:=by
  simp [visit,start,walkStart,read,clamp,advance,outs,ho]
theorem visit_bounds (h:Compiled.Admissible x π L) (hs:Ptr (pos π) s)
    (hw:WF p) (hn:NoLoopT p) :
    BoundsOk (crTape x π L) (extractorInput x π L).length (visit p) s:=by
  let I:=crTape x π L
  let t:=(extractorInput x π L).length
  have h₀:NoLoopT start:=by simp [NoLoopT,start,read,clamp,walkStart]
  have h₁:WF (.seq p advance):=⟨hw,wf_advance⟩
  have h₂:NoLoopT (.seq p advance):=⟨hn,⟨trivial,trivial⟩⟩
  have hi:=inv_sem I wf_start hs.1
  have hc:rCW < (semXIR I start s).M.size:=(by decide:rCW < regs).trans_le hi.1
  refine ⟨boundsOk_of_safe (safe_of_noLoopT h₀) wf_start s hs.1,?_,?_⟩
  · rw [rd_entryT hc,(start_sem hs h.1 I).1]
    simp only [Aff.eval,Nat.one_mul,Nat.zero_add]
    exact le_trans (min_le_right _ _) (tape_count_le4 _ _ _ rfl h.2.2)
  · intro i _
    have hv:=iterL_inv (f:=semXIR I (.seq p advance)) (by decide:4≤rCW)
      (fun _ h' => inv_sem I h₁ h') i (enter (semXIR I start s)) (inv_enter hi)
    exact boundsOk_of_safe (safe_of_noLoopT h₂) h₁ _ hv
end ProjectedRow.LogTree.Depth
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 600000
variable {s u:St} {p:XIR} {x:Digest} {π:Proof} {L:Log}
  {m:Cells} {b:Snapshot} {h:Nat}
def Params (b:Snapshot) (s:St):Prop :=
  rd s.M limitReg=toWord b.log.length ∧
  [rd s.M 249,rd s.M 250,rd s.M 251,rd s.M 252]=packBytes b.root.left.toList ∧
  [rd s.M 244,rd s.M 245,rd s.M 246,rd s.M 247]=packBytes b.root.right.toList
theorem Params.move (hc:Params b s) (hh:High s u):Params b u:=by
  simp only [Params,hh 248 (by decide) (by decide),hh 249 (by decide) (by decide),
    hh 250 (by decide) (by decide),hh 251 (by decide) (by decide),
    hh 252 (by decide) (by decide),limitReg,hh 244 (by decide) (by decide),hh 245 (by decide) (by decide),hh 246 (by decide) (by decide),hh 247 (by decide) (by decide)]
  exact hc
def One (x:Digest) (π:Proof) (L:Log) (b:Snapshot) (h:Nat) (p:XIR) :=
  ∀ mm i,∀ hi:i < L.length,∀ m s,Represents x π L mm m s→Params b s →
    rd s.M rP=toWord (posE4 (pos π) L i) →
    let v:=semXIR (crTape x π L) p s
    Represents x π L mm (insert b.root h m L[i]) v∧Params b v ∧
      rd v.M rP=toWord (posE4 (pos π) L i)
theorem visits (hc:One x π L b h p)
    (A B:Log) {D:Log} (he:L=A ++ B ++ D)
    (hr:Represents x π L mm m s) (hp:Params b s)
    (ha:rd s.M rP=toWord (posE4 (pos π) L A.length)) :
    let v:=iterL (semXIR (crTape x π L) (.seq p advance)) rCW B.length s
    Represents x π L mm (B.foldl (insert b.root h) m) v∧Params b v:=by
  induction B generalizing A m s with
  | nil => exact ⟨hr,hp⟩
  | cons e B ih =>
    have hi:A.length < L.length:=by simp [he]
    have hq:L[A.length]=e:=by simp [he]
    obtain ⟨hm,hc',ha'⟩:=hc mm _ hi m s hr hp ha
    let I:=crTape x π L
    let u:=semXIR I p s
    let v:=decS rCW (semXIR I advance u)
    have hr':Represents x π L mm (insert b.root h m e) v:=hq ▸ hm.next
    have hp':Params b v:=hc'.move
      ((show High u (semXIR I advance u) from
        fun _ hi hi' => high_advance _ hm.ptr.1 hi hi').trans (dec_high _))
    have ha'':rd v.M rP=toWord (posE4 (pos π) L (A++[e]).length):=by
      rw [show (A++[e]).length=A.length+1 by simp]
      exact (rd_decS (by decide:rCW≠rP) _).trans (advance_sem hm hi ha')
    rw [List.length_cons,iterL,List.foldl_cons]
    exact ih (A++[e]) (by simp [he]) hr' hp' ha''
theorem visit_count {I:Array Word} {n:Nat}
    (h:(rd (entryT rCW rN (semXIR I start s).M) rCW).toNat=n) :
    semXIR I (visit p) s =
      iterL (semXIR I (.seq p advance)) rCW n (enter (semXIR I start s)):=by
  rw [visit,Lvm.X.semXIR_seq,semXIR,h]
  rfl
attribute [local irreducible] start entryT semXIR
theorem visit_sem (hc:One x π L b h p) (he:b.log <+: L)
    (hr:Represents x π L mm m s) (hp:Params b s) :
    let v:=semXIR (crTape x π L) (visit p) s
    Represents x π L mm (pass b h m) v∧Params b v:=by
  let I:=crTape x π L
  let u:=semXIR I start s
  have hu:=inv_sem I wf_start hr.ptr.1
  have ha:=start_sem hr.ptr hr.tape.1 I
  have hlt:=hr.domain.small
  have hl:=he.length_le
  have hn:(rd (entryT rCW rN u.M) rCW).toNat=b.log.length:=by
    rw [rd_entryT ((by decide:rCW < regs).trans_le hu.1),ha.1,hp.1,
      show I.getD (pos π) 0=toWord L.length from cr_tp_posL hr.domain,
      toNat_toWord (by omega),toNat_toWord (by omega),min_eq_left hl]
  have hs:Params b (enter u):=hp.move ((show High s u from
    fun _ hi hi' => high_start _ hr.ptr.1 hi hi').trans (enter_high _))
  have hz:rd (enter u).M rP=toWord (posE4 (pos π) L 0) :=
    (entryT_frame (n:=rN) u.M (by decide:rCW≠rP)).trans ha.2
  obtain ⟨D,hD⟩:=he
  rw [visit_count hn]
  exact visits hc [] b.log (D:=D) hD.symm (hr.entered (I:=I)) hs hz
end ProjectedRow.LogTree.Depth
