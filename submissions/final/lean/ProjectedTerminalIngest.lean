import ProjectedTerminalPrep
import ProjectedFrontRecord
namespace Lvm6.ProjectedTerminalIngest
open RecursionFast Lvm.FS Lvm.X
open ProjectedTerminalPrep ProjectedTerminalWire ProjectedFront.Tape
open ProjectedParser ProjectedTranscript
open ProjectedRow.LogTree (pos)
open Lvm.Replay (bl)
set_option maxHeartbeats 750000
set_option maxRecDepth 10000
noncomputable section
def data (h:Bool):=2^24 + if h then 2048 else 2304
def slots:Offsets:=⟨data,fun h i => addr ((if h then 277 else 111)-i)+1⟩
theorem slots_ok:slots.OK:=by
  intro h
  refine ⟨by cases h <;> decide,by cases h <;> decide,?_⟩
  intro i _
  cases h <;> simp only [slots,addr,regs,ite_true,Bool.false_eq_true,ite_false] <;> omega
def copy (p dst i:ℕ):XIR :=
  .seq (.blk [.const dst (toWord (4+i)),.op .add dst p dst]) (.input dst dst)
def segment (p dst:ℕ):ℕ→XIR
  | 0 => .blk []
  | n+1 => .seq (segment p dst n) (copy p (dst+n) n)
def chunks (high dst:ℕ):List ℕ→XIR
  | [] => .blk []
  | n :: ns =>
    let k:=(n-32)/8
    .seq (segment (addr high) dst k) (chunks (high-1) (dst+k) ns)
def total (ns:List ℕ):=(ns.map (fun n => (n-32)/8)).sum
def run:XIR :=
  .seq (chunks 277 (data true-1) terminalLengths) (chunks 111 (data false) continuationLengths)
variable {p dst n high:ℕ} {M:Mem} {π:Proof} {L:Log} {o:Opening}
  {I:Array RecursionFast.Word} {s:St}
theorem copy_sem (hp:p < dst) (hd:dst < s.M.size) (i x:ℕ) :
    rd (semXIR I (copy p dst i) s).M x =
      if x=dst then I.getD (rd s.M p + toWord (4+i)).toNat 0 else rd s.M x:=by
  simp only [copy,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  by_cases he:x=dst
  · subst x
    simp (disch:=first | assumption | (simp only [size_set];omega)) only
      [rd_set_self,rd_set_ne hp.ne',ite_true,XOp.eval]
  · simp only [rd_set_ne (Ne.symm he),he,ite_false]
theorem segment_sem (hp:p < dst) (hd:dst+n≤s.M.size) :
    (∀ x,x < dst∨dst+n≤x→ rd (semXIR I (segment p dst n) s).M x=rd s.M x) ∧
    ∀ i < n,rd (semXIR I (segment p dst n) s).M (dst+i) =
      I.getD (rd s.M p + toWord (4+i)).toNat 0:=by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,by simp⟩
  | succ n ih =>
    obtain ⟨hf,hv⟩:=ih (by omega)
    rw [segment,semXIR_seq]
    have hx:=copy_sem (s:=semXIR I (segment p dst n) s) (I:=I)
      (show p < dst+n by omega) (by rw [size_sem];omega) n
    constructor
    · intro x h
      rw [hx,ite_eq_right (by omega)]
      exact hf x (by omega)
    · intro i h
      rw [hx]
      split
      · rw [show i=n by omega,hf p (.inl hp)]
      · exact hv i (by omega)
def Entries (I:Array RecursionFast.Word) (M:Mem) (h:ℕ) (ps:List Bytes):Prop :=
  ∀ i < ps.length,∀ j < (ps.getD i []).length / 8,
    I.getD (rd M (addr (h-i)) + toWord (4+j)).toNat 0 =
      (packBytes (ps.getD i [])).getD j 0
theorem entries_of_stored {c:Digest} {ps:List Bytes} {ds:List Digest}
    (hd:RdDom (pos π) c π L) (h:Stored π L M n high ps ds) :
    Entries (crTape c π L) M high ps:=by
  intro i hi j hj
  rw [h.1] at hi
  obtain ⟨d,k,hk,he,hp,_⟩:=h.2.2 i hi
  have hx:4+j < (L[k].1.size+7)/8:=by rw [he];simp only [rust_size];omega
  have hl:=hd.posE_lt hk
  rw [hp,toWord_add,toNat_toWord (by omega),cr_tp_q hd hk hx,he]
  change (packBytes ((rustKey d (ps.getD i [])).data.toList)).getD (4+j) 0=_
  simp only [rustKey,toQ,List.toList_toArray]
  rw [packBytes_appendK _ _ (k:=4) (by simp),ite_eq_right (by omega),Nat.add_sub_cancel_left]
def widths (ps:List Bytes):=ps.map (fun p => 32+p.length)
theorem chunks_sem {ps:List Bytes} (hp:addr high < dst)
    (hd:dst+total (widths ps)≤s.M.size)
    (hwide : ∀ n∈widths ps,n % 8=0) (he:Entries I s.M high ps) :
    (∀ x,x < dst∨dst+total (widths ps)≤x →
      rd (semXIR I (chunks high dst (widths ps)) s).M x=rd s.M x) ∧
    ∀ i < total (widths ps),rd (semXIR I (chunks high dst (widths ps)) s).M (dst+i) =
      (packBytes ps.flatten).getD i 0:=by
  induction ps generalizing high dst s with
  | nil => exact ⟨fun _ _ => rfl,by simp [total,widths]⟩
  | cons p ps ih =>
    let k:=p.length/8
    have hw:widths (p::ps)=(32+p.length)::widths ps:=rfl
    rw [hw] at hwide
    have hh:=hwide _ List.mem_cons_self
    have hk:p.length=8*k:=by unfold k;omega
    have ht:total (widths (p::ps))=k + total (widths ps):=by
      rw [hw,total,List.map_cons,List.sum_cons,Nat.add_sub_cancel_left];rfl
    rw [ht] at hd
    let u:=semXIR I (segment (addr high) dst k) s
    obtain ⟨hf,hval⟩:=segment_sem (I:=I) (s:=s) (n:=k) hp (by omega)
    have htail:Entries I u.M (high-1) ps:=by
      intro i hi j hj
      change I.getD (rd (semXIR _ _ _).M _ + _).toNat _=_
      rw [hf _ (.inl (by unfold addr at *;omega)),Nat.sub_sub,Nat.add_comm 1 i]
      exact he (i+1) (by simpa) j hj
    obtain ⟨hg,hval'⟩:=ih (high:=high-1) (dst:=dst+k) (s:=u)
      (by unfold addr at *;omega) (by unfold u; rw [size_sem];omega)
      (fun n hn => hwide n (List.mem_cons_of_mem _ hn)) htail
    rw [ht,hw,chunks,Nat.add_sub_cancel_left,semXIR_seq]
    constructor
    · intro x hx
      exact (hg x (by omega)).trans (hf x (by omega))
    · intro i hi
      rw [List.flatten_cons,packBytes_appendK _ _ hk]
      split
      · rename_i hi'
        exact (hg _ (.inl (Nat.add_lt_add_left hi' _))).trans
          ((hval _ hi').trans (he 0 (by simp) i hi'))
      · rw [show dst+i=dst+k+(i-k) by omega]
        exact hval' _ (by omega)
theorem segment_checks (hd:4≤dst) (t:ℕ) :
    WF (segment p dst n)∧NoLoopT (segment p dst n) ∧
    cost (segment p dst n) t=6*n+1∧sizeIR (segment p dst n)=6*n+1 ∧
    outs (segment p dst n) t=0:=by
  induction n with
  | zero => simp [WF,NoLoopT,cost,sizeIR,outs,segment,blkSteps]
  | succ n ih =>
    obtain ⟨hw,hl,hc,hs,ho⟩:=ih
    simp [segment,copy,WF,NoLoopT,Prim.dst,cost,sizeIR,outs,blkSteps,hw,hl,hc,hs,ho]
    omega
theorem chunks_checks (hd:4≤dst) (ns:List ℕ) (t:ℕ) :
    WF (chunks high dst ns)∧NoLoopT (chunks high dst ns) ∧
    cost (chunks high dst ns) t=6*total ns+2*ns.length+1 ∧
    sizeIR (chunks high dst ns)=6*total ns+2*ns.length+1 ∧
    outs (chunks high dst ns) t=0:=by
  induction ns generalizing high dst with
  | nil => simp [WF,NoLoopT,cost,sizeIR,outs,chunks,blkSteps,total]
  | cons n ns ih =>
    obtain ⟨hw,hl,hc,hs,ho⟩:=segment_checks (p:=addr high) (n:=(n-32)/8) hd t
    obtain ⟨hw',hl',hc',hs',ho'⟩:=ih (high:=high-1) (dst:=dst+(n-32)/8) (by omega)
    have ht:total (n::ns)=(n-32)/8 + total ns:=by rw [total,List.map_cons,List.sum_cons];rfl
    rw [chunks,ht,List.length_cons]
    refine ⟨⟨hw,hw'⟩,⟨hl,hl'⟩,?_,?_,?_⟩
    · rw [cost,hc,hc']; ring
    · rw [sizeIR,hs,hs']; ring
    · rw [outs,ho,ho']
theorem totals:total terminalLengths=166∧total continuationLengths=254 ∧
    terminalLengths.length=162∧continuationLengths.length=112:=by decide +kernel
theorem run_checks (t:ℕ):WF run∧NoLoopT run∧cost run t=3071 ∧
    sizeIR run=3071∧outs run t=0:=by
  obtain ⟨a,b,c,d,e⟩:=chunks_checks (high:=277) (dst:=data true-1) (by decide) terminalLengths t
  obtain ⟨f,g,h,i,j⟩:=chunks_checks (high:=111) (dst:=data false) (by decide) continuationLengths t
  obtain ⟨k,l,m,n⟩:=totals
  simp only [run,WF,NoLoopT,cost,sizeIR,outs,a,b,c,d,e,f,g,h,i,j,k,l,m,n]
  decide
end
end Lvm6.ProjectedTerminalIngest
