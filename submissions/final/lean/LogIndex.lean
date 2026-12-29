import LogCrop
import LogDates
import ProjectedSwitchRoot

-- LogFetch.lean
section
namespace ProjectedRow.LogTree.Rows
open RecursionFast Lvm.X LogWords
open Lvm6.Hybrid.Lut (table table_keep table_spec table_wf written)
open Lvm6.ProjectedLedger (Stage)
open scoped Classical
noncomputable section
set_option maxRecDepth 6900
set_option maxHeartbeats 800000
def prepare (k:ℕ):XIR :=
  .seq (.load 150 190)
  (.seq (.input 151 150)
  (.blk [.const 152 (toWord (8*(4+k))),.op .ltu 153 152 151,
      .const 152 (toWord (5+k)),.op .add 152 150 152]))
def probe (k:ℕ):XIR :=
  .seq (prepare k) (.ite 153 (.input 154 152) (.blk [.const 154 0]))
def column (a:Stage) (k:ℕ):List Prim :=
  if a = .outer∧k=23 then table crop 155 154 else [.op .or 155 154 154]
def fetch (a:Stage) (k:ℕ):XIR := .seq (probe k) (.blk (column a k))
def bump (a:Stage):XIR :=
  .blk [.op .add 190 190 cOne,.const 152 (toWord (width a)),.op .add 191 191 152]
def step (a:Stage) (k:ℕ):XIR :=
  .seq (fetch a k) (.seq (.store 191 155) (bump a))
def beginFetch (a:Stage) (k:ℕ):XIR :=
  .blk [.const 190 (toWord (start a)),.const 191 (toWord (base a+k)),.const 192 (toWord (rows a))]
def sweep (a:Stage) (k:ℕ):XIR :=
  .seq (beginFetch a k) (.loopK 200 192 (toWord (rows a)) (step a k))
def copy (a:Stage):ℕ→XIR
  | 0 => Depth.skip
  | n+1 => .seq (copy a n) (sweep a n)
variable {a:Stage} {i k j:ℕ} {s:St} {M:Mem}
theorem probe_wf (k:ℕ):WF (probe k):=by simp +decide [probe,prepare,WF,Prim.dst]
theorem probe_keep (I:Array Word) (hv:Inv s.M) (h:190≤j) :
    rd (semXIR I (probe k) s).M j=rd s.M j:=by
  by_cases hj:j < regs
  · apply frame I _ _ (probe_wf k) hv _ hj
    simp [probe,prepare,Writes,Prim.dst];omega
  apply hframe I _ _ _ j (le_of_not_gt hj)
  simp +decide [probe,prepare,Lo,Prim.dst]
theorem prep_sem (I:Array Word) (hv:Inv s.M) (hx:rd s.M 190=toWord i) (hi:i < 2^64) :
    let v:=semXIR I (prepare k) s
    (rd v.M 153≠0↔toWord (8*(4+k)) < I.getD (rd s.M i).toNat 0) ∧
    rd v.M 152=rd s.M i + toWord (5+k):=by
  have hm:256≤s.M.size:=hv.1
  simp only [prepare,semXIR,runPrims_cons,runPrims_nil,Prim.run]
  simp (disch:=first | decide | ((try simp only [size_set]);omega))
    only [rd_set_ne,rd_set_self,hx,toNat_toWord hi,Depth.bit_lt,Depth.bit_true,
      decide_eq_true_eq,iff_self,true_and]
  rfl
theorem guard_sem (I:Array Word) (ptr:Word) (hv:Inv s.M)
    (hp:rd s.M 153≠0↔toWord (8*(4+k)) < I.getD ptr.toNat 0)
    (he:rd s.M 152=ptr + toWord (5+k)) :
    rd (semXIR I (.ite 153 (.input 154 152) (.blk [.const 154 0])) s).M 154=rawAt I ptr k:=by
  have hm:154 < s.M.size:=(by decide:154 < regs).trans_le hv.1
  by_cases h:toWord (8*(4+k)) < I.getD ptr.toNat 0
  · rw [Depth.branch_pos (hp.mpr h),rawAt,ite_eq_left h,semXIR,rd_set_self hm,he,Keys.arg]
  rw [Depth.branch_zero (not_not.mp (mt hp.mp h)),rawAt,ite_eq_right h,semXIR]
  simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self hm]
attribute [local irreducible] prepare rd
theorem probe_sem (I:Array Word) (hv:Inv s.M) (hx:rd s.M 190=toWord i) (hi:i < 2^64) :
    rd (semXIR I (probe k) s).M 154=rawAt I (rd s.M i) k:=by
  obtain ⟨hp,he⟩:=prep_sem (k:=k) I hv hx hi
  rw [probe,Lvm.X.semXIR_seq]
  exact guard_sem I _ (inv_sem I (probe_wf k).1 hv) hp he
theorem column_wf (a:Stage) (k:ℕ):WF (.blk (column a k)):=by
  unfold column
  split
  · exact table_wf _ (by decide)
  simp +decide [WF]
theorem column_written (h:190≤j) : ¬ Writes (.blk (column a k)) j:=by
  rintro ⟨p,hp,he⟩
  unfold column at hp
  split at hp
  · have h':=written crop 155 154 64 p hp
    omega
  simp only [List.mem_singleton] at hp
  subst p
  change 155=j at he
  omega
theorem column_sem (hv:Inv M) (a:Stage) (k:ℕ) :
    rd (runPrims (column a k) M) 155=trim a k (rd M 154) ∧
      ∀ j,190≤j→ rd (runPrims (column a k) M) j=rd M j:=by
  have hm:256≤M.size:=hv.1
  unfold column trim
  split
  · exact ⟨table_spec crop crop_linear hv (by decide) (by omega) (by decide) (by decide),
      fun _ hj => table_keep crop (by omega) (by omega)⟩
  refine ⟨?_,fun _ hj => rd_set_ne (by omega:155≠_)⟩
  simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:155 < M.size),or_self_eval]
theorem step_wf (a:Stage) (k:ℕ):WF (step a k) :=
  ⟨⟨probe_wf k,column_wf a k⟩,by simp +decide [bump,WF,Prim.dst]⟩
theorem step_written (h:200≤j) : ¬ Writes (step a k) j:=by
  refine not_or.mpr ⟨not_or.mpr ⟨?_,column_written (by omega)⟩,?_⟩
  · simp [probe,prepare,Writes,Prim.dst];omega
  simp [bump,Writes,Prim.dst,cTmp];omega
theorem fetch_sem (I:Array Word) (hv:Inv s.M) (hx:rd s.M 190=toWord i) (hi:i < 2^64) :
    let u:=semXIR I (fetch a k) s
    Inv u.M∧rd u.M 155=value a I (rd s.M i) k ∧
      ∀ j,190≤j→ rd u.M j=rd s.M j:=by
  refine ⟨inv_sem I (step_wf a k).1 hv,?_⟩
  have ht:=column_sem (inv_sem I (probe_wf k) hv) a k
  rw [fetch,Lvm.X.semXIR_seq,semXIR]
  exact ⟨ht.1.trans (congrArg (trim a k) (probe_sem I hv hx hi)),
    fun j hj => (ht.2 j hj).trans (probe_keep I hv hj)⟩
end
end ProjectedRow.LogTree.Rows
end

-- LogSweep.lean
section
namespace ProjectedRow.LogTree.Rows
open RecursionFast Lvm.X
open Lvm6.ProjectedLedger (Stage)
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
variable {a b:Stage} {i k j l:ℕ} {s:St} {M:Mem} {I:Array Word}
def high:=2^29 + 48*2^21 + 5*2^20
theorem source_bound (hi:i < rows a) :
    2^31≤start a + i∧start a + i < 2^32:=by
  have hl:2^31≤start a:=by cases a <;> decide
  have hu:start a + rows a≤2^32:=by cases a <;> decide
  omega
theorem dest_bound (hi:i < rows a) (hk:k < width a) :
    2^27≤addr a i k∧addr a i k < high:=by
  cases a <;> simp only [addr,base,Delivery.bigMap,Delivery.midMap,Delivery.defaultMap,
    rows,width,high] at * <;> omega
theorem distinct (hi:i < rows a) (hk:k < width a) (hj:j < rows b) (hl:l < width b)
    (he:addr a i k=addr b j l):a=b∧i=j∧k=l:=by
  cases a <;> cases b <;> simp only [addr,base,Delivery.bigMap,Delivery.midMap,Delivery.defaultMap,
    rows,width,eq_self,true_and] at * <;> omega
structure Progress (I:Array Word) (a:Stage) (k:ℕ) (M:Mem) (n:ℕ) (s:St):Prop where
  ok:Inv s.M
  room:2^34≤s.M.size
  src:rd s.M 190=toWord (start a+n)
  dst:rd s.M 191=toWord (addr a n k)
  done : ∀ i < n,rd s.M (addr a i k)=value a I (rd M (start a+i)) k
  keep : ∀ j,256≤j→(∀ i < n,j≠addr a i k)→ rd s.M j=rd M j
attribute [local irreducible] semXIR rd runPrims
theorem advance (hi:i < rows a) (hk:k < width a) (h:Progress I a k M i s) :
    Progress I a k M (i+1) (decS 200 (semXIR I (step a k) s)):=by
  let u:=semXIR I (fetch a k) s
  let v:=semXIR I (.store 191 155) u
  let w:=semXIR I (bump a) v
  have hm:=h.room
  obtain ⟨hb,hb'⟩:=source_bound hi
  obtain ⟨hc,hc'⟩:=dest_bound hi hk
  have hh:high < 2^31:=by decide
  have he:rd s.M (start a+i)=rd M (start a+i):=by
    apply h.keep _ (by omega)
    intro j hj
    have:=(dest_bound (hj.trans hi) hk).2
    omega
  obtain ⟨hu,hu',hf⟩:=fetch_sem (a:=a) (k:=k) I h.ok h.src (by omega)
  have hv:Inv v.M:=inv_sem I (step_wf a k).2.1 hu
  have hw:Inv w.M:=inv_sem I (step_wf a k).2.2 hv
  have hsz:2^34≤u.M.size:=by unfold u;rw [size_sem];exact hm
  have hd:rd u.M 191=toWord (addr a i k):=(hf _ (by decide)).trans h.dst
  have hf' (j:ℕ) (hj:190≤j) :
      rd v.M j=if j=addr a i k then value a I (rd M (start a+i)) k else rd s.M j:=by
    have hu₀:Inv u.M:=hu
    have hx:=rd_storeM (v:=155) hu₀ hd (by unfold regs;omega) (by omega) (by omega)
      (by decide) (by decide) (by unfold cTmp;omega:j≠cTmp)
    unfold v
    rw [semXIR,hx,hu',he,hf j hj]
  have hg (j:ℕ) (hj:256≤j) :
      rd (decS 200 w).M j=if j=addr a i k then value a I (rd M (start a+i)) k else rd s.M j:=by
    refine (rd_decS (by omega:200≠j) w).trans (Eq.trans ?_ (hf' j (by omega)))
    simp (disch:=omega) only [w,bump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hs:=(hf' 190 (by decide)).trans ((ite_eq_right (by omega)).trans h.src)
  have ht:=(hf' 191 (by decide)).trans ((ite_eq_right (by omega)).trans h.dst)
  have h1:rd v.M cOne=toWord 1:=hv.2 _ (by decide)
  have hs':256≤v.M.size:=hv.1
  rw [step,Lvm.X.semXIR_seq,Lvm.X.semXIR_seq]
  change Progress I a k M (i+1) (decS 200 w)
  refine ⟨inv_decS hw (by decide),?_,?_,?_,?_,?_⟩
  · unfold w v
    rw [size_decS,size_sem,size_sem]
    exact hsz
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [w,bump,semXIR,rd_decS,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hs,h1,add_toWord,Nat.add_assoc]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [w,bump,semXIR,rd_decS,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ht,add_toWord,addr,Nat.succ_mul]
    congr 1
    omega
  · intro j hj
    have hi':j < rows a:=by omega
    have:=(dest_bound hi' hk).1
    rw [hg _ (by omega)]
    by_cases e:j=i
    · subst j;rw [ite_eq_left rfl]
    rw [ite_eq_right (fun hx => e (distinct hi' hk hi hk hx).2.1)]
    exact h.done j (by omega)
  intro j hj hn
  rw [hg _ hj,ite_eq_right (hn i (by omega))]
  exact h.keep j hj (fun l hl => hn l (by omega))
theorem sweep_sem (I:Array Word) (hv:Inv s.M) (hm:2^34≤s.M.size) (hk:k < width a) :
    Progress I a k s.M (rows a) (semXIR I (sweep a k) s):=by
  let t:=semXIR I (beginFetch a k) s
  let u:St:=⟨entryK 200 192 (toWord (rows a)) t.M,t.o⟩
  have ht:Inv t.M:=inv_sem I (by simp +decide [beginFetch,WF,Prim.dst]) hv
  have hx:Progress I a k s.M 0 t∧rd t.M 192=toWord (rows a):=by
    refine ⟨⟨ht,by unfold t;rw [size_sem];exact hm,?_,?_,fun _ h => by omega,?_⟩,?_⟩
    all_goals
      try intro j hj _
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [t,beginFetch,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        addr,Nat.zero_mul,Nat.add_zero]
  have hu:Progress I a k s.M 0 u:=by
    refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ h => by omega,?_⟩
    · unfold u;rw [size_entryK];exact hx.1.room
    · exact (entryK_frame _ (by decide) (by decide)).trans hx.1.src
    · exact (entryK_frame _ (by decide) (by decide)).trans hx.1.dst
    intro j hj hn
    exact (entryK_frame _ (by omega) (by unfold cTmp;omega)).trans (hx.1.keep j hj hn)
  rw [sweep,Lvm.X.semXIR_seq,loopK_eq I _ _ ht (by decide) (by decide) (by decide) hx.2,
    toNat_toWord (by cases a <;> decide:rows a < 2^64)]
  simpa only [Nat.zero_add] using iterL_ind (m:=rows a) (Progress I a k s.M)
    (fun _ _ hi h => advance hi hk h) (rows a) 0 u (by omega) hu
end
end ProjectedRow.LogTree.Rows
end

-- LogCopy.lean
section
namespace ProjectedRow.LogTree.Rows
open RecursionFast Lvm.X
open Lvm6.ProjectedLedger (Stage)
open Lvm6.Hybrid.Lut (table_length)
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
variable {a b:Stage} {i k j l n:ℕ} {s:St} {M N:Mem} {I:Array Word}
structure Copied (I:Array Word) (a:Stage) (M:Mem) (n:ℕ) (s:St):Prop where
  ok:Inv s.M
  room:2^34≤s.M.size
  done : ∀ i < rows a,∀ k < n,rd s.M (addr a i k)=value a I (rd M (start a+i)) k
  keep : ∀ j,256≤j→(∀ i < rows a,∀ k < n,j≠addr a i k)→ rd s.M j=rd M j
theorem Copied.keepHi (h:Copied I a M n s) (hn:n≤width a)
    (hj:256≤j) (hb:j < 2^27∨high≤j):rd s.M j=rd M j:=by
  refine h.keep _ hj ?_
  intro i hi k hk
  have:=dest_bound hi (hk.trans_le hn)
  omega
attribute [local irreducible] semXIR rd runPrims step sweep
theorem copy_sem (I:Array Word) (hv:Inv s.M) (hm:2^34≤s.M.size) (hn:n≤width a) :
    Copied I a s.M n (semXIR I (copy a n) s):=by
  induction n with
  | zero =>
    rw [copy,Depth.skip_sem]
    exact ⟨hv,hm,fun _ _ _ hk => by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    have h:=ih (by omega)
    have hf:=sweep_sem I h.ok h.room hn
    rw [copy,Lvm.X.semXIR_seq]
    refine ⟨hf.ok,hf.room,?_,?_⟩
    · intro i hi k hk
      by_cases he:k=n
      · subst k
        have hx:=source_bound hi
        have hh:high < 2^31:=by decide
        rw [hf.done _ hi,h.keepHi (j:=start a+i) (by omega) (by omega) (.inr (by omega))]
      have:=(dest_bound hi (hk.trans_le hn)).1
      rw [hf.keep _ (by omega) (fun j hj heq =>
        he (distinct hi (hk.trans_le hn) hj hn heq).2.2)]
      exact h.done i hi k (by omega)
    intro j hj he
    exact (hf.keep j hj (fun i hi => he i hi n (by omega))).trans
      (h.keep j hj (fun i hi k hk => he i hi k (by omega)))
def cache:XIR := .seq (copy .outer 24) (copy .middle 32)
def Outside (j:ℕ) :=
  (j < Delivery.bigMap.c∨Delivery.bigMap.c + 2^22*24≤j) ∧
  (j < Delivery.midMap.c∨Delivery.midMap.c + 2^21*32≤j)
theorem outside {j:ℕ} (hj:j < 2^27∨high≤j):Outside j:=by
  simp only [Outside,Delivery.bigMap,Delivery.midMap,Delivery.defaultMap,high] at *
  omega
structure Cached (I:Array Word) (M N:Mem):Prop where
  done : ∀ a,∀ i < rows a,∀ k < width a,rd N (addr a i k)=value a I (rd M (start a+i)) k
  keep : ∀ j,256≤j→Outside j→ rd N j=rd M j
theorem cache_sem (I:Array Word) (hv:Inv s.M) (hm:2^34≤s.M.size) :
    Cached I s.M (semXIR I cache s).M:=by
  have h:=copy_sem I hv hm (a:=.outer) (n:=24) le_rfl
  have h':=copy_sem I h.ok h.room (a:=.middle) (n:=32) le_rfl
  rw [cache,Lvm.X.semXIR_seq]
  refine ⟨?_,?_⟩
  swap
  · intro j hj hb
    refine (h'.keep _ hj ?_).trans (h.keep _ hj ?_)
    all_goals
      intro i hi k hk
      simp only [Outside,addr,base,rows,width] at *
      omega
  intro a i hi k hk
  cases a
  · have:=(dest_bound hi hk).1
    refine (h'.keep _ (by omega) ?_).trans (h.done _ hi _ hk)
    intro j hj l hl he
    cases (distinct hi hk hj hl he).1
  have:=source_bound hi
  have hh:high < 2^31:=by decide
  rw [h'.done _ hi _ hk,h.keepHi (j:=start .middle+i) le_rfl (by omega) (.inr (by omega))]
theorem sweep_wf (a:Stage) (k:ℕ):WF (sweep a k):=by
  unfold sweep
  exact ⟨by simp +decide [beginFetch,WF,Prim.dst],⟨by decide,by decide,by decide⟩,by decide,
    step_written le_rfl,step_wf a k⟩
theorem copy_wf (a:Stage) (n:ℕ):WF (copy a n)∧NoLoopT (copy a n) ∧ ¬Writes (copy a n) 255:=by
  induction n with
  | zero => exact ⟨Depth.part_skip.wf,Depth.part_skip.no,Depth.part_skip.ptr⟩
  | succ n ih =>
    refine ⟨⟨ih.1,sweep_wf a n⟩,⟨ih.2.1,?_⟩,not_or.mpr ⟨ih.2.2,?_⟩⟩
    · simp only [sweep,step,beginFetch,bump,fetch,probe,prepare,NoLoopT,and_self]
    simp +decide [sweep,beginFetch,Writes,Prim.dst,step_written (a:=a) (k:=n) (by decide:200≤255)]
theorem sweep_cost (a:Stage) (k t:ℕ) :
    cost (sweep a k) t≤14 + rows a * (30 + if k=23 then 768 else 0) ∧
    sizeIR (sweep a k)≤46 + (if k=23 then 768 else 0)∧outs (sweep a k) t=0:=by
  have hr:rows a < 2^64:=by cases a <;> decide
  simp only [sweep,step,beginFetch,bump,fetch,probe,prepare,cost,sizeIR,outs,toNat_toWord hr,column]
  split_ifs <;> simp only [table_length,List.length_cons,List.length_nil] <;>
    cases a <;> first | decide | simp_all
theorem copy_cost (a:Stage) (n t:ℕ) :
    cost (copy a n) t≤1 + n*15 + rows a * (n*30 + if 23<n then 768 else 0) ∧
    sizeIR (copy a n)≤1 + n*47 + (if 23<n then 768 else 0)∧outs (copy a n) t=0:=by
  induction n with
  | zero => simp [copy,Depth.skip,cost,sizeIR,blkSteps,outs]
  | succ n ih =>
    rw [copy,cost,sizeIR,outs]
    have h:=sweep_cost a n t
    cases a <;> simp only [rows] at * <;> split_ifs at * <;> omega
theorem cache_program:WF cache∧NoLoopT cache ∧ ¬Writes cache 255∧sizeIR cache≤4300 ∧
    ∀ t,cost cache t≤11000000000∧outs cache t=0:=by
  have ho:=copy_wf .outer 24
  have hm:=copy_wf .middle 32
  refine ⟨⟨ho.1,hm.1⟩,⟨ho.2.1,hm.2.1⟩,not_or.mpr ⟨ho.2.2,hm.2.2⟩,?_,?_⟩
  · rw [cache,sizeIR]
    have:=(copy_cost .outer 24 0).2.1
    have:=(copy_cost .middle 32 0).2.1
    simp only [ite_eq_left (by decide:23 < 24),ite_eq_left (by decide:23 < 32)] at *
    omega
  intro t
  rw [cache,cost,outs]
  have ho':=copy_cost .outer 24 t
  have hm':=copy_cost .middle 32 t
  simp only [rows,ite_eq_left (by decide:23 < 24),ite_eq_left (by decide:23 < 32)] at *
  omega
end
end ProjectedRow.LogTree.Rows
end

-- LogIndex.lean
section
namespace ProjectedRow.LogTree
open RecursionFast Lvm.X Depth Delivery Channels
open ProjectedTranscript (Bad)
open Lvm6.ProjectedParser (height setupKey)
open Lvm6.ProjectedSwitch (upTo present namedBody bodyOf loggedSites mem_logged)
open Lvm6.ProjectedLedger (Stage)
open Lvm6.ProjectedSetup (Both Ready address)
open Quad.Pending (lookup)
open scoped Classical
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 900000
attribute [local irreducible] rd semXIR runPrims Fintype.card Finset.univ
structure Indexed (x:Digest) (π:Proof) (b:Snapshot) (M N:Mem) (s:St) (Q:Mem):Prop where
  clean : ¬Bad b.log
  empty:Keys.Blank M
  keys:Keys.All π b.log Keys.jobs M N
  tree:Represents x π b.log N (scan b 23) s
  rows:Rows.Cached (crTape x π b.log) s.M Q
  valid : ∀ a,rootValid b a
  root : ∀ a,present b.log (chosen b a)
namespace Indexed
variable {π:Proof} {x:Digest} {t:Both} {b:Snapshot} {M N Q:Mem} {s:St}
    {i k:ℕ} {a:Stage} {u:Keys.Tag}
variable (h:Indexed x π b M N s Q)
include h
theorem key_read (hi:i < u.rows) (v:Fin 5) :
    rd Q (u.cell v i)=rd N (u.cell v i):=by
  obtain ⟨hlo,hhi⟩:=u.safe v i hi
  refine (h.rows.keep _ (by omega) ?_).trans
    (h.tree.keep _ (by unfold regs;omega) (.inl hhi))
  cases u <;> simp only [Rows.Outside,Keys.Tag.cell,Keys.Tag.mark,Keys.Tag.digest,
    Keys.Tag.rows,bigMap,midMap,defaultMap] at * <;> split <;> omega
theorem before (a:Stage) (hi:i < u.rows) :
    rd Q (u.mark i)≠0∧rd Q (u.mark i) < rd Q (slot (location a 0 0)) ↔
      lookup (upTo b.log (chosen b a)) (u.key i)≠none:=by
  obtain ⟨j,hj,he,hr⟩:=Keys.root_pointer h.tree h.clean (h.valid a) (h.root a)
  have hh:=slot_range (location_valid a (d:=0) (j:=0) (Nat.zero_le _) (by decide))
  have hhi:Rows.high < 2^31:=by decide
  have hm:rd Q (u.mark i)=rd N (u.mark i):=h.key_read hi 0
  rw [hm,h.rows.keep _ (by omega) (Rows.outside (.inr (by omega))),hr,
    Keys.prior_mark h.keys h.empty h.tree.domain hi hj,he,upTo]
theorem seed (ht:Ready t b.log) (hi:i < u.rows) (e:Lvm6.ProjectedSetup.Index)
    (he:u.key i=address e) (a:Stage)
    (hl:lookup (upTo b.log (chosen b a)) (u.key i)≠none) (hk:k < 4) :
    rd Q (u.digest i k)=Tapping.limbAt (t e) k:=by
  have hx:=h.key_read hi (⟨k+1,by omega⟩:Fin 5)
  simp only [Keys.Tag.cell,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at hx
  exact hx.trans (Keys.seed h.keys h.clean ht hi e he _ hl hk)
theorem leaf (hi:i < 2^(height a)) :
    (namedBody a b.log (chosen b a) i).isSome=true ↔
      rd Q (slot (location a (height a) i))≠0:=by
  have hl:=location_valid a le_rfl hi
  have hh:=slot_range hl
  have hhi:Rows.high < 2^31:=by decide
  rw [body_eq h.clean (h.valid a) hi,h.rows.keep _ (by omega)
    (Rows.outside (.inr (by omega))),ne_eq,h.tree.vacant hl]
  cases scan b 23 (location a (height a) i) <;> simp
omit h in
theorem leaf_slot (a:Stage) (i:ℕ) :
    Rows.start a + i=slot (location a (height a) i):=by
  have he:Rows.start a=2^31 + Lvm6.ProjectedParser.level a * 2^29 + height a * 2^23:=by
    cases a <;> decide
  rw [he]
  rfl
theorem read (hi:i < 2^(height a)) (he:(namedBody a b.log (chosen b a) i).isSome=true)
    (hk:k < Rows.width a) :
    ∃ v,namedBody a b.log (chosen b a) i=some v ∧
      rd Q (Rows.addr a i k)=Rows.trim a k (LogWords.cell v k):=by
  have hs:=body_eq h.clean (h.valid a) hi
  have hr:=h.tree.record _ (location_valid a le_rfl hi)
  cases hm:scan b 23 (location a (height a) i) with
  | none => rw [hs,hm] at he;contradiction
  | some e =>
    rw [hm] at hs hr
    obtain ⟨l,hl,hq,hp⟩:=hr
    have hl':=leaf_slot a i
    have hi':i < Rows.rows a:=by cases a <;> exact hi
    refine ⟨bodyOf a e.1,hs,?_⟩
    rw [h.rows.done a i hi' k hk,hl',hp,Rows.value,Rows.raw_at h.tree.domain hl hk,hq]
def Outer (b:Snapshot):=Lvm6.ProjectedPack.sites
  (Lvm6.ProjectedSwitch.wires b.log b.root.left)∩loggedSites .outer (upTo b.log b.root.left)
def Middle (b:Snapshot):=Lvm6.ProjectedSwitch.sites
  (Lvm6.ProjectedSwitch.Last.word b.log b.root.right)∩loggedSites .middle (upTo b.log b.root.right)
theorem outer_present:Recode.Present .first (Outer b) Q:=by
  intro i
  have hi:i.val < 2^22:=i.isLt
  have hx:=h.leaf (a:=.outer) hi
  rw [← leaf_slot] at hx
  have he (k:ℕ) (hk:k < 3):=h.before .outer (u:=.outer ⟨k,hk⟩) hi
  have hroot:slot (location .outer 0 0)=Recode.root .first:=by decide
  simp only [hroot] at he
  constructor
  · intro hh
    obtain ⟨h₁,h₂⟩:=Finset.mem_inter.mp hh
    have h₃:=(Finset.mem_filter.mp h₁).2
    simp only [Lvm6.ProjectedSwitch.wires,Option.isSome_map] at h₃
    exact ⟨hx.mp h₃,fun k hk => (he k hk).mpr (mem_logged.mp h₂ k hk)⟩
  rintro ⟨hl,hu⟩
  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
    mem_logged.mpr (fun k hk => (he k hk).mp (hu k hk))⟩
  simp only [Lvm6.ProjectedSwitch.wires,Option.isSome_map]
  exact hx.mpr hl
theorem middle_present:Recode.Present .middle (Middle b) Q:=by
  intro i
  have hi:i.val < 2^21:=i.isLt
  have hx:=h.leaf (a:=.middle) hi
  rw [← leaf_slot] at hx
  have he:=h.before .middle (u:=.middle) hi
  have hroot:slot (location .middle 0 0)=Recode.root .middle:=by decide
  rw [hroot] at he
  have hs:Recode.setupSlot .middle i.val 0=Keys.Tag.middle.mark i.val:=by
    simp only [Recode.setupSlot,Recode.setupCount,Nat.one_mul,Nat.add_zero]
    rfl
  constructor
  · intro hh
    obtain ⟨h₁,h₂⟩:=Finset.mem_inter.mp hh
    have h₃:=(Finset.mem_filter.mp h₁).2
    simp only [Lvm6.ProjectedSwitch.Last.word,Option.isSome_map] at h₃
    refine ⟨hx.mp h₃,?_⟩
    intro k hk
    obtain rfl:k=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    rw [hs]
    exact he.mpr (mem_logged.mp h₂ 0 (by decide))
  rintro ⟨hl,hu⟩
  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
    mem_logged.mpr ?_⟩
  · simp only [Lvm6.ProjectedSwitch.Last.word,Option.isSome_map]
    exact hx.mpr hl
  intro k hk
  obtain rfl:k=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  have ht:=hu 0 (by decide)
  rw [hs] at ht
  exact he.mp ht
theorem outer_setup (ht:Ready t b.log) :
    outerSeeds bigMap (Lvm6.ProjectedSetup.outer t) (Outer b) Q:=by
  intro i hi u k hk
  exact h.seed ht (u:=.outer u) (i:=i.val) i.isLt (.inl (i,u)) rfl .outer
    (mem_logged.mp (Finset.mem_inter.mp hi).2 u.val u.isLt) hk
theorem middle_setup (ht:Ready t b.log) :
    middleSeeds midMap (Lvm6.ProjectedSetup.middle t) (Middle b) Q:=by
  intro i hi k hk
  exact h.seed ht (u:=.middle) (i:=i.val) i.isLt (.inr i) rfl .middle
    (mem_logged.mp (Finset.mem_inter.mp hi).2 0 (by decide)) hk
theorem outer_cache : ∀ i∈Outer b,∀ k < 24,
    rd Q (bigMap.c + i.val*24 + k)=bigCache (Lvm6.ProjectedSwitch.wires b.log b.root.left) i k:=by
  intro i hi k hk
  have hx:=(Finset.mem_inter.mp hi).1
  simp only [Lvm6.ProjectedPack.sites,Finset.mem_filter,Lvm6.ProjectedSwitch.wires,
    Option.isSome_map] at hx
  obtain ⟨v,hv,hr⟩:=h.read (a:=.outer) i.isLt hx.2 hk
  rw [LogWords.outer_cache (p:=i) (root:=b.root.left) hv k hk]
  simp only [Rows.trim,eq_self,true_and] at hr
  exact hr
theorem middle_cache : ∀ i∈Middle b,∀ k < 32,
    rd Q (midMap.c + i.val*32 + k) =
      midCache (Lvm6.ProjectedSwitch.received (Lvm6.ProjectedSwitch.Last.word b.log b.root.right)) i k:=by
  intro i hi k hk
  have hx:=(Finset.mem_inter.mp hi).1
  simp only [Lvm6.ProjectedSwitch.sites,Finset.mem_filter,Lvm6.ProjectedSwitch.Last.word,
    Option.isSome_map] at hx
  obtain ⟨v,hv,hr⟩:=h.read (a:=.middle) i.isLt hx.2 hk
  rw [LogWords.middle_cache (p:=i) (root:=b.root.right) hv k hk]
  simp only [Rows.trim,reduceCtorEq,false_and,ite_false] at hr
  exact hr
end Indexed
end
end ProjectedRow.LogTree
end
