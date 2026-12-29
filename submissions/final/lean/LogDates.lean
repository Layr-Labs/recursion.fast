import LogKeyGuard
import LogCrop

-- LogKeyWrite.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
set_option maxRecDepth 7200
set_option maxHeartbeats 1100000
abbrev Job:=Tag × Fin 5
def startAt (j:Job):=j.1.cell j.2 0
def pitch (j:Job):ℕ :=
  match j.1 with
  | .outer _ => if j.2.val=0 then 3 else 12
  | .middle => if j.2.val=0 then 1 else 4
theorem target (j:Job) (i:ℕ) :
    startAt j + i*pitch j=j.1.cell j.2 i:=by
  rcases j with ⟨(u|_),w⟩ <;>
    simp only [startAt,pitch,Tag.cell,Tag.mark,Tag.digest] <;> split <;> omega
def destination (j:Job):XIR :=
  .blk [.const 145 (toWord (pitch j)),.op .mul 146 142 145,
      .const 145 (toWord (startAt j)),.op .add 147 145 146]
def copy (j:Job):XIR :=
  if j.2.val=0 then .blk [.op .or 148 rP rP] else
    .seq (.blk [.const 145 (toWord (3+j.2.val)),.op .add 145 rP 145]) (.input 148 145)
def arm (j:Job):=XIR.seq (destination j) (copy j)
def write (j:Job):=XIR.seq (arm j) (.store 147 148)
def body (j:Job):=XIR.seq (inspect j.1) (.ite 149 (write j) Depth.skip)
def data (j:Job) (π:Proof) (L:Log) (i:ℕ) (hi:i < L.length):Word :=
   if j.2.val=0 then cursor π L i
    else (packBytes L[i].2.toList).getD (j.2.val-1) 0
theorem fixed_arm (j:Job):Fixed (arm j):=by
  unfold arm copy
  split <;> constructor
  all_goals first
    | solve | simp +decide [destination,WF,Lo,NoLoopT,Prim.dst]
    | intro k hk
      simp [destination,Writes,Prim.dst]
      unfold rP rCW at hk
      omega
theorem part_body (j:Job):Part (body j) 90:=by
  have hi:Part (inspect j.1) 50 :=
    (fixed_inspect _).part (by simp +decide [sizeIR,inspect,blkSteps]) (fun _ => by simp +decide [cost,inspect,blkSteps])
      (fun _ => rfl)
  have ha:Part (arm j) 24:=by
    refine (fixed_arm j).part ?_ (fun _ => ?_) (fun _ => ?_) <;>
      unfold arm copy <;> split <;> simp +decide [destination,sizeIR,cost,blkSteps,outs]
  have hw:Part (.store 147 148) 5:=by
    refine ⟨?_,trivial,?_,?_,le_rfl,fun _ => ?_,fun _ => rfl⟩ <;> simp +decide [WF,Writes,cost]
  exact (hi.seq ((ha.seq hw).branch 149 part_skip)).weaken (by decide)
variable {x:Digest} {π:Proof} {L:Log} {s:St} {i:Nat}
theorem arm_sem (j:Job) (ht:RdDom (pos π) x π L)
    (hi:i < L.length) (row:ℕ) (hk:L[i].1=j.1.key row)
    (hv:Inv s.M) (hp:rd s.M rP=cursor π L i) (hr:rd s.M 142=toWord row) :
    let v:=semXIR (crTape x π L) (arm j) s
    rd v.M 147=toWord (j.1.cell j.2 row)∧rd v.M 148=data j π L i hi:=by
  have hm:=hv.1
  have hs:L[i].1.size=17:=by rw [hk,j.1.key_size]
  have ha:=ht.posE_lt hi
  have he (h:j.2.val≠0) :
      arg (crTape x π L) (cursor π L i) (3+j.2.val) =
      (packBytes L[i].2.toList).getD (j.2.val-1) 0:=by
    rw [arg,cursor,toWord_add,toNat_toWord (by omega)]
    rw [show posE4 (pos π) L i + (3+j.2.val)=posE4 (pos π) L i + 1 +
        (L[i].1.size+7)/8 + (j.2.val-1) by omega,crTape,getD_toArray]
    exact tape_answer4 x π L rfl hi (by omega)
  unfold arm copy data
  split
  · simp only [destination,semXIR,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,regs,rP] at hm ⊢;omega)) only
      [rd_set_ne,rd_set_self,hp,hr,or_self_eval,mul_toWord,add_toWord,target,and_self]
  · rename_i h
    simp only [destination,semXIR,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,regs,rP] at hm ⊢;omega)) only
      [rd_set_ne,rd_set_self,hp,hr,mul_toWord,add_toWord,target,eq_self,true_and]
    simpa only [arg,cursor,toWord_add] using he h
end ProjectedRow.LogTree.Keys
end

-- LogKeyAct.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
open scoped Classical
set_option maxRecDepth 7100
set_option maxHeartbeats 950000
attribute [local irreducible] semXIR rd runPrims inspect arm
def Hits (j:Job) (q:ByteArray) (k:ℕ):Prop :=
  ∃ row,row < j.1.rows∧q=j.1.key row∧k=j.1.cell j.2 row
variable {x:Digest} {π:Proof} {L:Log} {s:St} {i:Nat}
  {j:Job} {k:ℕ} {I:Array Word}
theorem safe_high {p:XIR} (hp:Fixed p) (hs:Inv s.M) (hk:240≤k) :
    rd (semXIR I p s).M k=rd s.M k:=by
  by_cases hv:k < regs
  · exact hp.high I hs k hk hv
  exact hframe I p s hp.lo k (le_of_not_gt hv)
theorem tag_arg (ht:RdDom (pos π) x π L) (hi:i < L.length)
    {t:Tag} {r:ℕ} (hr:r < t.rows) (hq:L[i].1=t.key r) :
    arg (crTape x π L) (cursor π L i) 2=toWord r:=by
  have:=t.rows_le
  rw [on_tape ht hi (by rw [hq,t.key_size]) 1 (by decide),hq,t.key_packed r (by omega)]
  rfl
theorem body_sem (j:Job) (ht:RdDom (pos π) x π L)
    (hi:i < L.length) (hv:Inv s.M) (hm:2^34≤s.M.size)
    (hp:rd s.M rP=cursor π L i) :
    let u:=semXIR (crTape x π L) (body j) s
    Inv u.M∧rd u.M rP=cursor π L i ∧
      ∀ k,240≤k→ rd u.M k=if Hits j L[i].1 k then data j π L i hi else rd s.M k:=by
  let I:=crTape x π L
  let v:=semXIR I (inspect j.1) s
  have hfi:=fixed_inspect j.1
  have hv':Inv v.M:=inv_sem I hfi.wf hv
  have hp':rd v.M rP=cursor π L i:=(hfi.atPos I hv).trans hp
  have hrd:=inspect_raw j.1 I hv
  dsimp only at hrd ⊢
  have hf:=inspect_matches j.1 ht hi
  dsimp only at hf
  rw [hp,hf] at hrd
  refine ⟨inv_sem I (part_body j).wf hv,?_⟩
  rw [body,Lvm.X.semXIR_seq]
  by_cases he:rd v.M 149=0
  · rw [branch_zero he,skip_sem]
    refine ⟨hp',fun k hk => ?_⟩
    have miss : ¬ Hits j L[i].1 k:=by
      rintro ⟨r,hr,hq,_⟩
      exact hrd.2.mpr ⟨r,hr,hq,tag_arg ht hi hr hq⟩ he
    rw [ite_eq_right miss]
    exact safe_high hfi hv hk
  rw [branch_pos he,write,Lvm.X.semXIR_seq]
  obtain ⟨r,hr,hq,ha⟩:=hrd.2.mp he
  have hfa:=fixed_arm j
  let w:=semXIR I (arm j) v
  have hw:Inv w.M:=inv_sem I hfa.wf hv'
  have hsz:2^34≤w.M.size:=by unfold w v;rw [size_sem,size_sem];exact hm
  obtain ⟨had,hd⟩:=arm_sem j ht hi r hq hv' hp' (hrd.1.trans ha)
  obtain ⟨hr₀,hr₁⟩:=j.1.safe j.2 r hr
  constructor
  · rw [semXIR]
    exact (storeM_frame hw (v:=148) (by decide:147≠cTmp) (by decide:rP < regs)
      (by decide:rP≠cTmp)).trans ((hfa.atPos I hv').trans hp')
  intro k hk
  have hf:=rd_storeM hw had (by unfold regs;omega)
    (by omega) (by omega) (by decide:147≠cTmp) (by decide:148≠cTmp)
    (by unfold cTmp;omega:k≠cTmp)
  have hiff:Hits j L[i].1 k↔k=j.1.cell j.2 r:=by
    refine ⟨?_,fun hh => ⟨r,hr,hq,hh⟩⟩
    rintro ⟨r',hr',hq',hh⟩
    have hc:=congrArg BitVec.toNat ((tag_arg ht hi hr' hq').symm.trans ha)
    have:=j.1.rows_le
    rw [toNat_toWord (by omega),toNat_toWord (by omega)] at hc
    exact hc ▸ hh
  rw [semXIR,hf,hd,hiff,safe_high hfa hv' hk,safe_high hfi hv hk]
  split_ifs <;> rfl
end ProjectedRow.LogTree.Keys
end

-- LogKeys.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
set_option maxRecDepth 7400
set_option maxHeartbeats 750000
def jobs:List Job:=[Tag.outer 0,Tag.outer 1,Tag.outer 2,Tag.middle].product (List.finRange 5)
def run:List Job→XIR
 | [] => Depth.skip
 | j::js => .seq (run js) (visit (body j))
def setup:=run jobs
theorem all_jobs (j:Job):j∈jobs:=by
  rcases j with ⟨(u|_),v⟩
  · fin_cases u <;> simp +decide [jobs]
  · simp [jobs]
variable {x:Digest} {π:Proof} {L:Log} {s:St}
theorem run_wf (l:List Job):WF (run l):=by
  induction l with
  | nil => exact part_skip.wf
  | cons j js ih => exact ⟨ih,wf_visit (part_body j).wf (part_body j).clock⟩
theorem run_ptr (l:List Job) : ¬Writes (run l) 255:=by
  induction l with
  | nil => exact part_skip.ptr
  | cons j js ih =>
    refine not_or.mpr ⟨ih,?_⟩
    simp +decide [visit,start,walkStart,read,clamp,advance,ceil8Ps,Writes,(part_body j).ptr]
theorem run_bound (l:List Job) (h:Compiled.Admissible x π L) (hp:Ptr (pos π) s) :
    BoundsOk (crTape x π L) (extractorInput x π L).length (run l) s:=by
  induction l with
  | nil => trivial
  | cons j js ih =>
    exact ⟨ih,visit_bounds h (preserve _ _ hp (run_wf js) (run_ptr js))
      (part_body j).wf (part_body j).no⟩
theorem run_budget (l:List Job) (t:ℕ):sizeIR (run l)≤1 + l.length * 132 ∧
    cost (run l) t≤1 + l.length*(17 + t/5*115)∧outs (run l) t=0:=by
  induction l with
  | nil => simp [run,Depth.skip,cost,blkSteps,sizeIR,outs]
  | cons j js ih =>
    rw [run,sizeIR,cost,outs,List.length_cons,Nat.succ_mul,Nat.succ_mul,cost_visit,
      out_visit _ ((part_body j).zero t),size_visit]
    have:=Nat.mul_le_mul_left (t/5) (Nat.add_le_add_right ((part_body j).cost_le t) 25)
    have:=(part_body j).size
    omega
theorem setup_program:WF setup∧sizeIR setup≤2660 ∧
    ∀ t,cost setup t≤350 + 460*t∧outs setup t=0:=by
  have h (t:ℕ):=run_budget jobs t
  have nh:jobs.length=20:=by decide
  unfold setup
  refine ⟨run_wf _,?_,fun t => ⟨?_,(h t).2.2⟩⟩
  · have:=(h 0).1
    omega
  · have h':=(h t).2.1
    rw [nh] at h'
    omega
theorem setup_bound (h:Compiled.Admissible x π L) (hp:Ptr (pos π) s) :
    BoundsOk (crTape x π L) (extractorInput x π L).length setup s:=run_bound _ h hp
end ProjectedRow.LogTree.Keys
end

-- LogKeyLoop.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
open ProjectedTranscript (Bad)
open scoped Classical
set_option maxRecDepth 7200
set_option maxHeartbeats 800000
attribute [local irreducible] semXIR rd runPrims inspect arm
variable {x:Digest} {π:Proof} {L:Log} {s:St} {i:ℕ} {j:Job} {M:Mem}
theorem hit_unique {k l:ℕ} {a b:Job} {hi:i < L.length} {hl:l < L.length}
    (hc : ¬Bad L) (ha:Hits a L[i].1 k) (hb:Hits b L[l].1 k):a=b∧i=l:=by
  rcases a with ⟨t,w⟩
  rcases b with ⟨u,v⟩
  rcases ha with ⟨r,hr,he,ha⟩
  rcases hb with ⟨r',hr',he',hb⟩
  obtain ⟨ht,hw,hr''⟩:=Tag.different hr hr' (ha.symm.trans hb)
  dsimp only at ht hw
  subst u v r'
  refine ⟨rfl,?_⟩
  have hn:(L.map Prod.fst).Nodup:=by by_contra h;exact hc (.inl h)
  exact (hn.getElem_inj_iff (hi:=by simpa using hi) (hj:=by simpa using hl)).mp
    (by simpa only [List.getElem_map] using (he.trans he'.symm))
def Prefix (π:Proof) (L:Log) (j:Job) (M:Mem) (n:ℕ) (N:Mem):Prop :=
   ∀ k,240≤k →
     ((∀ i (hi:i < L.length),i < n → ¬ Hits j L[i].1 k)→ rd N k=rd M k) ∧
     (∀ i (hi:i < L.length),i < n→Hits j L[i].1 k→ rd N k=data j π L i hi)
theorem prefix_frame:Closed (Prefix π L j M):=by
  intro n N N' he hp k hk
  rw [he k hk]
  exact hp k hk
theorem prefix_act (ht:RdDom (pos π) x π L) (hc : ¬Bad L) :
    Act x π L (body j) (Prefix π L j M):=by
  intro i hi s hv hm hp hP
  obtain ⟨hv',hp',hf⟩:=body_sem j ht hi hv hm hp
  refine ⟨hv',hp',fun k hk => ?_⟩
  rw [hf k hk]
  refine ⟨fun h => ?_,fun l hl hn he => ?_⟩
  · rw [ite_eq_right (h i hi (by omega))]
    exact (hP k hk).1 fun l hl ha => h l hl (by omega)
  · split
    · rename_i h
      have h':=(hit_unique hc h he).2
      subst l
      rfl
    · rename_i h
      have hne:l≠i:=by
        intro he'
        subst l
        exact h he
      exact (hP k hk).2 l hl (by omega) he
theorem prefix_sem (j:Job) (h:Compiled.Admissible x π L) (hc : ¬Bad L)
    (hp:Ptr (pos π) s) (hlen:rd s.M limitReg=toWord L.length) (hroom:2^34≤s.M.size) :
    Prefix π L j s.M L.length (semXIR (crTape x π L) (visit (body j)) s).M:=by
  have h₀:Prefix π L j s.M 0 s.M :=
    fun _ _ => ⟨fun _ => rfl,fun _ _ he => False.elim (Nat.not_lt_zero _ he)⟩
  exact (iterate h hp hlen hroom h₀ prefix_frame
    (prefix_act ⟨rfl,h.2.1,h.2.2⟩ hc)).2
def All (π:Proof) (L:Log) (js:List Job) (M N:Mem):Prop :=
   ∀ k,240≤k →
     ((∀ j∈js,∀ i (hi:i < L.length),¬ Hits j L[i].1 k)→ rd N k=rd M k) ∧
     (∀ j∈js,∀ i (hi:i < L.length),Hits j L[i].1 k→ rd N k=data j π L i hi)
theorem run_sem (js:List Job) (h:Compiled.Admissible x π L) (hc : ¬Bad L)
    (hp:Ptr (pos π) s) (hlen:rd s.M limitReg=toWord L.length) (hroom:2^34≤s.M.size) :
    All π L js s.M (semXIR (crTape x π L) (run js) s).M:=by
  induction js with
  | nil =>
    rw [run,skip_sem]
    exact fun _ _ => ⟨fun _ => rfl,fun _ he => False.elim (List.not_mem_nil he)⟩
  | cons j js ih =>
    let u:=semXIR (crTape x π L) (run js) s
    have hu:rd u.M limitReg=toWord L.length:=by
      refine Eq.trans ((ih _ (by decide:240≤limitReg)).1 ?_) hlen
      rintro j' _ i hi ⟨r,hr,_,he⟩
      have hx:=(j'.1.safe j'.2 r hr).1
      unfold limitReg at he
      omega
    have hs:2^34≤u.M.size:=by unfold u;rw [size_sem];exact hroom
    have he:=prefix_sem j h hc (preserve _ _ hp (run_wf js) (run_ptr js)) hu hs
    rw [run,Lvm.X.semXIR_seq]
    intro k hk
    constructor
    · intro h
      exact ((he k hk).1 (fun i hi _ => h j List.mem_cons_self i hi)).trans
        ((ih k hk).1 fun j' hj => h j' (List.mem_cons_of_mem j hj))
    · intro j' hj i hi hi'
      by_cases he':j'=j
      · subst j'
        exact (he k hk).2 i hi hi hi'
      refine ((he k hk).1 ?_).trans ((ih k hk).2 j' ((List.mem_cons.mp hj).resolve_left he') i hi hi')
      exact fun l hl _ hl' => he' (hit_unique hc hi' hl').1
end ProjectedRow.LogTree.Keys
end

-- LogDates.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
open ProjectedTranscript (Bad)
open Lvm6.ProjectedPending (prevKey prevKey_eq lookup_mem)
open Lvm6.ProjectedSwitch (upTo present)
open Lvm6.ProjectedSetup (Both Ready address)
open Lvm6.ProjectedLedger (Stage)
open Quad.Pending (lookup)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 720000
attribute [local irreducible] semXIR rd runPrims
variable {L:Log} {π:Proof} {x:Digest} {t:Both} {a:Stage} {b:Snapshot}
  {M N:Mem} {s:St} {r k i j:ℕ} {u:Tag} {w:Fin 5}
theorem clean (hc : ¬Bad L):L.Nodup :=
  List.Nodup.of_map Prod.fst (by by_contra h;exact hc (.inl h))
theorem root_pointer (h:Represents x π b.log M (scan b 23) s) (hc : ¬Bad b.log)
    (hv:rootValid b a) (hr:present b.log (chosen b a)) :
    ∃ j,∃ hj:j < b.log.length,
      j=b.log.idxOf (prevKey b.log (chosen b a),chosen b a) ∧
      rd s.M (slot (location a 0 0))=cursor π b.log j:=by
  obtain ⟨⟨q,d⟩,he,hd⟩:=hr
  change d=chosen b a at hd
  subst d
  have h₀:scan b 23 (location a 0 0)=some (q,chosen b a):=by
    rw [prior_fixed b 23 (location a 0 0) (by exact Nat.zero_lt_succ 22)]
    exact (named_iff (d:=0) (j:=0) hc hv (by decide)).mpr ⟨rfl,he,rfl⟩
  have hs:=h.record _ (location_valid a (d:=0) (j:=0) (Nat.zero_le _) (by decide))
  rw [h₀] at hs
  obtain ⟨i,hi,hq,hp⟩:=hs
  refine ⟨i,hi,?_,hp⟩
  rw [prevKey_eq hc he,← hq,Zone.ordinal (clean hc) i hi]
theorem prefix_key (q:ByteArray) (j:ℕ) :
    lookup (L.take j) q≠none ↔ ∃ i,∃ hi:i < L.length,i < j∧L[i].1=q:=by
  constructor
  · intro h
    cases he:lookup (L.take j) q with
    | none => exact (h he).elim
    | some e =>
      have he':e.1=q:=by simpa using List.find?_some he
      obtain ⟨i,hi,hv⟩:=List.getElem_of_mem (List.mem_of_find?_eq_some he)
      have hl:=hi
      rw [List.length_take] at hl
      rw [List.getElem_take] at hv
      exact ⟨i,by omega,by omega,(congrArg Prod.fst hv).trans he'⟩
  rintro ⟨i,hi,hlt,hq⟩ hn
  have hf:i < (L.take j).length:=by rw [List.length_take];omega
  have hm:=List.getElem_mem hf
  rw [List.getElem_take] at hm
  exact (List.find?_eq_none.mp hn _ hm) (decide_eq_true hq)
theorem mark_range (hr:r < u.rows):2^30≤u.mark r∧u.mark r < 2^31:=by
  cases u <;> simp only [Tag.mark,Tag.rows] at * <;> omega
theorem recording (h:All π L jobs M N) (hr:r < u.rows)
    (hi:i < L.length) (hq:L[i].1=u.key r) (w:Fin 5) :
    rd N (u.cell w r)=data (u,w) π L i hi :=
  (h _ (le_trans (by decide:240≤2^27) (u.safe w r hr).1)).2
    _ (all_jobs (u,w)) i hi ⟨r,hr,hq,rfl⟩
def Blank (M:Mem) := ∀ k,2^30≤k→k < 2^32→ rd M k=0
theorem prior_mark (h:All π L jobs M N) (hz:Blank M)
    (ht:RdDom (pos π) x π L) (hr:r < u.rows) (hj:j < L.length) :
    rd N (u.mark r)≠0∧rd N (u.mark r) < cursor π L j ↔
      lookup (L.take j) (u.key r)≠none:=by
  rw [prefix_key]
  have here (i:ℕ) (hi:i < L.length) (hq:L[i].1=u.key r) :
      rd N (u.mark r)≠0∧(rd N (u.mark r) < cursor π L j↔i < j):=by
    have ha:=ht.posE_lt hi
    have hb:=ht.posE_lt hj
    have he:rd N (u.mark r)=cursor π L i:=recording h hr hi hq 0
    rw [he,cursor,cursor,BitVec.lt_def,toNat_toWord (by omega),toNat_toWord (by omega),
      Zone.posOrder L _ hi hj]
    refine ⟨?_,Iff.rfl⟩
    intro e
    have hh:=congrArg BitVec.toNat e
    rw [toNat_toWord (by omega),show (0:Word).toNat=0 by rfl] at hh
    unfold posE4 at hh
    omega
  constructor
  · rintro ⟨hv,hl⟩
    by_cases hh : ∃ i,∃ hi:i < L.length,L[i].1=u.key r
    · obtain ⟨i,hi,hq⟩:=hh
      exact ⟨i,hi,(here i hi hq).2.mp hl,hq⟩
    have hm:=mark_range hr
    apply False.elim
    apply hv
    refine ((h _ (by omega:240≤u.mark r)).1 ?_).trans (hz _ hm.1 (by omega))
    rintro ⟨v,w⟩ _ i hi ⟨l,hv,hq,he⟩
    obtain ⟨hu,_,hl'⟩:=Tag.different (t:=u) (w:=0) (u:=v) (v:=w) hr hv he
    subst v l
    exact hh ⟨i,hi,hq⟩
  rintro ⟨i,hi,hlt,hq⟩
  exact ⟨(here i hi hq).1,(here i hi hq).2.mpr hlt⟩
theorem seed (h:All π L jobs M N) (hc : ¬Bad L) (ht:Ready t L)
    (hr:r < u.rows) (e:Lvm6.ProjectedSetup.Index) (he:u.key r=address e)
    (root:Digest) (hl:lookup (upTo L root) (u.key r)≠none) (hk:k < 4) :
    rd N (u.digest r k)=Tapping.limbAt (t e) k:=by
  obtain ⟨i,hi,_,hq⟩:=(prefix_key _ _).mp hl
  have hm:(address e,L[i].2)∈L:=by
    rw [← he,← hq]
    exact List.getElem_mem hi
  have hd:=ht.fixed e _ (lookup_mem hc hm)
  let w:Fin 5:=⟨k+1,by omega⟩
  have hh:=recording h hr hi hq w
  rw [Tag.cell,ite_eq_right (by simp [w]),data,ite_eq_right (by simp [w])] at hh
  dsimp [w] at hh
  rw [hd,← Rows.limb_eq _ k hk]
  exact hh
end
end ProjectedRow.LogTree.Keys
end
