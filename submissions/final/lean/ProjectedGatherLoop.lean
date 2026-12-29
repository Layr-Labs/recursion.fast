import ProjectedGatherLanes
import LogMap

-- ProjectedGatherSite.lean
section
namespace ProjectedRow.Recode.Gather
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
attribute [local irreducible] semXIR rd runPrims Machine.scalar
variable {j:Stage} {R:TapRow j} {v:Input j} {s:St} {M N:Mem}
def layout:(j:Stage)→Delivery.Map j
  | .first => Delivery.bigMap
  | .middle => Delivery.midMap
def seed (j:Stage) (i:Nat):=(layout j).b + i * tapWords j
theorem seed_bounds (p:Fin (length j)):2^27≤seed j p.val ∧
    seed j p.val + 20≤encoded j∧encoded j≤2^34:=by
  have:=p.isLt
  cases j <;> norm_num [seed,tapWords,layout,Delivery.bigMap,Delivery.defaultMap,Delivery.midMap,
    encoded,flags,length] at * <;> omega
def load (j:Stage):Dense.Op:=readSeed j ;; .block (prepare j) ;; reduce
structure LoadedAt (e:Answer j) (v:Input j) (p:Fin (length j)) (M N:Mem):Prop where
  good:Geo.Good N
  table:Transformed j v N
  row:Loaded e.tap N
  pos:rd N 143=toWord p.val
  next:rd N 169=toWord (seed j (p.val+1))
  keep : ∀ k,2^27≤k→ rd N k=rd M k
theorem load_spec (I:Array Word) {e:Answer j} {p:Fin (length j)}
    (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ht:Transformed j v s.M)
    (ha:rd s.M 160=toWord (seed j p.val)) (hp:rd s.M 143=toWord p.val)
    (hd:e.stored s.M (seed j p.val)) :
    LoadedAt e v p s.M (semXIR I (load j).ir s).M:=by
  let r:=semXIR I (readSeed j).ir s
  let u:=semXIR I (.blk (prepare j)) r
  let q:=semXIR I reduce.ir u
  obtain ⟨hl,hu,hu'⟩:=seed_bounds p
  have hr:Seed (seed j p.val) (tapWords j) s.M r.M:=read_seed hi hs ha (by omega) (by omega) j
  have hm:u.M=runPrims (prepare j) r.M:=by simp only [u,semXIR]
  have hq:2^34≤u.M.size:=by unfold u; rw [size_sem]; exact hr.room
  obtain ⟨hg,hf⟩:=reduce_spec (s:=u) I (by rw [hm];exact prep_inv hr.inv) hq
  have frame (k) (hk:2^27≤k):rd q.M k=rd s.M k:=by
    have ht':tapWords j≤12:=by cases j <;> decide
    exact (hf _ (by omega)).trans ((hm ▸ (prep_frame (M:=r.M) (j:=j) (k:=k)
      (by unfold spare;omega)):rd u.M k=rd r.M k).trans (hr.frame _ (by omega) (by omega)))
  rw [load,Dense.Op.ir,semXIR_seq,Dense.Op.ir,semXIR_seq,Dense.Op.ir]
  refine ⟨hg,fft_transfer ht (fun k hk _ => frame _ (by have:=tr_lo j;omega)),?_,?_,?_,frame⟩
  · apply loaded_transfer (M:=u.M) _ (fun _ hk _ => hf _ (by omega))
    rw [hm]
    exact seeded hd hr
  · refine (hf _ (by decide)).trans ?_
    rw [hm,show rd (runPrims (prepare j) r.M) 143=rd r.M 143 from ?_,hr.frame _ (by decide) (by left;decide),hp]
    apply rd_runPrims_of_not_writes
    cases j <;> decide +kernel
  refine (hf 169 (by decide)).trans ?_
  rw [hm,prep_frame (by right;left;rfl),hr.addr,seed,seed,Nat.succ_mul,Nat.add_assoc]
def bump:Dense.Op := .block [cp 160 169,.op .add 143 143 cOne]
def row (j:Stage):Dense.Op:=load j ;; each (oneLane j) (lanes j) ;; bump
structure One (e:Answer j) (v:Input j) (p:Fin (length j)) (M N:Mem):Prop where
  inv:Inv N
  pos:rd N 143=toWord (p.val+1)
  next:rd N 160=toWord (seed j (p.val+1))
  cells : ∀ l:Fin (lanes j),Geo.Cell (small j) N (encodedAt j l.val p.val) (value e.tap v l)
  keep : ∀ k,2^27≤k→(∀ l:Fin (lanes j),k≠encodedAt j l.val p.val)→ rd N k=rd M k
theorem row_spec (I:Array Word) {e:Answer j} {p:Fin (length j)}
    (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ht:Transformed j v s.M) (ha:rd s.M 160=toWord (seed j p.val))
    (hp:rd s.M 143=toWord p.val) (hd:e.stored s.M (seed j p.val)) :
    One e v p s.M (semXIR I (row j).ir s).M:=by
  let u:=semXIR I (load j).ir s
  let t:=semXIR I (each (oneLane j) (lanes j)).ir u
  have hu:LoadedAt e v p s.M u.M:=load_spec I hi hs ht ha hp hd
  have ht':Result e.tap v p u.M t.M (lanes j) :=
    lanes_spec I hu.row hu.table hu.pos hu.good (by unfold u; rw [size_sem];exact hs) _ le_rfl
  have h143:rd t.M 143=toWord p.val :=
    (ht'.frame _ (by decide) (fun l _ => by have:=(place j l p).1;omega)).trans hu.pos
  have h169:rd t.M 169=toWord (seed j (p.val+1)) :=
    (ht'.frame _ (by decide) (fun l _ => by have:=(place j l p).1;omega)).trans hu.next
  have hroom:=ht'.good.room
  have H:rd t.M cOne=toWord 1:=ht'.good.inv.2 _ (by decide)
  have keep (k) (hk:2^27≤k):rd (semXIR I bump.ir t).M k=rd t.M k:=by
    simp (disch:=omega) only [bump,cp,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  rw [row,Dense.Op.ir,semXIR_seq,Dense.Op.ir,semXIR_seq]
  change One e v p s.M (semXIR I bump.ir t).M
  refine ⟨inv_sem _ (by simp +decide [bump,Dense.Op.ir,WF,cp]) ht'.good.inv,?_,?_,
    fun l => (ht'.cells l l.isLt).move (keep _ (place _ l p).1),?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [bump,cp,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,h143,H,toWord_add]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [bump,cp,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,h169,BitVec.or_self]
  exact fun k hk h => (keep k hk).trans ((ht'.frame k (by omega) (fun l _ => h l)).trans (hu.keep k hk))
end
end ProjectedRow.Recode.Gather
end

-- ProjectedGatherLoop.lean
section
namespace ProjectedRow.Recode.Gather
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
attribute [local irreducible] semXIR rd runPrims Machine.scalar
variable {j:Stage} {R:TapRow j} {v:Input j} {s:St} {M N:Mem}
abbrev Answers (j:Stage):=Fin (length j)→Answer j
def table (E:Answers j) (v:Input j):WordArray j:=fun i => value (E i).tap v
def outside (j:Stage) (k:ℕ):=k < encoded j∨trans j≤k
def inputs (E:Answers j) (Ω:Finset (Fin (length j))) (M:Mem) :=
  ∀ p∈Ω,recorded M (seed j p.val) (E p)∧atRow (E p) p
variable {E:Answers j} {n:ℕ}
structure Status (E:Answers j) (v:Input j) (M:Mem) (n:Nat) (s:St):Prop where
  inv:Inv s.M
  room:2^34≤s.M.size
  pos:rd s.M 143=toWord n
  next:rd s.M 160=toWord (seed j n)
  done : ∀ p:Fin (length j),p.val < n → ∀ l:Fin (lanes j),
    Geo.Cell (small j) s.M (encodedAt j l.val p.val) (table E v p l)
  keep : ∀ k,2^27≤k→ outside j k→ rd s.M k=rd M k
theorem Status.move {q:St} (h:Status E v M n s)
    (hi:Inv q.M) (hs:q.M.size=s.M.size)
    (hk : ∀ k,143≤k→k≠200→ rd q.M k=rd s.M k):Status E v M n q:=by
  refine ⟨hi,hs.symm ▸ h.room,(hk _ le_rfl (by decide)).trans h.pos,
    (hk _ (by decide) (by decide)).trans h.next,?_,?_⟩
  · intro p hp l
    have:=(place j l p).1
    exact (h.done p hp l).move (hk _ (by omega) (by omega))
  exact fun k h₁ h₂ => (hk k (by omega) (by omega)).trans (h.keep k h₁ h₂)
theorem next (I:Array Word) (hv:Transformed j v M) (he:inputs E Finset.univ M)
    (hn:n < length j) (h:Status E v M n s) :
    Status E v M (n+1) (decS 200 (semXIR I (row j).ir s)):=by
  let p:Fin (length j):=⟨n,hn⟩
  let q:=semXIR I (row j).ir s
  obtain ⟨hr,hp⟩:=he p (Finset.mem_univ _)
  obtain ⟨hl,hu,_⟩:=seed_bounds p
  have hb:tapWords j≤12:=by cases j <;> decide
  have hs:(E p).stored s.M (seed j p.val) :=
    stored_recorded hr hp h.pos (fun k hk => h.keep _ (by omega) (.inl (by omega)))
  have hg:Transformed j v s.M :=
    fft_transfer hv (fun k hk _ => h.keep _ (by have:=tr_lo j;omega) (.inr hk))
  have hw:One (E p) v p s.M q.M:=row_spec I h.inv h.room hg h.next h.pos hs
  have H:Status E v M (n+1) q:=by
    refine ⟨hw.inv,by unfold q;rw [size_sem];exact h.room,hw.pos,hw.next,?_,?_⟩
    · intro i hi l
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq|hlt
      · have hip:i=p:=Fin.ext heq
        subst i
        exact hw.cells l
      apply (h.done i hlt l).move
      exact hw.keep _ (place j l i).1
        (fun u h' => (Nat.ne_of_lt hlt) (congrArg Fin.val (unique h').2))
    intro k hk hq
    refine (hw.keep k hk ?_).trans (h.keep _ hk hq)
    intro l
    have:=(place j l p).2.1
    have hv':encoded j≤encodedAt j l.val p.val:=by unfold encodedAt;omega
    unfold outside at hq
    omega
  exact H.move (inv_decS hw.inv (by decide)) (size_decS ..) (fun k _ h => rd_decS h.symm _)
def beginGather (j:Stage):List Prim:=[set 143 0,set 160 (seed j 0),set 191 (length j)]
def program (j:Stage):Dense.Op :=
  .block (beginGather j) ;; .repeatK 200 191 (length j) (row j)
theorem initialized (I:Array Word) (E:Answers j) (v:Input j) (hi:Inv s.M)
    (hr:2^34≤s.M.size) :
    let t:=semXIR I (.blk (beginGather j)) s
    Status E v s.M 0 t∧rd t.M 191=toWord (length j):=by
  refine ⟨⟨inv_sem _ (by simp +decide [beginGather,WF,X.set,Prim.dst]) hi,by rw [size_sem];exact hr,
    ?_,?_,fun p h => False.elim (Nat.not_lt_zero p.val h),?_⟩,?_⟩
  all_goals
    try intro k hk _
    simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [beginGather,X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
theorem gather (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hv:Transformed j v s.M) {Ω:Finset (Fin (length j))} (he:inputs E Ω s.M) :
    let N:=(semXIR I (program j).ir s).M
    Inv N∧Produced j Ω (table E v) N ∧ ∀ k,2^27≤k→ outside j k→ rd N k=rd s.M k:=by
  let d:Answers j:=fun p => if p∈Ω then E p else reply s.M (seed j p.val) p
  have hd:inputs d Finset.univ s.M:=by
    intro p _
    unfold d
    split
    · exact he p ‹_›
    exact reply_recorded _ _ _
  let t:=semXIR I (.blk (beginGather j)) s
  let q:St:=⟨entryK 200 191 (toWord (length j)) t.M,t.o⟩
  obtain ⟨ht,hc⟩:=initialized (s:=s) I d v hi hr
  have hq:Status d v s.M 0 q :=
    ht.move (inv_entryK ht.inv (by decide)) (size_entryK ..)
      (fun k hk he => entryK_frame _ he.symm (by unfold cTmp;omega))
  have hn:length j < 2^64:=by cases j <;> decide
  have h:Status d v s.M (length j) (semXIR I (program j).ir s):=by
    rw [program,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
    change Status d v s.M _ (semXIR I (.loopK 200 191 (toWord (length j)) (row j).ir) t)
    rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=191) (k:=length j) ht.inv
      (by decide) (by unfold regs;decide) (by decide) (by decide) hc hn hn,
      min_self,toNat_toWord hn]
    simpa only [Nat.zero_add] using (iterL_ind (m:=length j)
      (Status d v s.M) (fun _ _ h g => next I hv hd h g) (length j) 0 q (by omega) hq)
  refine ⟨h.inv,?_,h.keep⟩
  intro p hp l
  simpa only [table,d,ite_eq_left hp] using h.done p p.isLt l
end
end ProjectedRow.Recode.Gather
end
