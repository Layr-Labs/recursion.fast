import LogRef
import LogDigest

-- LogTime.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth.Zone
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
attribute [local irreducible] tag n parse
variable {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells} {b:Snapshot}
  {z:Location} {i:Nat}
theorem child_ref (h:Represents x π L mm m s) (hi:i < L.length)
    (hv:z.Valid) (hd:0 < z.depth) (he:parse L[i].1=some z.parent)
    (hp:rd s.M 153=toWord z.pos) (hc:rd s.M 168=toWord (posE4 (pos π) L i)) :
    targetWords (semXIR (crTape x π L) loadChild s) =
      packBytes (slice L[i].1 (8+32*(z.pos%2))).toList:=by
  let I:=crTape x π L
  let a:=posE4 (pos π) L i + 1 + parentOffset z
  have hl:a + 3 < 2^64:=by
    have ht:=h.domain.posE_lt hi
    have:=parse_size he
    unfold a parentOffset
    omega
  have ha:=child_address h.ptr.1 z.pos _ hp ((bounded hv).2.trans (by decide)) hc
  have hw:WF loadChild:=by simp +decide [loadChild,crLd4,WF]
  rw [loadChild,Lvm.X.semXIR_seq,targetWords,
    cr_ld4_sem I _ (inv_sem I hw.1 h.ptr.1) hl ha,cr_pk_digest_eq4]
  have ht:=child_word h hi hv hd he
  exact congrArg₂ List.cons (ht 0 (by decide)) (congrArg₂ List.cons (ht 1 (by decide))
    (congrArg₂ List.cons (ht 2 (by decide))
      (congrArg₂ List.cons (ht 3 (by decide)) rfl)))
attribute [local irreducible] semXIR slice packBytes
variable (u:Zone) {k:Nat}
theorem parent_flag (h:Represents x π L mm m s) (hv:(u.point k).Valid)
    (hd:0 < u.depth) (hp:rd s.M 153=toWord k) :
    rd (semXIR (crTape x π L) u.ref s).M 168=rd s.M (slot (u.point k).parent):=by
  let I:=crTape x π L
  have hw:WF u.goParent:=by simp +decide [goParent,WF,Prim.dst]
  have hc:WF loadChild:=by simp +decide [loadChild,crLd4,WF]
  rw [ref,ite_eq_right hd.ne',Lvm.X.semXIR_seq,
    frame I loadChild _ hc (inv_sem I hw h.ptr.1) 168 (by decide)
      (by simp +decide [loadChild,crLd4,Writes]),
    (u.goParent_sem I h.ptr.1 k hv hd hp).1]
theorem parent_value (h:Represents x π L mm m s) (hv:(u.point k).Valid)
    (hd:0 < u.depth) (hp:rd s.M 153=toWord k)
    {e:Merkle.Entry} (he:m (u.point k).parent=some e) :
    targetWords (semXIR (crTape x π L) u.ref s) =
      packBytes (slice e.1 (8+32*(k%2))).toList:=by
  let I:=crTape x π L
  have hv':=parent_valid hv hd
  have hr:=h.record _ hv'
  rw [he] at hr
  obtain ⟨i,hi,hq,hx⟩:=hr
  have hw:Fixed u.goParent:=by
    constructor
    · simp +decide [goParent,WF,Prim.dst]
    · simp +decide [goParent,Lo,Prim.dst]
    · simp [goParent,NoLoopT]
    · intro j hj
      simp [goParent,Writes,Prim.dst]
      unfold rP rCW at hj
      omega
  obtain ⟨hx',hp'⟩:=u.goParent_sem I h.ptr.1 k hv hd hp
  rw [ref,ite_eq_right hd.ne',Lvm.X.semXIR_seq,← hq]
  exact child_ref (z:=u.point k) (hw.rep I h) hi hv hd
    (h.located (u.point k).parent L[i] (he.trans (congrArg some hq.symm)))
    hp' (hx'.trans hx)
def bits:Nat:=if u.depth=0 then 256 else u.width
def time:XIR:=if u.depth=0 then .blk [] else .blk [.op .ltu 168 rP 168]
def checkedRef:=XIR.seq u.ref u.time
theorem fixed_time:Fixed u.time:=by
  unfold time
  split <;> constructor
  all_goals first
    | solve | simp +decide [WF,Lo,NoLoopT,Prim.dst]
    | intro k hk
      simp [Writes,Prim.dst] <;> (unfold rP rCW at hk;omega)
theorem fixed_checkedRef:Fixed u.checkedRef :=
    ⟨⟨u.fixed_ref.wf,u.fixed_time.wf⟩,⟨u.fixed_ref.lo,u.fixed_time.lo⟩,⟨u.fixed_ref.no,u.fixed_time.no⟩,
      fun i hi => not_or.mpr ⟨u.fixed_ref.keep i hi,u.fixed_time.keep i hi⟩⟩
theorem keep_time (I:Array Word) (h:Inv s.M) (i:ℕ) (hi:i < 168) :
    rd (semXIR I u.time s).M i=rd s.M i:=by
  refine frame I _ _ u.fixed_time.wf h _ (by unfold regs;omega) ?_
  unfold time
  split <;> simp [Writes,Prim.dst] <;> omega
theorem keep_checkedRef (I:Array Word) (hs:Inv s.M) (i:ℕ)
    (hi:i=158∨i=160):rd (semXIR I u.checkedRef s).M i=rd s.M i:=by
  rw [checkedRef,Lvm.X.semXIR_seq,u.keep_time _ (inv_sem _ u.fixed_ref.wf hs) _ (by omega)]
  exact u.keep_ref I hs i hi
theorem target_time (I:Array Word) (hs:Inv s.M) :
    targetWords (semXIR I u.time s)=targetWords s:=by
  rw [targetWords,targetWords,u.keep_time _ hs rQ0 (by decide),u.keep_time _ hs rQ1 (by decide),
    u.keep_time _ hs rQ2 (by decide),u.keep_time _ hs rQ3 (by decide)]
theorem time_ok (I:Array Word) (hs:Inv s.M) (hd:u.depth≠0) :
    rd (semXIR I u.time s).M 168≠0↔(rd s.M rP).toNat < (rd s.M 168).toNat:=by
  rw [time,ite_eq_right hd]
  simp only [semXIR,runPrims,List.foldl,Prim.run,rd_set_self
    ((by decide:168 < regs).trans_le hs.1),bit_lt,bit_true,decide_eq_true_eq]
  rfl
theorem posOrder (L:Log) (base:Nat) {i j:Nat} (hi:i < L.length) (hj:j < L.length) :
    posE4 base L i < posE4 base L j↔i < j:=by
  have h (a b:Nat) (hab:a < b) (hb:b < L.length) :
      posE4 base L a < posE4 base L b:=by
    induction b with
    | zero => omega
    | succ b ih =>
      have hs:posE4 base L b < posE4 base L (b+1):=by
        unfold posE4
        rw [entryOff_succ L (show b < L.length by omega),qWords]
        omega
      rcases (show a≤b by omega:a≤b).eq_or_lt with rfl|hh
      · exact hs
      exact lt_trans (ih hh (by omega)) hs
  refine ⟨fun hab => ?_,fun hlt => h _ _ hlt hj⟩
  by_contra! hx
  rcases hx.eq_or_lt with rfl|hh
  · omega
  exact (not_lt_of_ge (h _ _ hh hi).le) hab
theorem ordinal (hn:L.Nodup) (j:ℕ) (hj:j < L.length):L.idxOf L[j]=j:=by
  have hl:=List.idxOf_lt_length_of_mem (List.getElem_mem hj)
  exact (hn.getElem_inj_iff (hi:=hl) (hj:=hj)).mp (List.getElem_idxOf hl)
theorem earlier (hn:L.Nodup) (h:Represents x π L mm m s) (hi:i < L.length)
    (hv:(u.point k).Valid) (hd:0 < u.depth) (hk:rd s.M 153=toWord k) (ha:rd s.M rP=toWord (posE4 (pos π) L i))
    {e:Merkle.Entry} (he:m (u.point k).parent=some e) :
    rd (semXIR (crTape x π L) u.checkedRef s).M 168≠0↔L.idxOf L[i] < L.idxOf e:=by
  have hr:=h.record _ (parent_valid hv hd)
  rw [he] at hr
  obtain ⟨j,hj,hj',hw⟩:=hr
  have hi':posE4 (pos π) L i < 2^64:=by have:=h.domain.posE_lt hi; omega
  have hj'':posE4 (pos π) L j < 2^64:=by have:=h.domain.posE_lt hj; omega
  rw [checkedRef,Lvm.X.semXIR_seq,u.time_ok _ (inv_sem _ u.fixed_ref.wf h.ptr.1) hd.ne',
    u.fixed_ref.atPos _ h.ptr.1,ha,u.parent_flag h hv hd hk,hw,
    toNat_toWord hi',toNat_toWord hj'',posOrder L _ hi hj,← hj',
    ordinal hn _ hi,ordinal hn _ hj]
end ProjectedRow.LogTree.Depth.Zone
end

-- LogCompare.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth.Zone
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
attribute [local irreducible] tag n parse semXIR slice packBytes
variable (u:Zone) {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells} {b:Snapshot}
  {z:Location} {i k:Nat}
theorem compare_sem (h:Represents x π L mm m s) (hb:Params b s)
    (cl:b.log=L∧L.Nodup) (hx:rd s.M rP=toWord (posE4 (pos π) L i))
    (hi:i < L.length) (hv:(u.point k).Valid) (hp:rd s.M 153=toWord k)
    (ha:rd s.M 160=toWord (responsePos π L i hi)) :
    let I:=crTape x π L
    let v:=semXIR I u.checkedRef s
    (rd v.M 168≠0∧rd (semXIR I (checks u.bits 4) v).M 162≠0) ↔
      accepts b.root (u.point k) (m (u.point k).parent) L[i]=true:=by
  let I:=crTape x π L
  let v:=semXIR I u.checkedRef s
  have hs:=u.fixed_checkedRef.rep I h
  have ha':rd v.M 160=toWord (responsePos π L i hi) :=
    (u.keep_checkedRef I h.ptr.1 160 (.inr rfl)).trans ha
  have hy:=answer hs hi ha'
  dsimp only
  have htarget:targetWords v=targetWords (semXIR I u.ref s):=by
    unfold v
    rw [checkedRef,Lvm.X.semXIR_seq,target_time u _ (inv_sem I u.fixed_ref.wf h.ptr.1)]
  by_cases hd:u.depth=0
  · have hn:u.ref=u.rootRef:=ite_eq_left hd
    have hr:=u.rootRef_sem I h.ptr.1 hb
    have hv0:v=semXIR I u.rootRef s:=by
      unfold v
      rw [checkedRef,Lvm.X.semXIR_seq,hn,time,ite_eq_left hd,semXIR]
      rfl
    have ht:targetWords v=packBytes (b.root.value (u.point 0)).toList:=by rw [hv0,hr.2]
    rw [checks_agree hs.ptr.1 ht I hy,bits,ite_eq_left hd,← full_iff,show semXIR (crTape x π L) u.checkedRef s=semXIR I u.rootRef s from hv0,hr.1]
    simp [accepts,point,hd,Clock.value,eq_comm]
  have hd':=Nat.pos_of_ne_zero hd
  cases he:m (u.point k).parent with
  | none =>
    have hn:rd v.M 168=0:=by
      by_contra hh
      change rd v.M 168≠0 at hh
      unfold v at hh
      rw [checkedRef,Lvm.X.semXIR_seq,u.time_ok _ (inv_sem _ u.fixed_ref.wf h.ptr.1) hd,
        u.parent_flag h hv hd' hp,(h.vacant (parent_valid hv hd')).mpr he] at hh
      exact Nat.not_lt_zero _ hh
    rw [hn]
    simp [accepts,show (u.point k).depth≠0 from hd]
  | some e =>
    have ht:=htarget.trans (u.parent_value h hv hd' hp he)
    rw [checks_agree hs.ptr.1 ht I hy,bits,ite_eq_right hd,← retained_iff,
      u.earlier cl.2 h hi hv hd' hp hx he]
    have hchild:slice e.1 (8+32*(k%2))=Lvm6.ProjectedShort.child k e:=by
      unfold Lvm6.ProjectedShort.child slice
      congr 1
      split <;> omega
    rw [hchild]
    have hclock:b.root.L=L:=cl.1
    simp only [accepts,show (u.point k).depth≠0 from hd,ite_false,decide_eq_true_eq,hclock]
    exact and_comm.trans (and_congr eq_comm Iff.rfl)
end ProjectedRow.LogTree.Depth.Zone
end

-- LogStore.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3500
set_option maxHeartbeats 750000
structure Cursor (x:Digest) (π:Proof) (L:Log) (mm:Mem) (b:Snapshot) (i:Nat)
    (m:Cells) (s:St):Prop where
  clock:b.log=L∧L.Nodup
  rep:Represents x π L mm m s
  params:Params b s
  here:rd s.M rP=toWord (posE4 (pos π) L i)
variable {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells} {b:Snapshot}
  {z:Location} {i:Nat} {p:XIR}
theorem Cursor.fixed (h:Cursor x π L mm b i m s) (g:Fixed p) :
    Cursor x π L mm b i m (semXIR (crTape x π L) p s) :=
  ⟨h.clock,g.rep _ h.rep,h.params.move (g.high _ h.rep.ptr.1),(g.atPos _ h.rep.ptr.1).trans h.here⟩
def save:XIR := .store 158 rP
def skip:XIR := .blk []
theorem Cursor.save_entry (h:Cursor x π L mm b i m s) (hi:i < L.length)
    (hp:parse L[i].1=some z) (ha:rd s.M 158=toWord (slot z)) :
    Cursor x π L mm b i (Function.update m z (some L[i])) (semXIR (crTape x π L) save s):=by
  refine ⟨h.clock,h.rep.store (parsed hp) hi (by decide) (by decide) ha h.here hp _,?_,?_⟩
  · apply h.params.move
    intro k hk hl
    exact storeM_frame h.rep.ptr.1 (by decide:158≠cTmp) hl (by unfold cTmp;omega)
  · exact (storeM_frame h.rep.ptr.1 (by decide:158≠cTmp) (by decide:rP < regs)
      (by decide:rP≠cTmp)).trans h.here
theorem skip_sem (I:Array Word) (s:St):semXIR I skip s=s:=rfl
theorem branch_zero {I:Array Word} {c:Nat} {p q:XIR}
    (h:rd s.M c=0):semXIR I (.ite c p q) s=semXIR I q s:=by rw [semXIR,ite_eq_left h]
theorem branch_pos {I:Array Word} {c:Nat} {p q:XIR}
    (h:rd s.M c≠0):semXIR I (.ite c p q) s=semXIR I p s:=by rw [semXIR,ite_eq_right h]
namespace Zone
variable (u:Zone)
attribute [local irreducible] semXIR parse tag n check accepts
def saveIf:XIR :=
  .seq u.checkedRef (.ite 168 (.seq (checks u.bits 4) (.ite 162 save skip)) skip)
def choose:XIR := .seq u.locate (.ite 159 skip u.saveIf)
def single:XIR := .seq u.guard (.ite 156 u.choose skip)
variable {k:Nat}
theorem saveIf_sem (h:Cursor x π L mm b i m s) (hi:i < L.length)
    (hp:parse L[i].1=some (u.point k)) (hk:rd s.M 153=toWord k)
    (hl:rd s.M 158=toWord (slot (u.point k)))
    (ha:rd s.M 160=toWord (responsePos π L i hi)) :
    Cursor x π L mm b i
      (if accepts b.root (u.point k) (m (u.point k).parent) L[i] then
        Function.update m (u.point k) (some L[i]) else m)
      (semXIR (crTape x π L) u.saveIf s):=by
  let I:=crTape x π L
  let v:=semXIR I u.checkedRef s
  let w:=semXIR I (checks u.bits 4) v
  have hv:Cursor x π L mm b i m v:=h.fixed u.fixed_checkedRef
  have hw:Cursor x π L mm b i m w:=hv.fixed (fixed_checks _ _)
  have he:=u.compare_sem h.rep h.params h.clock h.here hi (parsed hp) hk ha
  dsimp only at he
  rw [saveIf,Lvm.X.semXIR_seq]
  by_cases hf:rd v.M 168=0
  · rw [branch_zero hf,skip_sem,ite_eq_right (fun h' => (he.mpr h').1 hf)]
    exact hv
  rw [branch_pos hf,Lvm.X.semXIR_seq]
  by_cases hg:rd w.M 162=0
  · rw [branch_zero hg,skip_sem,ite_eq_right (fun h' => (he.mpr h').2 hg)]
    exact hw
  rw [branch_pos hg,ite_eq_left (he.mp ⟨hf,hg⟩)]
  exact hw.save_entry hi hp ((check_frame _ _ _ hv.rep.ptr.1 I 158 (by decide)).trans
    ((u.keep_checkedRef I h.rep.ptr.1 158 (.inl rfl)).trans hl))
theorem choose_sem (h:Cursor x π L mm b i m s) (hi:i < L.length)
    (hp:parse L[i].1=some (u.point k)) (hn:L[i].1.size=u.n) (hk:rd s.M 153=toWord k) :
    Cursor x π L mm b i (insert b.root u.depth m L[i])
      (semXIR (crTape x π L) u.choose s):=by
  let I:=crTape x π L
  let v:=semXIR I u.locate s
  have hv:Cursor x π L mm b i m v:=h.fixed u.fixed_locate
  obtain ⟨hk',hl,he,ha⟩:=u.locate_sem (z:=u.point k) h.rep hi h.here hp hn hk
  have hg:rd v.M 159=0↔m (u.point k)=none :=
    he ▸ h.rep.vacant (parsed hp)
  rw [choose,Lvm.X.semXIR_seq,insert,hp]
  by_cases hn:m (u.point k)=none
  · rw [branch_zero (hg.mpr hn)]
    simp only [show (u.point k).depth=u.depth by rfl,hn,true_and]
    exact u.saveIf_sem hv hi hp hk' hl ha
  · rw [branch_pos (mt hg.mp hn),skip_sem]
    simp only [hn,false_and,and_false,ite_false]
    exact hv
noncomputable def changeAt (b:Snapshot) (m:Cells) (e:Merkle.Entry) :=
  if u.check e.1≠none then insert b.root u.depth m e else m
theorem single_sem (h:Cursor x π L mm b i m s) (hi:i < L.length) :
    Cursor x π L mm b i (u.changeAt b m L[i])
      (semXIR (crTape x π L) u.single s):=by
  let I:=crTape x π L
  let v:=semXIR I u.guard s
  have hv:Cursor x π L mm b i m v:=h.fixed u.fixed_guard
  obtain ⟨he,hn⟩:=u.guard_pass h.rep hi h.here
  rw [single,Lvm.X.semXIR_seq,changeAt]
  by_cases hg:rd v.M 156=0
  · rw [branch_zero hg,skip_sem,ite_eq_right (fun h' => (he.mpr h') hg)]
    exact hv
  rw [branch_pos hg,ite_eq_left (he.mp hg)]
  have hp:=(u.checked.mp (hn hg)).1
  have hk:rd v.M 153=toWord (rd v.M 153).toNat:=by
    rw [← BitVec.toNat_inj,toNat_toWord (BitVec.isLt _)]
  exact u.choose_sem hv hi hp (u.checked.mp (hn hg)).2.2.2 hk
end Zone
end ProjectedRow.LogTree.Depth
end

-- LogStages.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3500
set_option maxHeartbeats 600000
def lane (a d:Nat) (g:Fin 3):XIR :=
  if h:a < 2∧d≤(if a=0 then 22 else 21) then
    Zone.single ⟨a,d,g,h.1,h.2,Nat.two_pow_pos d⟩
  else skip
def columns (a d:Nat):XIR :=
  .seq (.seq (lane a d 0) (lane a d 1)) (lane a d 2)
def step (d:Nat):XIR := .seq (columns 0 d) (columns 1 d)
def gate (g:Fin 3):ℕ:=if g=0 then 73 else if g=1 then 225 else 289
noncomputable def filter (a d:Nat) (g:Fin 3) (r:Clock) (m:Cells) (e:Merkle.Entry) :=
  match parse e.1 with
  | none => m
  | some z => if z.level=a∧z.depth=d∧e.1.size=gate g then insert r d m e else m
attribute [local irreducible] parse Zone.check insert semXIR
theorem filtered (u:Zone) (b:Snapshot) (e:Merkle.Entry) (m:Cells) :
    u.changeAt b m e=filter u.level u.depth u.form b.root m e:=by
  unfold Zone.changeAt filter
  cases hh:u.check e.1 with
  | none =>
    cases he:parse e.1 with
    | none => simp
    | some z =>
      have hf : ¬(z.level=u.level∧z.depth=u.depth∧e.1.size=gate u.form):=by
        intro h
        have hh':=u.checked.mpr ⟨he,h⟩
        rw [hh] at hh'
        contradiction
      simp [hf]
  | some z =>
    obtain ⟨he,hf,hd,ht⟩:=u.checked.mp hh
    rw [he]
    change e.1.size=gate u.form at ht
    simp [hf,hd,ht]
variable {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells} {b:Snapshot} {i:Nat}
theorem lane_sem (a d:Nat) (g:Fin 3) (h:Cursor x π L mm b i m s) (hi:i < L.length) :
    Cursor x π L mm b i (filter a d g b.root m L[i]) (semXIR (crTape x π L) (lane a d g) s):=by
  by_cases hv:a < 2∧d≤(if a=0 then 22 else 21)
  · rw [lane,dite_eq_left hv]
    let u:Zone:=⟨a,d,g,hv.1,hv.2,Nat.two_pow_pos d⟩
    have hc:=u.single_sem h hi
    rw [filtered] at hc
    exact hc
  · rw [lane,dite_eq_right hv,skip_sem,filter]
    cases he:parse L[i].1 with
    | none => exact h
    | some z =>
      have hf : ¬(z.level=a∧z.depth=d∧L[i].1.size=gate g):=by
        rintro ⟨rfl,rfl,_⟩
        exact hv ⟨(parsed he).1,(parsed he).2.1⟩
      simp only [hf,ite_false]
      exact h
noncomputable def stageFilter (a d:Nat) (r:Clock) (m:Cells) (e:Merkle.Entry) :=
  match parse e.1 with
  | none => m
  | some z => if z.level=a∧z.depth=d then insert r d m e else m
theorem all_forms (a d:Nat) (r:Clock) (m:Cells) (e:Merkle.Entry) :
    filter a d 2 r (filter a d 1 r (filter a d 0 r m e) e) e=stageFilter a d r m e:=by
  simp only [filter,stageFilter]
  cases he:parse e.1 with
  | none => rfl
  | some z =>
    rcases (parse_data he).2 with ⟨h|h,_⟩|⟨h,_⟩ <;>
      simp [h,show gate 0=73 by decide,show gate 1=225 by decide,show gate 2=289 by decide]
theorem all_lanes (d:Nat) (r:Clock) (m:Cells) (e:Merkle.Entry) :
    stageFilter 1 d r (stageFilter 0 d r m e) e=insert r d m e:=by
  simp only [stageFilter]
  cases he:parse e.1 with
  | none => rw [insert,he]
  | some z =>
    by_cases hd:z.depth=d
    · have hv:=(parsed he).1
      have hj:z.level=0∨z.level=1:=by omega
      rcases hj with hh|hh <;> simp [hh,hd]
    · simp [insert,he,hd]
theorem columns_sem (a d:Nat) (h:Cursor x π L mm b i m s) (hi:i < L.length) :
    Cursor x π L mm b i (stageFilter a d b.root m L[i]) (semXIR (crTape x π L) (columns a d) s):=by
  have hc:=lane_sem a d 2 (lane_sem a d 1 (lane_sem a d 0 h hi) hi) hi
  rw [all_forms] at hc
  simp only [columns,Lvm.X.semXIR_seq]
  exact hc
theorem step_one (x:Digest) (π:Proof) (L:Log) (b:Snapshot) (d:Nat)
    (hc:b.log=L∧L.Nodup):One x π L b d (step d):=by
  intro mm i hi m s hm hp ha
  have h:Cursor x π L mm b i m s:=⟨hc,hm,hp,ha⟩
  have h':=columns_sem 1 d (columns_sem 0 d h hi) hi
  rw [all_lanes] at h'
  simp only [step,Lvm.X.semXIR_seq]
  exact ⟨h'.rep,h'.params,h'.here⟩
def treeRead:Nat→XIR
  | 0 => skip
  | d+1 => .seq (treeRead d) (visit (step d))
theorem treeRead_sem (n:Nat) (he:b.log=L∧L.Nodup)
    (hr:Represents x π L mm (fun _ => none) s) (hp:Params b s) :
    let v:=semXIR (crTape x π L) (treeRead n) s
    Represents x π L mm (scan b n) v∧Params b v:=by
  induction n with
  | zero => rw [treeRead,skip_sem];exact ⟨hr,hp⟩
  | succ n ih =>
    simp only [treeRead,Lvm.X.semXIR_seq,scan]
    exact visit_sem (step_one _ _ _ _ n he) (he.1 ▸ List.prefix_refl _) ih.1 ih.2
end ProjectedRow.LogTree.Depth
end

-- LogCost.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
structure Part (p:XIR) (k:Nat):Prop where
  wf:WF p
  no:NoLoopT p
  clock : ¬Writes p rCW
  ptr : ¬Writes p 255
  size:sizeIR p≤k
  cost_le : ∀ t,cost p t≤k
  zero : ∀ t,outs p t=0
variable {p q:XIR} {a b d:Nat}
theorem Fixed.part (h:Fixed p) (hs:sizeIR p≤a) (hf : ∀ t,cost p t≤a)
    (ho : ∀ t,outs p t=0):Part p a :=
  ⟨h.wf,h.no,h.keep _ (.inr (.inl rfl)),h.keep _ (.inr (.inr (by decide))),hs,hf,ho⟩
theorem Part.seq (hp:Part p a) (hq:Part q b):Part (.seq p q) (a+b+1):=by
  refine ⟨⟨hp.wf,hq.wf⟩,⟨hp.no,hq.no⟩,not_or.mpr ⟨hp.clock,hq.clock⟩,
    not_or.mpr ⟨hp.ptr,hq.ptr⟩,?_,?_,?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add hp.size hq.size) _
  · intro t
    exact Nat.add_le_add_right (Nat.add_le_add (hp.cost_le t) (hq.cost_le t)) _
  · intro t
    rw [outs,hp.zero,hq.zero]
theorem Part.branch (i:Nat) (hp:Part p a) (hq:Part q b):Part (.ite i p q) (a+b+1):=by
  refine ⟨⟨hp.wf,hq.wf⟩,⟨hp.no,hq.no⟩,not_or.mpr ⟨hp.clock,hq.clock⟩,
    not_or.mpr ⟨hp.ptr,hq.ptr⟩,?_,?_,?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add hp.size hq.size) _
  · intro t
    rw [cost]
    have:=hp.cost_le t
    have:=hq.cost_le t
    omega
  · intro t
    rw [outs,hp.zero,hq.zero,max_self]
theorem Part.weaken (hp:Part p a) (ha:a≤b):Part p b :=
  ⟨hp.wf,hp.no,hp.clock,hp.ptr,hp.size.trans ha,fun t => (hp.cost_le t).trans ha,hp.zero⟩
theorem part_skip:Part skip 1:=by
  refine ⟨?_,trivial,?_,?_,le_rfl,fun _ => le_rfl,fun _ => rfl⟩ <;> simp [skip,WF,Writes]
theorem part_save:Part save 5:=by
  refine ⟨?_,trivial,?_,?_,le_rfl,fun _ => ?_,fun _ => rfl⟩ <;>
    simp +decide [save,WF,Writes,cost]
theorem part_guard (u:Zone):Part u.guard 31 :=
  u.fixed_guard.part le_rfl (fun _ => le_rfl) (fun _ => rfl)
theorem part_locate (u:Zone):Part u.locate 9 :=
  u.fixed_locate.part le_rfl (fun _ => le_rfl) (fun _ => rfl)
theorem part_checks (b n:Nat):Part (checks b n) (1+16*n):=by
  induction n with
  | zero => exact (fixed_checks _ _).part le_rfl (fun _ => le_rfl) (fun _ => rfl)
  | succ n ih =>
    have hi:Part (checkWord b n) 15 :=
      (fixed_word _ _).part le_rfl (fun _ => le_rfl) (fun _ => rfl)
    exact (ih.seq hi).weaken (by omega)
theorem part_ref (u:Zone):Part u.ref 31:=by
  refine u.fixed_ref.part ?_ (fun _ => ?_) (fun _ => ?_) <;>
    rw [Zone.ref] <;> split <;> first | rfl | (unfold Zone.rootRef;split <;> simp +decide [sizeIR,cost,outs])
theorem part_time (u:Zone):Part u.time 2:=by
  refine u.fixed_time.part ?_ (fun _ => ?_) (fun _ => ?_) <;>
    rw [Zone.time] <;> split <;> first | rfl | simp +decide [sizeIR,cost,outs]
theorem part_single (u:Zone):Part u.single 156:=by
  have hr:=((part_ref u).seq (part_time u)).seq (Part.branch 168
    ((part_checks u.bits 4).seq (Part.branch 162 part_save part_skip)) part_skip)
  have hp:=(part_locate u).seq (Part.branch 159 part_skip hr)
  exact ((part_guard u).seq (Part.branch 156 hp part_skip)).weaken (by decide)
theorem part_lane (a d:Nat) (g:Fin 3):Part (lane a d g) 156:=by
  by_cases h:a < 2∧d≤(if a=0 then 22 else 21)
  · rw [lane,dite_eq_left h]
    exact part_single _
  · rw [lane,dite_eq_right h]
    exact part_skip.weaken (by decide)
theorem part_columns (a d:Nat):Part (columns a d) 470 :=
  ((part_lane a d 0).seq (part_lane a d 1)).seq (part_lane a d 2)
theorem part_step (d:Nat):Part (step d) 941 :=
  (part_columns 0 d).seq (part_columns 1 d)
end ProjectedRow.LogTree.Depth
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxRecDepth 3000
set_option maxHeartbeats 550000
variable {x:Digest} {π:Proof} {L:Log} {s:St} {b:Snapshot}
theorem wf_tree (n:Nat):WF (treeRead n):=by
  induction n with
  | zero => exact part_skip.wf
  | succ n ih => exact ⟨ih,wf_visit (part_step n).wf (part_step n).clock⟩
theorem tree_keeps (n:Nat) : ¬Writes (treeRead n) 255:=by
  induction n with
  | zero => exact part_skip.ptr
  | succ n ih =>
    refine not_or.mpr ⟨ih,?_⟩
    simp +decide [visit,start,walkStart,read,clamp,advance,ceil8Ps,Writes,(part_step n).ptr]
theorem tree_bound (n:Nat) (h:Compiled.Admissible x π L) (hp:Ptr (pos π) s) :
    BoundsOk (crTape x π L) (extractorInput x π L).length (treeRead n) s:=by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih,visit_bounds h (preserve _ _ hp (wf_tree n) (tree_keeps n))
      (part_step n).wf (part_step n).no⟩
theorem tree_out (n t:Nat):outs (treeRead n) t=0:=by
  induction n with
  | zero => rfl
  | succ n ih => rw [treeRead,outs,ih,out_visit _ ((part_step n).zero _)]
theorem tree_size (n:Nat):sizeIR (treeRead n)≤1 + n*983:=by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [treeRead,sizeIR,size_visit]
    have:=(part_step n).size
    omega
theorem tree_cost (n t:Nat) :
    cost (treeRead n) t≤1 + n*(17 + t/5 * 966):=by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih =>
    rw [treeRead,cost,cost_visit,Nat.succ_mul]
    have:=Nat.mul_le_mul_left (t/5) (Nat.add_le_add_right ((part_step n).cost_le t) 25)
    omega
def tree:XIR:=treeRead 23
theorem tree_program :
    WF tree∧sizeIR tree≤22610 ∧ ∀ t,cost tree t≤392 + 4444 * t∧outs tree t=0:=by
  refine ⟨wf_tree _,tree_size _,fun t => ⟨?_,tree_out _ _⟩⟩
  unfold tree
  have:=tree_cost 23 t
  omega
end ProjectedRow.LogTree.Depth
end
