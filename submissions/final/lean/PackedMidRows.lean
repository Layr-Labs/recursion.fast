import PackedMidBase

-- PackedMidLoop.lean
section
section SourceFrontCheckLoop
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control
open RecursionFast Lvm.X
set_option maxHeartbeats 480000
set_option maxRecDepth 7000
def skipBody:=XIR.blk [.const 1116 0]
def bump:=XIR.blk [.op .add 1115 1115 1101]
def body (p:XIR):=XIR.seq (.ite 1114 skipBody p) bump
def run (n:Nat) (p:XIR):=XIR.loopK 200 1100 (toWord n) (body p)
theorem shape_middle:solveMiddle = .seq Middle.z0.ir (run 5 Middle.z387.ir):=rfl
theorem shape_last:solveLast = .seq Last.z0.ir (run 3 Last.z327.ir):=rfl
def carried (M N:Mem) := ∀ i,i≠4→i≠200→i≠1115→i≠1116→ rd N i=rd M i
structure Ready (n:Nat) (M:Mem):Prop where
  valid:Inv M
  size:1116 < M.size
  index:rd M 1115=toWord n
  one:rd M 1101=1
variable {M N:Mem} {n c:Nat} {s:St}
theorem entry (h:Ready n M) (hn:c < 2^64) (hc:rd M 1100=0xffffffffffffffff) :
    let K:=toWord c
    let N:=entryK 200 1100 K M
    rd N 200=K∧Ready n N∧carried M N:=by
  let K:=toWord c
  have he:rd (M.setIfInBounds 200 K) 1100=0xffffffffffffffff :=
    (rd_set_ne (by decide:200≠1100)).trans hc
  have hs:256≤M.size:=h.valid.1
  have hp:rd (M.setIfInBounds 200 K) 200=K:=rd_set_self (by lia)
  refine ⟨?_,⟨Lvm.X.inv_entryK h.valid (by decide),?_,?_,?_⟩,?_⟩
  · change rd (entryK 200 1100 K M) 200=K
    have hl:XOp.ltu.eval 0xffffffffffffffff K=0:=by
      have h':(0xffffffffffffffff:Word).toNat=2^64-1:=by decide
      simp only [XOp.eval,BitVec.lt_def,h',K,toNat_toWord hn]
      split <;> first | rfl | lia
    unfold entryK
    dsimp only
    rw [he,hp,hl,rd_set_self (by simp only [size_set,cTmp];lia)]
    simp [hp,cTmp]
  · rw [size_entryK]; exact h.size
  · rw [entryK_frame _ (by decide) (by decide),h.index]
  · rw [entryK_frame _ (by decide) (by decide),h.one]
  exact fun i hi hi' _ _ => entryK_frame _ hi'.symm hi.symm
theorem skip_ok (I:Array Word) (h:Ready n s.M) :
    Ready n (semXIR I skipBody s).M∧carried s.M (semXIR I skipBody s).M:=by
  refine ⟨⟨inv_sem I (P:=skipBody) (by simp [skipBody,WF,Prim.dst]) h.valid,?_,?_,?_⟩,?_⟩
  · rw [size_sem];exact h.size
  · exact (rd_set_ne (by decide:1116≠1115)).trans h.index
  · exact (rd_set_ne (by decide:1116≠1101)).trans h.one
  exact fun _ _ _ _ ne => rd_set_ne ne.symm
theorem bump_ok (I:Array Word) (h:Ready n s.M) :
    let t:=decS 200 (semXIR I bump s)
    Ready (n+1) t.M∧carried s.M t.M:=by
  have hs:=h.size
  refine ⟨⟨Lvm.X.inv_decS (inv_sem I (P:=bump) (by simp [bump,WF,Prim.dst]) h.valid)
    (by decide),?_,?_,?_⟩,?_⟩
  · simp only [decS,size_set,size_sem]; exact hs
  · rw [rd_decS (by decide)]
    simp only [bump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by lia:1115 < s.M.size),h.index,h.one]
    exact (BitVec.ofNat_add n 1).symm
  · rw [rd_decS (by decide)]
    exact (rd_set_ne (by decide:1115≠1101)).trans h.one
  intro i _ ne hn _
  rw [rd_decS ne.symm]
  exact rd_set_ne hn.symm
end Lvm6.Hybrid.Decoder.Walk.Accum.Control
end SourceFrontCheckLoop
section SourceFrontCheckSearch
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
def Stable (P:Mem→Prop) := ∀ M N,carried M N→P M→P N
structure Condition (P Q:Mem→Prop) (good:Nat→Prop) (j:Nat) (M:Mem):Prop where
  ready:Ready j M
  miss:rd M 1114=0→P M ∧ ∀ i < j,¬good i
  hit:rd M 1114≠0→Q M
variable {P Q:Mem→Prop} {good:Nat→Prop} {j n:Nat} {M N:Mem}
  {s:St} {I:Array Word} {p:XIR}
theorem transfer (hp:Stable P) (hq:Stable Q) (he:carried M N) (hn:Ready j N)
    (h:Condition P Q good j M):Condition P Q good j N:=by
  have h':=he 1114 (by decide) (by decide) (by decide) (by decide)
  refine ⟨hn,?_,?_⟩
  · intro he'
    obtain ⟨h₁,h₂⟩:=h.miss (h'.symm.trans he')
    exact ⟨hp M N he h₁,h₂⟩
  exact fun hn' => hq M N he (h.hit (fun hz => hn' (h'.trans hz)))
def Action (I:Array Word) (p:XIR) (P Q:Mem→Prop) (good:Nat→Prop) (n:Nat) :=
  ∀ j < n,∀ s:St,Ready j s.M→P s.M→ rd s.M 1114=0 →
    let M:=(semXIR I p s).M
    Ready j M∧(rd M 1114=0→P M ∧ ¬good j)∧(rd M 1114≠0→Q M)
theorem next (hp:Stable P) (hq:Stable Q) (ha:Action I p P Q good n)
    (hj:j < n) (h:Condition P Q good j s.M) :
    Condition P Q good (j+1) (decS 200 (semXIR I (body p) s)).M:=by
  rw [body,semXIR_seq,semXIR]
  split
  · rename_i h0
    obtain ⟨hs,hm⟩:=h.miss h0
    obtain ⟨h₁,h₂,h₃⟩:=ha j hj s h.ready hs h0
    obtain ⟨hr,hc⟩:=bump_ok I h₁
    have e:=hc 1114 (by decide) (by decide) (by decide) (by decide)
    refine ⟨hr,?_,fun hn => hq _ _ hc (h₃ (fun hz => hn (e.trans hz)))⟩
    intro hz
    obtain ⟨h',hj'⟩:=h₂ (e.symm.trans hz)
    refine ⟨hp _ _ hc h',?_⟩
    intro i hi
    by_cases he:i=j
    · subst i;exact hj'
    exact hm i (by omega)
  · rename_i h0
    obtain ⟨hs,hc⟩:=skip_ok I h.ready
    obtain ⟨hr,hb⟩:=bump_ok I hs
    have hne:=(hb 1114 (by decide) (by decide) (by decide) (by decide)).trans
      (hc 1114 (by decide) (by decide) (by decide) (by decide))
    exact ⟨hr,fun hz => False.elim (h0 (hne.symm.trans hz)),
      fun _ => hq _ _ hb (hq _ _ hc (h.hit h0))⟩
theorem search (hp:Stable P) (hq:Stable Q) (ha:Action I p P Q good n)
    (h:Ready 0 s.M) (hn:n < 2^64) (hc:rd s.M 1100=0xffffffffffffffff)
    (hz:rd s.M 1114=0) (hs:P s.M) (he : ∃ i < n,good i) :
    Q (semXIR I (run n p) s).M:=by
  obtain ⟨hc',h₁,h₂⟩:=entry h hn hc
  have h₀:Condition P Q good 0 s.M :=
    ⟨h,fun _ => ⟨hs,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,fun h => (h hz).elim⟩
  have hb:=transfer hp hq h₂ h₁ h₀
  have ht:Condition P Q good n (semXIR I (run n p) s).M:=by
    rw [run,semXIR,hc',toNat_toWord hn]
    simpa only [Nat.zero_add] using iterL_ind (f:=semXIR I (body p)) (c:=200) (m:=n)
      (fun i t => Condition P Q good i t.M) (fun _ _ h' h'' => next hp hq ha h' h'')
      n 0 ⟨entryK 200 1100 (toWord n) s.M,s.o⟩ (by omega) hb
  apply ht.hit
  intro hm
  obtain ⟨i,hi,hg⟩:=he
  exact (ht.miss hm).2 i hi hg
end Lvm6.Hybrid.Decoder.Walk.Accum.Control
end SourceFrontCheckSearch
section SourceFrontCheckInitial
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 6000
def source:=2^33 + 2^26
def work:=2^33 + 2^27
def result:=2^33 + 2^19
def corrections:=2^33 + 2^25
def errors:=2^33 + 2^24
def bootstrap (k m:Nat):=XIR.blk [
    .const 1100 0xffffffffffffffff,.const 1101 1,.const 1102 0,
    .const 1103 (toWord (k+32)),.const 1104 32,.const 1105 16,
    .const 1106 (toWord k),.const 1107 (toWord m),.const 1108 (toWord work),
    .const 1109 (toWord (work+k*(k+32))),.const 1110 (toWord source),
    .const 1111 (toWord result),.const 1112 (toWord corrections),.const 1113 (toWord errors),
    .const 1114 0,.const 1115 0]
theorem bootstrap_middle:Middle.z0.ir=bootstrap 4096 5184:=rfl
theorem bootstrap_last:Last.z0.ir=bootstrap 256 352:=rfl
structure Constants (k m:Nat) (M:Mem):Prop where
  max:rd M 1100=0xffffffffffffffff
  zero:rd M 1102=0
  width:rd M 1103=toWord (k+32)
  step:rd M 1104=32
  half:rd M 1105=16
  dim:rd M 1106=toWord k
  height:rd M 1107=toWord m
  buf:rd M 1108=toWord work
  low:rd M 1109=toWord (work+k*(k+32))
  src:rd M 1110=toWord source
  dest:rd M 1111=toWord result
  vals:rd M 1112=toWord corrections
  err:rd M 1113=toWord errors
variable {s:St} {k m:Nat}
theorem initialized (I:Array Word) (k m:Nat) (hM:Inv s.M) (hs:1116 < s.M.size) :
    let M:=(semXIR I (bootstrap k m) s).M
    Ready 0 M∧Constants k m M∧rd M 1114=0 ∧
      M.size=s.M.size ∧ ∀ i,(i < 1100∨1115 < i)→ rd M i=rd s.M i:=by
  have h:=size_sem I (bootstrap k m) s
  refine ⟨⟨inv_sem I (P:=bootstrap k m) (by simp [bootstrap,WF,Prim.dst]) hM,
    by rw [h]; exact hs,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,h,?_⟩
  case refine_17 =>
    intro i hi
    simp only [bootstrap,semXIR]
    apply rd_runPrims_of_not_writes
    simp [Prim.dst]; omega
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]); omega))
      only [bootstrap,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  rfl
theorem keep_constants (k m:Nat):Stable (Constants k m):=by
  intro M N hc h
  cases h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hc _ (by decide) (by decide) (by decide) (by decide)]; assumption
end Lvm6.Hybrid.Decoder.Walk.Accum.Control
end SourceFrontCheckInitial
section SourceFrontCheckRepeat
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 5500
variable {s:St} {M:Mem} {I:Array Word} {c k d n:Nat}
theorem entry_count (h:Inv M) (hc:4 < c) (hd:d≠c) (hc':c < 256)
    (hk:k < 2^64) (hn:k≤(rd M d).toNat) :
    rd (entryK c d (toWord k) M) c=toWord k:=by
  have hs:256≤M.size:=h.1
  have he:rd (M.setIfInBounds c (toWord k)) d=rd M d:=rd_set_ne hd.symm
  have hp:rd (M.setIfInBounds c (toWord k)) c=toWord k:=rd_set_self (by lia)
  have hl:XOp.ltu.eval (rd M d) (toWord k)=0:=by
    simp only [XOp.eval,BitVec.lt_def,toNat_toWord hk]
    split <;> first | rfl | lia
  unfold entryK
  dsimp only
  rw [he,hp,hl,rd_set_self (by simp only [size_set,cTmp];lia)]
  rw [ite_eq_left rfl,rd_set_ne (by unfold cTmp;lia:cTmp≠c),hp]
theorem run_full (I:Array Word) (b:XIR) (P:Nat→St→Prop)
    (hM:Inv s.M) (hc:4 < c) (hd:d≠c) (hc':c < 256)
    (hk:k < 2^64) (hn:k≤(rd s.M d).toNat)
    (h₀:P 0 ⟨entryK c d (toWord k) s.M,s.o⟩)
    (hstep : ∀ j t,j < k→P j t→P (j+1) (decS c (semXIR I b t))) :
    P k (semXIR I (.loopK c d (toWord k) b) s):=by
  rw [semXIR,entry_count hM hc hd hc' hk hn,toNat_toWord hk]
  simpa only [Nat.zero_add] using iterL_ind P hstep k 0 _ (by lia) h₀
theorem run_prefix (I:Array Word) (b:XIR) (P:Nat→St→Prop)
    (hM:Inv s.M) (hc:4 < c) (hd:d≠c) (hc':c < 256)
    (hk:k < 2^64) (he': cTmp≠d) (hn:rd s.M d=toWord n) (hn':n≤k)
    (h₀:P 0 ⟨entryK c d (toWord k) s.M,s.o⟩)
    (hstep : ∀ j t,j < n→P j t→P (j+1) (decS c (semXIR I b t))) :
    P n (semXIR I (.loopK c d (toWord k) b) s):=by
  have hs:256≤s.M.size:=hM.1
  have hlt:n < 2^64:=by lia
  have he:rd (entryK c d (toWord k) s.M) c=toWord n:=by
    by_cases h:n=k
    · subst n
      apply entry_count hM hc hd hc' hk
      rw [hn,toNat_toWord hk]
    have hp:=rd_set_self (M:=s.M) (v:=toWord k) (j:=c) (by lia)
    have hl:XOp.ltu.eval (toWord n) (toWord k)=1:=by
      simp only [XOp.eval,BitVec.lt_def,toNat_toWord hk,toNat_toWord hlt]
      split <;> first | rfl | lia
    unfold entryK
    dsimp only
    rw [rd_set_ne hd.symm,hp,hn,hl,rd_set_self (by simp only [size_set,cTmp];lia)]
    simp [show c < s.M.size by lia,
      he',hd.symm,hn,XOp.eval]
  rw [semXIR,he,toNat_toWord hlt]
  simpa only [Nat.zero_add] using iterL_ind P hstep n 0 _ (by lia) h₀
end Lvm6.Hybrid.Decoder.Walk.Accum.Control
end SourceFrontCheckRepeat
end

-- PackedMidRows.lean
section
section SourceFrontCheckScan
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder.Walk.Dense
set_option maxHeartbeats 480000
set_option maxRecDepth 5500
variable {s:St} {x d n p:Nat}
theorem cellIn_run (I:Array Word) (hM:Inv s.M) (hd:28≤d) (hs:d < s.M.size)
    (hp:rd s.M 27=toWord x) (ha:x < 2^64) :
    let t:=semXIR I (cellIn d) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M d=rd s.M x∧rd t.M 27=toWord (x+1) ∧
    ∀ i,i≠d→i≠27→ rd t.M i=rd s.M i:=by
  have hk:256≤s.M.size:=hM.1
  have h1:rd s.M cOne=1:=hM.2 _ (by decide)
  refine ⟨inv_sem I (P:=cellIn d) (by simp [cellIn,WF,Prim.dst]; lia) hM,size_sem I _ s,?_⟩
  simp only [cellIn,semXIR_seq,semXIR,runPrims_cons,runPrims_nil,Prim.run]
  constructor
  · rw [rd_set_ne (by lia:27≠d),rd_set_self hs,hp,toNat_toWord ha]
  constructor
  · rw [rd_set_self (by rw [size_set];lia),rd_set_ne (by lia:d≠27),
      rd_set_ne (by unfold cOne;lia:d≠cOne),hp,h1]
    exact (BitVec.ofNat_add x 1).symm
  intro i hi hi'
  rw [rd_set_ne hi'.symm,rd_set_ne hi.symm]
def scan (d n:Nat):=serial (fun j => cellIn (d+j)) n
theorem scan_run (I:Array Word) (hM:Inv s.M) (hd:28≤d) (hs:d+n≤s.M.size)
    (hp:rd s.M 27=toWord x) (ha:x+n≤2^64) (hsep:d+n≤x) :
    let t:=semXIR I (scan d n) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 27=toWord (x+n) ∧
    (∀ j,j < n→ rd t.M (d+j)=rd s.M (x+j)) ∧
    ∀ i,(i < d∨d+n≤ i)→i≠27→ rd t.M i=rd s.M i:=by
  induction n with
  | zero =>
    simp only [scan,serial,semXIR,runPrims_nil,Nat.add_zero]
    exact ⟨hM,trivial,hp,fun j hj => False.elim (Nat.not_lt_zero j hj),fun _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨hi,hsz,hx,he,hf⟩:=ih (by lia) (by lia) (by lia)
    obtain ⟨hv,ht,hh,hr,hm⟩:=cellIn_run I (d:=d+n) hi (by lia) (by lia) hx (by lia)
    rw [show scan d (n+1) = .seq (scan d n) (cellIn (d+n)) by rfl,semXIR_seq]
    refine ⟨hv,ht.trans hsz,hr,?_,?_⟩
    · intro j hj
      by_cases hj':j=n
      · subst j
        exact hh.trans (hf _ (by lia) (by lia))
      exact (hm _ (by lia) (by lia)).trans (he _ (by lia))
    intro i h hp'
    exact (hm _ (by lia) hp').trans (hf _ (by lia) hp')
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckScan
section SourceFrontCheckRow
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder.Walk.Dense
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
variable {s:St} {x d n p q stride:Nat}
def start (p:Nat):=XIR.blk [.op .or 27 p p]
def advance (p q:Nat):=XIR.blk [.op .add p p q]
theorem start_run (I:Array Word) (hM:Inv s.M) (hp:rd s.M p=toWord x) :
    let t:=semXIR I (start p) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 27=toWord x ∧
    ∀ i,i≠27→ rd t.M i=rd s.M i:=by
  have hs:256≤s.M.size:=hM.1
  refine ⟨inv_sem I (P:=start p) (by simp [start,WF,Prim.dst]) hM,size_sem I _ s,?_,?_⟩
  · simp [start,semXIR,runPrims,Prim.run,XOp.eval,hp,show 27 < s.M.size by lia]
  intro i hi
  exact rd_set_ne hi.symm
theorem advance_run (I:Array Word) (hM:Inv s.M) (hp:rd s.M p=toWord x)
    (hq:rd s.M q=toWord stride) (h:4≤p) (h':p < 256) :
    let t:=semXIR I (advance p q) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M p=toWord (x+stride) ∧
    ∀ i,i≠p→ rd t.M i=rd s.M i:=by
  have hs:256≤s.M.size:=hM.1
  refine ⟨inv_sem I (P:=advance p q) (by simp [advance,WF,Prim.dst,h]) hM,size_sem I _ s,?_,?_⟩
  · simp only [advance,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by lia:p < s.M.size),hp,hq]
    exact (BitVec.ofNat_add x stride).symm
  intro i hi
  exact rd_set_ne hi.symm
attribute [local irreducible] semXIR
theorem rowIn_run (I:Array Word) (hM:Inv s.M) (hd:28≤d) (hs:d+n≤s.M.size)
    (hp:rd s.M p=toWord x) (hq:rd s.M q=toWord stride) (ha:x+n≤2^64)
    (hsep:d+n≤x) (h₁:4≤p) (h₂:p < 27) (h₃:q < 27) :
    let t:=semXIR I (rowIn p q d n) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M p=toWord (x+stride) ∧
    (∀ j,j < n→ rd t.M (d+j)=rd s.M (x+j)) ∧
    ∀ i,(i < d∨d+n≤ i)→i≠p→i≠27→ rd t.M i=rd s.M i:=by
  obtain ⟨hv,hz,hr,hf⟩:=start_run I hM hp
  obtain ⟨hv',hz',_,hh,hf'⟩:=scan_run I hv hd (hs.trans hz.symm.le) hr ha hsep
  have he:=((hf' p (by lia) (by lia)).trans (hf p (by lia))).trans hp
  have he':=((hf' q (by lia) (by lia)).trans (hf q (by lia))).trans hq
  obtain ⟨ha',hz'',hres,hf''⟩:=advance_run I hv' he he' h₁ (by lia)
  rw [show rowIn p q d n = .seq (start p) (.seq (scan d n) (advance p q)) by rfl,
    semXIR_seq,semXIR_seq]
  refine ⟨ha',hz''.trans (hz'.trans hz),hres,?_,?_⟩
  · exact fun j hj => (hf'' _ (by lia)).trans ((hh j hj).trans (hf _ (by lia)))
  exact fun i hi hi' hi'' => (hf'' i hi').trans ((hf' i hi hi'').trans (hf i hi''))
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckRow
section SourceFrontCheckCell
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
variable {s:St} {x n j:Nat}
theorem dot_keep (I:Array Word) (s:St) (j i:Nat) (h:9≤ i) :
    rd (semXIR I (dotX xreg (yreg j) 32) s).M i=rd s.M i:=by
  simp only [dotX,semXIR]
  apply rd_runPrims_of_not_writes
  intro u hu
  simp only [List.mem_cons,List.mem_append] at hu
  rcases hu with rfl|ht|hr
  · simp [Prim.dst]; lia
  · have:=terms_write _ ht; lia
  · simp only [reduce,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp [Prim.dst] <;> omega
attribute [local irreducible] semXIR
def value (s:St) (j:Nat) :=
  ∑ i∈Finset.range 32,scalar (rd s.M (xreg i)) * scalar (rd s.M (yreg j i))
theorem cellOut_run (I:Array Word) (j:Nat) (hM:Inv s.M)
    (hs:x < s.M.size) (hp:rd s.M 27=toWord x)
    (ha:x < 2^64) (hsep:1024≤x) :
    let t:=semXIR I (cellOut j) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 27=toWord (x+1) ∧
    scalar (rd t.M x)=scalar (rd s.M x) + value s j ∧
    ∀ i,9≤ i→i≠27→i≠x→ rd t.M i=rd s.M i:=by
  obtain ⟨ha',hf,hv⟩:=Lvm.X.load_sem I s hM (d:=5) (by decide) (by decide) hp ha
  have hz:=size_sem I (.load 5 27) s
  have hv':=inv_sem I (dot_kernel j).wf hv
  have hz':=size_sem I (dotX xreg (yreg j) 32) (semXIR I (.load 5 27) s)
  have hd:=dotX_spec (a:=xreg) (b:=yreg j) (n:=32) I hv
    (by intros;unfold xreg;lia) (by intros;unfold yreg;lia)
  have hk:=(dot_keep I (semXIR I (.load 5 27) s) j 27 (by decide)).trans
    ((hf _ (by decide)).trans hp)
  obtain ⟨hstored,hf',hv''⟩:=Lvm.X.store_sem I _ hv' (v:=5)
    (by decide) (by decide) hk (by unfold regs;lia) ha (by lia)
  have hz'':=size_sem I (.store 27 5)
    (semXIR I (dotX xreg (yreg j) 32) (semXIR I (.load 5 27) s))
  have hptr:=(hf' 27 (by lia) (by decide)).trans hk
  obtain ⟨hvalid,hz''',hptr',hframe⟩ :=
    advance_run I hv'' hptr (q:=cOne) (stride:=1) (hv''.2 _ (by decide)) (by decide) (by decide)
  unfold advance at hframe
  rw [cellOut,semXIR_seq,semXIR_seq,semXIR_seq]
  refine ⟨hvalid,hz'''.trans (hz''.trans (hz'.trans hz)),hptr',?_,?_⟩
  · rw [hframe _ (by lia),hstored,hd,ha']
    unfold value
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hf _ (by unfold xreg;lia),hf _ (by unfold yreg;lia)]
  intro i hi hi' hi''
  exact (hframe i hi').trans ((hf' i hi'' (by unfold cTmp;lia)).trans
    ((dot_keep I _ j i hi).trans (hf i (by lia))))
end
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckCell
section SourceFrontCheckLine
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
variable {s:St} {x n j:Nat}
attribute [local irreducible] semXIR
theorem line_run (I:Array Word) (hM:Inv s.M) (hn:n≤16)
    (hs:x+n≤s.M.size) (hp:rd s.M 27=toWord x)
    (ha:x+n≤2^64) (hsep:1024≤x) :
    let t:=semXIR I (serial cellOut n) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 27=toWord (x+n) ∧
    (∀ j < n,scalar (rd t.M (x+j))=scalar (rd s.M (x+j)) + value s j) ∧
    ∀ i,9≤ i→i≠27→(i < x∨x+n≤ i)→ rd t.M i=rd s.M i:=by
  induction n with
  | zero =>
    simp only [serial,semXIR,runPrims_nil,Nat.add_zero]
    exact ⟨hM,trivial,hp,fun j hj => False.elim (Nat.not_lt_zero j hj),fun _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨hi,hz,hr,he,hf⟩:=ih (by lia) (by lia) (by lia)
    obtain ⟨hi',hz',hr',he',hf'⟩:=cellOut_run I n hi (by lia) hr (by lia) (by lia)
    rw [serial,semXIR_seq]
    refine ⟨hi',hz'.trans hz,hr',?_,?_⟩
    · intro j hj
      by_cases hj':j=n
      · subst j
        rw [he',hf _ (by lia) (by lia) (by lia)]
        apply congrArg (_ + ·)
        unfold value
        apply Finset.sum_congr rfl
        intro i h
        have h₁:=Finset.mem_range.mp h
        rw [hf (xreg i) (by unfold xreg;lia) (by unfold xreg;lia) (by unfold xreg;lia),
          hf (yreg n i) (by unfold yreg;lia) (by unfold yreg;lia) (by unfold yreg;lia)]
      rw [hf' _ (by lia) (by lia) (by lia),he _ (by lia)]
    exact fun i h h' h'' => (hf' i h h' (by lia)).trans (hf i h h' (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckLine
section SourceFrontCheckStripe
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
variable {s:St} {x y r q:Nat}
def residual (M:Mem) (x y j:Nat) :=
  scalar (rd M (y+j)) + ∑ i∈Finset.range 32,scalar (rd M (x+i))*scalar (rd M (yreg j i))
attribute [local irreducible] semXIR
theorem rowOut_run (I:Array Word) (hM:Inv s.M)
    (hs:y+16≤s.M.size) (ha:rd s.M 20=toWord x) (hc:rd s.M 22=toWord y)
    (hr:rd s.M 23=toWord r) (hq:rd s.M 25=toWord q)
    (hx:x+32≤2^64) (hy:y+16≤2^64) (h₁:1024≤x) (h₂:1024≤y) :
    let t:=semXIR I rowOut s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 20=toWord (x+r)∧rd t.M 22=toWord (y+q) ∧
    (∀ j < 16,scalar (rd t.M (y+j))=residual s.M x y j) ∧
    ∀ i,9≤ i→i≠20→i≠22→i≠27→(i < 64∨96≤ i) →
      (i < y∨y+16≤ i)→ rd t.M i=rd s.M i:=by
  obtain ⟨hv₁,hz₁,ha',hw₁,hf₁⟩ :=
    rowIn_run I (d:=64) (n:=32) hM (by decide) (by lia) ha hr hx
      (by lia) (by decide) (by decide) (by decide)
  have h₂₂:=(hf₁ 22 (by decide) (by decide) (by decide)).trans hc
  obtain ⟨hv₂,hz₂,hp,hf₂⟩:=start_run I hv₁ h₂₂
  obtain ⟨hv₃,hz₃,_,hw₃,hf₃⟩ :=
    line_run I hv₂ (n:=16) le_rfl (by lia) hp hy h₂
  have h₂₂':=(hf₃ 22 (by decide) (by decide) (by lia)).trans
    ((hf₂ 22 (by decide)).trans h₂₂)
  have h₂₅:=(hf₃ 25 (by decide) (by decide) (by lia)).trans
    ((hf₂ 25 (by decide)).trans ((hf₁ 25 (by decide) (by decide) (by decide)).trans hq))
  obtain ⟨hv₄,hz₄,hw₄,hf₄⟩:=advance_run I hv₃ h₂₂' h₂₅ (by decide) (by decide)
  rw [show rowOut = .seq (rowIn 20 23 64 32) (.seq (start 22)
      (.seq (serial cellOut 16) (advance 22 25))) by rfl,semXIR_seq,semXIR_seq,semXIR_seq]
  refine ⟨hv₄,hz₄.trans (hz₃.trans (hz₂.trans hz₁)),?_,hw₄,?_,?_⟩
  · exact (hf₄ 20 (by decide)).trans ((hf₃ 20 (by decide) (by decide) (by lia)).trans
      ((hf₂ 20 (by decide)).trans ha'))
  · intro j hj
    rw [hf₄ _ (by lia),hw₃ _ hj,hf₂ _ (by lia),hf₁ _ (by lia) (by lia) (by lia)]
    unfold value residual
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i hi
    have he:=Finset.mem_range.mp hi
    rw [hf₂ (xreg i) (by unfold xreg;lia),hf₂ (yreg j i) (by unfold yreg;lia),
      hf₁ (yreg j i) (by unfold yreg;lia) (by unfold yreg;lia) (by unfold yreg;lia)]
    rw [xreg,hw₁ i he]
  intro i hi h20 h22 h27 hreg hmem
  exact (hf₄ i h22).trans ((hf₃ i hi h27 hmem).trans ((hf₂ i h27).trans (hf₁ i hreg h20 h27)))
end
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckStripe
section SourceFrontCheckRight
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder.Walk.Dense
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
variable {s:St} {x n stride:Nat}
def rowsIn (n:Nat):=serial (fun i => rowIn 21 24 (yreg 0 i) 16) n
theorem rowsIn_run (I:Array Word) (hM:Inv s.M)
    (hs:1024≤s.M.size) (hn:n≤32)
    (hp:rd s.M 21=toWord x) (hq:rd s.M 24=toWord stride)
    (ha:x+32*stride+16≤2^64) (hsep:1024≤x) :
    let t:=semXIR I (rowsIn n) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 21=toWord (x+n*stride) ∧
    (∀ j < n,∀ l < 16,rd t.M (yreg l j)=rd s.M (x+j*stride+l)) ∧
    ∀ i,(i < 512∨512+16*n≤ i)→i≠21→i≠27→ rd t.M i=rd s.M i:=by
  induction n with
  | zero =>
    simp only [rowsIn,serial,semXIR,runPrims_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨hM,trivial,hp,fun j hj => False.elim (Nat.not_lt_zero j hj),fun _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨hi,hz,hr,he,hf⟩:=ih (by lia)
    have hq':=(hf 24 (by lia) (by decide) (by decide)).trans hq
    have hd:=Nat.mul_le_mul_right stride (show n≤32 by lia)
    obtain ⟨hi',hz',hr',he',hf'⟩ :=
      rowIn_run I (d:=yreg 0 n) (n:=16) hi (by unfold yreg;lia)
        (by unfold yreg;lia) hr hq' (by lia) (by unfold yreg;lia)
        (by decide) (by decide) (by decide)
    rw [show rowsIn (n+1) = .seq (rowsIn n) (rowIn 21 24 (yreg 0 n) 16) by rfl,semXIR_seq]
    refine ⟨hi',hz'.trans hz,?_,?_,?_⟩
    · rw [hr',Nat.succ_mul,Nat.add_assoc]
    · intro j hj l hl
      by_cases hj':j=n
      · subst j
        exact (he' l hl).trans (hf _ (by lia) (by lia) (by lia))
      exact (hf' _ (by unfold yreg;lia) (by unfold yreg;lia)
        (by unfold yreg;lia)).trans (he j (by lia) l hl)
    exact fun i h h' h'' => (hf' _ (by unfold yreg;lia) h' h'').trans
      (hf i (by lia) h' h'')
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckRight
section SourceFrontCheckPanel
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
structure Desc where
  x:Nat
  b:Nat
  y:Nat
  r:Nat
  s:Nat
  q:Nat
namespace Desc
variable {D:Desc} {M N:Mem} {n:Nat}
def addrX (D:Desc) (i j:Nat):=D.x+i*D.r+j
def addrY (D:Desc) (i j:Nat):=D.y+i*D.q+j
def addrB (D:Desc) (i j:Nat):=D.b+i*D.s+j
def target (D:Desc) (M:Mem) (i j:Nat) :=
  scalar (rd M (D.addrY i j)) + ∑ h∈Finset.range 32,
    scalar (rd M (D.addrX i h)) * scalar (rd M (D.addrB h j))
structure Safe (D:Desc) (M:Mem):Prop where
  xlow:1024≤D.x
  blow:1024≤D.b
  ylow:1024≤D.y
  xhigh:D.x+16*D.r+32≤2^64
  bhigh:D.b+32*D.s+16≤2^64
  yhigh:D.y+16*D.q+16≤2^64
  fits:D.y+16*D.q+16≤M.size
  sep : ∀ i < 16,∀ j < 32,∀ l < 16,∀ k < 16,D.addrX i j≠D.addrY l k
  stride:16≤D.q
structure Start (D:Desc) (M:Mem):Prop where
  valid:Inv M
  x:rd M 20=toWord D.x
  b:rd M 21=toWord D.b
  y:rd M 22=toWord D.y
  r:rd M 23=toWord D.r
  s:rd M 24=toWord D.s
  q:rd M 25=toWord D.q
  count:rd M 26=toWord 16
def outside (i:Nat):Prop :=
  9≤ i∧i≠20∧i≠21∧i≠22∧i≠27 ∧
  (i < 64∨96≤ i)∧i≠199∧(i < 512∨1024≤ i)
def untouched (D:Desc) (n i:Nat):Prop := ∀ l < n,∀ k < 16,i≠D.addrY l k
structure State (D:Desc) (M:Mem) (n:Nat) (N:Mem):Prop where
  valid:Inv N
  size:N.size=M.size
  x:rd N 20=toWord (D.x+n*D.r)
  y:rd N 22=toWord (D.y+n*D.q)
  r:rd N 23=toWord D.r
  q:rd N 25=toWord D.q
  right : ∀ h < 32,∀ k < 16,rd N (yreg k h)=rd M (D.addrB h k)
  left : ∀ i < 16,∀ j < 32,rd N (D.addrX i j)=rd M (D.addrX i j)
  fresh : ∀ i,n≤ i→i < 16 → ∀ j < 16,rd N (D.addrY i j)=rd M (D.addrY i j)
  done : ∀ i < n,∀ j < 16,scalar (rd N (D.addrY i j))=D.target M i j
  keep : ∀ i,outside i→D.untouched n i→ rd N i=rd M i
variable {P:St}
theorem addr_lt (h:D.Safe M) {a b k:Nat} (ha:a < b) (hk:k < 16) :
    D.addrY a k < D.y+b*D.q:=by
  have hb:=Nat.mul_le_mul_right D.q ha
  rw [Nat.succ_mul] at hb
  unfold addrY
  have:=h.stride
  omega
theorem addr_avoid {i:Nat} (h : ∀ k < 16,i≠D.addrY n k) :
    i < D.y+n*D.q∨D.y+n*D.q+16≤ i:=by
  by_contra! he
  exact h (i-(D.y+n*D.q)) (by omega) (by unfold addrY;omega)
theorem row_value (h:D.State M n N) (hn:n < 16) {j:Nat} (hj:j < 16) :
    residual N (D.x+n*D.r) (D.y+n*D.q) j=D.target M n j:=by
  unfold residual target
  rw [show D.y+n*D.q+j=D.addrY n j by rfl,h.fresh n le_rfl hn j hj]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro k hk
  have hk':=Finset.mem_range.mp hk
  rw [show D.x+n*D.r+k=D.addrX n k by rfl,h.left n hn k hk',h.right k hk' j hj]
end Desc
end
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckPanel
section SourceFrontCheckPanelStep
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Desc
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option maxHeartbeats 630000
set_option maxRecDepth 6000
variable {D:Desc} {M:Mem} {n:Nat} {P:St}
attribute [local irreducible] semXIR
theorem step (I:Array Word) (h:D.Safe M) (hn:n < 16)
    (hs:D.State M n P.M) :
    D.State M (n+1) (decS 199 (semXIR I rowOut P)).M:=by
  have h₁:=h.xlow
  have h₂:=h.ylow
  have h₃:=h.xhigh
  have h₄:=h.yhigh
  have h₅:=h.fits
  have h₆:=hs.size
  have h₇:=Nat.mul_le_mul_right D.r hn.le
  have h₈:=Nat.mul_le_mul_right D.q hn.le
  obtain ⟨hv,hz,hx,hy,hw,hf⟩:=rowOut_run I hs.valid (by lia) hs.x hs.y hs.r hs.q
    (by lia) (by lia) (by lia) (by lia)
  have frame (i:Nat) (hl:1024≤ i) (he : ∀ j < 16,i≠D.addrY n j) :
      rd (decS 199 (semXIR I rowOut P)).M i=rd P.M i:=by
    rw [rd_decS (by lia)]
    exact hf i (by lia) (by lia) (by lia) (by lia) (by lia) (addr_avoid he)
  refine ⟨inv_decS hv (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [decS,size_set,hz,hs.size]
  · rw [rd_decS (by decide),hx,Nat.succ_mul,Nat.add_assoc]
  · rw [rd_decS (by decide),hy,Nat.succ_mul,Nat.add_assoc]
  · rw [rd_decS (by decide),hf _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by lia),hs.r]
  · rw [rd_decS (by decide),hf _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by lia),hs.q]
  · intro i hi j hj
    have hl:512≤yreg j i∧yreg j i < 1024:=by unfold yreg;lia
    rw [rd_decS (by lia),hf _ (by lia) (by lia) (by lia) (by lia) (by lia)
      (by lia),hs.right i hi j hj]
  · intro i hi j hj
    rw [frame _ (by unfold addrX;lia) (h.sep i hi j hj n hn),hs.left i hi j hj]
  · intro i hni hi j hj
    have hlt : ∀ k < 16,D.addrY i j≠D.addrY n k:=by
      intro k hk
      have:=addr_lt h hni hk
      unfold addrY at *
      lia
    rw [frame _ (by unfold addrY;lia) hlt,hs.fresh i (by lia) hi j hj]
  · intro i hi j hj
    by_cases he:i=n
    · subst i
      rw [rd_decS (by unfold addrY;lia)]
      exact (hw j hj).trans (row_value hs hn hj)
    have hlt : ∀ k < 16,D.addrY i j≠D.addrY n k:=by
      intro k _
      have:=addr_lt h (show i < n by lia) hj
      unfold addrY at *
      lia
    rw [frame _ (by unfold addrY;lia) hlt,hs.done i (by lia) j hj]
  intro i hi he
  rw [rd_decS hi.2.2.2.2.2.2.1.symm,
    hf i hi.1 hi.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1
      (addr_avoid (he n (by lia))),
    hs.keep i hi (fun l hl => he l (by lia))]
end
end Lvm6.Hybrid.Decoder.Walk.Accum.Desc
end SourceFrontCheckPanelStep
section SourceFrontCheckPanelRun
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Desc
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option maxHeartbeats 540000
set_option maxRecDepth 7000
variable {D:Desc} {P:St}
attribute [local irreducible] semXIR
theorem preload (I:Array Word) (h:D.Safe P.M) (h₀:D.Start P.M) :
    let M:=(semXIR I right P).M
    Inv M∧rd M 26=toWord 16∧D.State P.M 0 (entryK 199 26 (toWord 16) M):=by
  have hk:=h.ylow
  have hs:=h.fits
  obtain ⟨hv,hz,_,hr,hf⟩:=rowsIn_run I h₀.valid (by lia) (n:=32) le_rfl h₀.b h₀.s h.bhigh h.blow
  change Inv (semXIR I (rowsIn 32) P).M∧rd (semXIR I (rowsIn 32) P).M 26=_ ∧
    D.State P.M 0 (entryK 199 26 (toWord 16) (semXIR I (rowsIn 32) P).M)
  have frame (i:Nat) (hi:outside i) :
      rd (entryK 199 26 (toWord 16) (semXIR I (rowsIn 32) P).M) i=rd P.M i:=by
    rcases hi with ⟨h₁,_,h₂,_,h₃,_,h₄,h₅⟩
    rw [entryK_frame _ h₄.symm (by unfold cTmp;lia)]
    exact hf i h₅ h₂ h₃
  refine ⟨hv,(hf 26 (by decide) (by decide) (by decide)).trans h₀.count,
    Lvm.X.inv_entryK hv (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i hi _ => frame i hi⟩
  · rw [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide),
      hf _ (by decide) (by decide) (by decide),h₀.x,Nat.zero_mul,Nat.add_zero]
  · rw [entryK_frame _ (by decide) (by decide),
      hf _ (by decide) (by decide) (by decide),h₀.y,Nat.zero_mul,Nat.add_zero]
  · rw [frame _ (by simp [outside]),h₀.r]
  · rw [frame _ (by simp [outside]),h₀.q]
  · intro i hi j hj
    rw [entryK_frame _ (by unfold yreg;lia) (by unfold yreg cTmp;lia)]
    exact hr i hi j hj
  · intro i _ j _
    have:=h.xlow
    exact frame _ (by unfold outside addrX;lia)
  · intro i _ _ j _
    exact frame _ (by unfold outside addrY;lia)
  intro i hi;lia
theorem panel_run (I:Array Word) (h:D.Safe P.M) (h₀:D.Start P.M) :
    D.State P.M 16 (semXIR I panel P).M:=by
  obtain ⟨hv,hn,hs⟩:=preload I h h₀
  rw [panel,semXIR_seq]
  exact Lvm.X.loopK_run I (c:=199) rowOut (fun n u => D.State P.M n u.M)
    (semXIR I right P) hv (by decide) (by decide) (by decide) hn (by decide) hs
    (fun _ _ hi hstate => step I h hi hstate)
end
end Lvm6.Hybrid.Decoder.Walk.Accum.Desc
end SourceFrontCheckPanelRun
section SourceFrontCheckCopy
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6200
def tick:XIR := .blk [.op .add 1117 1117 1101,.op .add 1118 1118 1101]
def copy:XIR := .seq (.load 1121 1118) (.seq (.store 1117 1121) tick)
def move (n:Nat):XIR := .loopK 201 1100 (toWord n) copy
theorem middle_move:Middle.z23.ir=move 7133184:=rfl
theorem last_copy:Last.z17.ir=copy:=rfl
variable {x y n:Nat} {s:St} {M:Mem}
structure Pointers (x y:Nat) (M:Mem):Prop where
  valid:Inv M
  size:1121 < M.size
  one:rd M 1101=1
  src:rd M 1118=toWord x
  dst:rd M 1117=toWord y
theorem tick_run (I:Array Word) (h:Pointers x y s.M) :
    let N:=(semXIR I tick s).M
    Pointers (x+1) (y+1) N∧N.size=s.M.size ∧
    ∀ i,i≠1117→i≠1118→ rd N i=rd s.M i:=by
  have hs:=h.size
  have hr:=size_sem I tick s
  refine ⟨⟨inv_sem I (P:=tick) (by simp [tick,WF,Prim.dst]) h.valid,by rwa [hr],?_,?_,?_⟩,hr,?_⟩
  · simp only [tick,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    rw [rd_set_ne (by decide:1118≠1101),rd_set_ne (by decide:1117≠1101),h.one]
  · simp only [tick,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    rw [rd_set_self (by rw [size_set];lia),rd_set_ne (by decide:1117≠1118),
      rd_set_ne (by decide:1117≠1101),h.one,h.src]
    exact (BitVec.ofNat_add x 1).symm
  · simp only [tick,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    rw [rd_set_ne (by decide:1118≠1117),rd_set_self (by lia:1117 < s.M.size),h.one,h.dst]
    exact (BitVec.ofNat_add y 1).symm
  intro i h₁ h₂
  simp only [tick,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne h₁.symm,rd_set_ne h₂.symm]
theorem load_run (I:Array Word) (h:Pointers x y s.M) (hx:x < 2^64) :
    let N:=(semXIR I (.load 1121 1118) s).M
    Pointers x y N∧N.size=s.M.size∧rd N 1121=rd s.M x ∧
    ∀ i,i≠1121→ rd N i=rd s.M i:=by
  have hr:=size_sem I (.load 1121 1118) s
  have hs:=h.size
  refine ⟨⟨inv_sem I (P:=.load 1121 1118) (by decide:4≤1121) h.valid,by rwa [hr],
    (rd_set_ne (by decide:1121≠1101)).trans h.one,
    (rd_set_ne (by decide:1121≠1118)).trans h.src,
    (rd_set_ne (by decide:1121≠1117)).trans h.dst⟩,hr,?_,fun _ hi => rd_set_ne hi.symm⟩
  simp only [semXIR,rd_set_self hs,h.src,toNat_toWord hx]
attribute [local irreducible] semXIR
theorem copy_run (I:Array Word) (h:Pointers x y s.M)
    (hx:x < 2^64) (hy:y < 2^64) (hl:1121 < y) (hs:y < s.M.size) :
    let t:=semXIR I copy s
    Pointers (x+1) (y+1) t.M∧t.M.size=s.M.size∧rd t.M y=rd s.M x ∧
    ∀ i,i≠y→i≠4→i≠1117→i≠1118→i≠1121→ rd t.M i=rd s.M i:=by
  obtain ⟨hp,hz,he,hf⟩:=load_run I h hx
  let s':=semXIR I (.load 1121 1118) s
  let t:=semXIR I (.store 1117 1121) s'
  obtain ⟨hv,hf',hinv⟩:=store_sem I s' hp.valid (v:=1121)
    (by decide) (by decide) hp.dst (by unfold regs;lia) hy (by rw [hz];exact hs)
  have hsz:t.M.size=s.M.size:=(size_sem I (.store 1117 1121) s').trans hz
  have h':Pointers x y t.M :=
    ⟨hinv,by rw [hsz];exact h.size,(hf' _ (by lia) (by decide)).trans hp.one,
      (hf' _ (by lia) (by decide)).trans hp.src,(hf' _ (by lia) (by decide)).trans hp.dst⟩
  obtain ⟨hres,hm,hf''⟩:=tick_run I h'
  rw [copy,semXIR_seq,semXIR_seq]
  exact ⟨hres,hm.trans hsz,(hf'' _ (by lia) (by lia)).trans (hv.trans he),
    fun i hi h4 h7 h8 h1 => (hf'' i h7 h8).trans ((hf' i hi h4).trans (hf i h1))⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckCopy
section SourceFrontCheckMove
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 6000
variable {x y n:Nat} {s:St} {M:Mem}
def keep (i:Nat):=i≠4∧i≠201∧i≠1117∧i≠1118∧i≠1121
structure Moved (x y:Nat) (M:Mem) (n:Nat) (t:St):Prop where
  ptr:Pointers (x+n) (y+n) t.M
  size:t.M.size=M.size
  copied : ∀ j < n,rd t.M (y+j)=rd M (x+j)
  frame : ∀ i,keep i→(i < y∨y+n≤ i)→ rd t.M i=rd M i
attribute [local irreducible] semXIR
theorem move_run (I:Array Word) (h:Pointers x y s.M)
    (hx:1121 < x) (hsep:x+n≤y) (hy:y+n≤2^64) (hs:y+n≤s.M.size)
    (hn:rd s.M 1100=0xffffffffffffffff) :
    Moved x y s.M n (semXIR I (move n) s):=by
  have hn':n≤(rd s.M 1100).toNat:=by
    rw [hn,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide]
    lia
  refine run_full I copy (Moved x y s.M) h.valid (by decide) (by decide)
    (by decide) (by lia) hn' ?_ ?_
  · refine ⟨⟨inv_entryK h.valid (by decide),?_,?_,?_,?_⟩,?_,fun _ h => by lia,?_⟩
    · simp only [size_entryK]; exact h.size
    · rw [entryK_frame _ (by decide) (by decide),h.one]
    · rw [entryK_frame _ (by decide) (by decide),h.src,Nat.add_zero]
    · rw [entryK_frame _ (by decide) (by decide),h.dst,Nat.add_zero]
    · rw [size_entryK]
    exact fun _ hk _ => entryK_frame _ hk.2.1.symm hk.1.symm
  intro j t hj ht
  obtain ⟨hp,hz,he,hf⟩:=copy_run I ht.ptr (by lia) (by lia) (by lia)
    (by rw [ht.size];lia)
  refine ⟨⟨inv_decS hp.valid (by decide),?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simp only [decS,size_set]; exact hp.size
  · rw [rd_decS (by decide)]; exact hp.one
  · rw [rd_decS (by decide)]; exact hp.src
  · rw [rd_decS (by decide)]; exact hp.dst
  · simp only [decS,size_set,hz,ht.size]
  · intro i hi
    rw [rd_decS (by lia)]
    by_cases hi':i=j
    · subst i
      exact he.trans (ht.frame _ (by unfold keep;lia) (by lia))
    exact (hf _ (by lia) (by lia) (by lia) (by lia) (by lia)).trans
      (ht.copied _ (by lia))
  intro i hk hi
  rcases hk with ⟨h₁,h₂,h₃,h₄,h₅⟩
  rw [rd_decS h₂.symm,hf _ (by lia) h₁ h₃ h₄ h₅,ht.frame _ ⟨h₁,h₂,h₃,h₄,h₅⟩ (by lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckMove
section SourceFrontCheckSelect
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 6600
variable {i x n:Nat} {M:Mem} {s:St}
def intact (M N:Mem) := ∀ i,(i < 1116∨i > 1120)∨i=1117→ rd N i=rd M i
theorem intact.trans {A B C:Mem} (h:intact A B) (h':intact B C) :
    intact A C:=fun i hi => (h' i hi).trans (h i hi)
def setSrc (x:Nat):=XIR.blk [.const 1118 (toWord x)]
def guarded (i x:Nat):XIR :=
  .seq (.blk [.const 1119 (toWord i),.op .eq 1120 1115 1119])
    (.ite 1120 (setSrc x) skipBody)
theorem setSrc_run (I:Array Word) (x:Nat) (hs:1120 < s.M.size) :
    let M:=(semXIR I (setSrc x) s).M
    M.size=s.M.size∧intact s.M M∧rd M 1118=toWord x:=by
  refine ⟨size_sem I _ s,fun j h => rd_set_ne (by lia:1118≠j),?_⟩
  exact rd_set_self (by lia:1118 < s.M.size)
theorem guarded_run (I:Array Word) (hs:1120 < s.M.size)
    (hp:rd s.M 1115=toWord n) (hi:i < 2^64) (hn:n < 2^64) :
    let M:=(semXIR I (guarded i x) s).M
    M.size=s.M.size∧intact s.M M∧rd M 1118=if n=i then toWord x else rd s.M 1118:=by
  let p:=XIR.blk [.const 1119 (toWord i),.op .eq 1120 1115 1119]
  let t:=semXIR I p s
  have hz:t.M.size=s.M.size:=size_sem I p s
  have hf (j:Nat) (h₁:j≠1119) (h₂:j≠1120):rd t.M j=rd s.M j:=by
    simp only [t,p,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne h₂.symm,rd_set_ne h₁.symm]
  have he:rd t.M 1120=XOp.eq.eval (toWord n) (toWord i):=by
    simp only [t,p,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    rw [rd_set_self (by rw [size_set];lia),rd_set_ne (by decide:1119≠1115),
      rd_set_self (by lia:1119 < s.M.size),hp]
  have hfi:intact s.M t.M:=fun j hj => hf j (by lia) (by lia)
  rw [show guarded i x = .seq p (.ite 1120 (setSrc x) skipBody) by rfl,semXIR_seq]
  have et:semXIR I (.ite 1120 (setSrc x) skipBody) t =
      if rd t.M 1120=0 then semXIR I skipBody t else semXIR I (setSrc x) t:=rfl
  rw [et,he]
  by_cases hn':n=i
  · subst n
    have h':XOp.eq.eval (toWord i) (toWord i)≠0:=by simp [XOp.eval]
    simp only [ite_eq_right h',ite_true]
    obtain ⟨hm,hk,hv⟩:=setSrc_run I x (s:=t) (by lia)
    exact ⟨hm.trans hz,hfi.trans hk,hv⟩
  have hne:toWord n≠toWord i:=fun h => hn' (by simpa [toNat_toWord hn,toNat_toWord hi] using congrArg BitVec.toNat h)
  have h':XOp.eq.eval (toWord n) (toWord i)=0:=by simp [XOp.eval,hne]
  simp only [h',ite_true,ite_eq_right hn']
  refine ⟨(size_sem I _ t).trans hz,hfi.trans ?_,?_⟩
  · intro j hj; exact rd_set_ne (by lia:1116≠j)
  exact (rd_set_ne (by decide:1116≠1118)).trans (hf _ (by decide) (by decide))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckSelect
section SourceFrontCheckRoutesMem
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6200
def route (a:Nat→Nat):Nat→XIR
  | 0 => setSrc (a 0)
  | k+1 => .seq (route a k) (guarded (k+1) (a (k+1)))
variable {k n:Nat} {s:St}
attribute [local irreducible] semXIR
theorem routing (I:Array Word) (a:Nat→Nat) (hs:1120 < s.M.size)
    (hp:rd s.M 1115=toWord n) (hk:k < 2^64) (hn:n < 2^64) :
    let M:=(semXIR I (route a k) s).M
    M.size=s.M.size∧intact s.M M∧rd M 1118=toWord (a (if n≤k then n else 0)):=by
  induction k with
  | zero =>
    rw [route]
    have he:(if n≤0 then n else 0)=0:=by split <;> lia
    rw [he]
    exact setSrc_run I _ hs
  | succ k ih =>
    obtain ⟨hz,hf,he⟩:=ih (by lia)
    obtain ⟨hz',hf',he'⟩:=guarded_run I (i:=k+1) (x:=a (k+1))
      (by rw [hz]; exact hs) ((hf 1115 (by lia)).trans hp) hk hn
    rw [route,semXIR_seq]
    refine ⟨hz'.trans hz,hf.trans hf',?_⟩
    rw [he',he]
    by_cases h:n=k+1
    · subst n;simp
    simp only [ite_eq_right h,show (n≤k+1)↔(n≤k) by lia]
def midAddr (g:Nat):=source + 7133184*g
def lastAddr (g:Nat):=source + 100224*g
def groupA:Nat→Nat
  | 0 => 0
  | 1 => 4
  | _ => 3
def groupB:Nat→Nat
  | 0 => 1
  | 1 | 2 => 5
  | _ => 4
def groupC:Nat→Nat
  | 0 => 2
  | 4 => 5
  | _ => 6
def choose (a:Nat→Nat) (n m:Nat):=XIR.seq (route a n) (move m)
def startMove:XIR := .blk [.op .or 1117 1108 1108]
theorem middle_shape (I:Array Word) (s:St) :
    semXIR I Middle.z53.ir s =
    semXIR I (.seq startMove (.seq (choose (midAddr ∘ groupA) 4 7133184)
      (.seq (choose (midAddr ∘ groupB) 4 7133184) (choose (midAddr ∘ groupC) 4 7133184)))) s:=by
  simp only [Middle.z53,Middle.z52,Middle.z51,Middle.z50,Middle.z49,Middle.z46,
    Middle.z45,Middle.z39,Middle.z38,Middle.z37,Middle.z34,Middle.z33,
    Middle.z27,Middle.z26,Middle.z25,Middle.z24,Middle.z13,Middle.z12,
    choose,route,Op.ir,semXIR_seq]
  rfl
theorem last_shape (I:Array Word) (s:St) :
    semXIR I Last.z20.ir s=semXIR I (choose lastAddr 2 100224) s:=by
  simp only [Last.z20,Last.z19,Last.z8,choose,route,Op.ir,semXIR_seq]
  rfl
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckRoutesMem
section SourceFrontCheckLoadWindow
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6800
def frozen (i:Nat):=i≠4∧i≠201∧(i < 1116∨1121 < i)
structure Before (n dst:Nat) (M:Mem):Prop where
  ready:Ready n M
  size:1121 < M.size
  dst_eq:rd M 1117=toWord dst
  max:rd M 1100=0xffffffffffffffff
structure After (n k src dst:Nat) (M N:Mem):Prop where
  post:Before n (dst+k) N
  size:N.size=M.size
  copy : ∀ j < k,rd N (dst+j)=rd M (src+j)
  frame : ∀ i,frozen i→(i < dst∨dst+k≤ i)→ rd N i=rd M i
variable {s:St} {M N:Mem} {n k j dst:Nat}
attribute [local irreducible] semXIR
theorem choose_run (I:Array Word) (a:Nat→Nat) (hs:Before n dst s.M)
    (hn:n≤j) (hj:j < 2^64) (h₁:1121 < a n) (h₂:a n + k≤dst)
    (h₃:dst+k≤2^64) (h₄:dst+k≤s.M.size) :
    After n k (a n) dst s.M (semXIR I (choose a j k) s).M:=by
  have hm:=hs.size
  obtain ⟨hz,hf,hsrc⟩:=routing I a (by lia) hs.ready.index hj (hn.trans_lt hj)
  rw [ite_eq_left hn] at hsrc
  have hp:Pointers (a n) dst (semXIR I (route a j) s).M :=
    ⟨inv_of_frame hs.ready.valid hz (fun i hi => hf i (by lia)),
      by lia,(hf _ (by lia)).trans hs.ready.one,hsrc,(hf _ (by lia)).trans hs.dst_eq⟩
  have ht:=(hf 1100 (by lia)).trans hs.max
  have hx:=move_run I hp h₁ h₂ h₃ (by lia) ht
  rw [choose,semXIR_seq]
  refine ⟨⟨⟨hx.ptr.valid,by have:=hx.ptr.size;lia,?_,hx.ptr.one⟩,hx.ptr.size,
    hx.ptr.dst,?_⟩,hx.size.trans hz,?_,?_⟩
  · exact (hx.frame 1115 (by unfold keep;lia) (by lia)).trans
      ((hf _ (by lia)).trans hs.ready.index)
  · exact (hx.frame 1100 (by unfold keep;lia) (by lia)).trans ht
  · exact fun i hi => (hx.copied i hi).trans (hf _ (by lia))
  intro i hi he
  unfold frozen at hi
  exact (hx.frame i (by unfold keep;lia) he).trans (hf _ (by lia))
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckLoadWindow
section SourceFrontCheckSelected
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 6700
variable {s:St} {M N:Mem} {n k m:Nat}
theorem begin_run (I:Array Word) (hr:Ready n s.M) (hc:Constants k m s.M)
    (hs:1121 < s.M.size) :
    let M:=(semXIR I startMove s).M
    Before n work M∧M.size=s.M.size ∧ ∀ i,i≠1117→ rd M i=rd s.M i:=by
  have hf (i:Nat) (hi:i≠1117) :
      rd (semXIR I startMove s).M i=rd s.M i:=rd_set_ne hi.symm
  have hz:=size_sem I startMove s
  refine ⟨⟨⟨inv_sem I (P:=startMove) (by simp [startMove,WF,Prim.dst]) hr.valid,
    by rw [hz];exact hr.size,(hf _ (by decide)).trans hr.index,
    (hf _ (by decide)).trans hr.one⟩,by rw [hz];exact hs,?_,(hf _ (by decide)).trans hc.max⟩,hz,hf⟩
  simp only [startMove,semXIR,runPrims_cons,runPrims_nil,Prim.run,
    rd_set_self (by lia:1117 < s.M.size),XOp.eval,BitVec.or_self,hc.buf]
structure Selected (n:Nat) (M N:Mem):Prop where
  post:Before n (work+3*7133184) N
  size:N.size=M.size
  a : ∀ j < 7133184,rd N (work+j)=rd M (midAddr (groupA n)+j)
  b : ∀ j < 7133184,rd N (work+7133184+j)=rd M (midAddr (groupB n)+j)
  c : ∀ j < 7133184,rd N (work+2*7133184+j)=rd M (midAddr (groupC n)+j)
  frame : ∀ i,frozen i→(i < work∨work+3*7133184≤ i)→ rd N i=rd M i
attribute [local irreducible] semXIR
theorem selected_middle (I:Array Word) (hr:Ready n s.M)
    (hc:Constants 4096 5184 s.M) (hn:n < 5) (hs:work+3*7133184≤s.M.size) :
    Selected n s.M (semXIR I Middle.z53.ir s).M:=by
  have h₁:0≤groupA n∧groupA n≤6:=by interval_cases n <;> decide
  have h₂:0≤groupB n∧groupB n≤6:=by interval_cases n <;> decide
  have h₃:0≤groupC n∧groupC n≤6:=by interval_cases n <;> decide
  obtain ⟨hb,hz,hf⟩:=begin_run I hr hc (by unfold work at hs;lia)
  have hA:=choose_run I (midAddr ∘ groupA) (j:=4) (k:=7133184) hb
    (by lia) (by decide) (by simp [midAddr,source] <;> omega)
    (by simp [midAddr,source,work] <;> omega) (by unfold work;decide) (by rw [hz];exact Nat.le_trans (by decide) hs)
  have hza:=hA.size
  have hB:=choose_run I (midAddr ∘ groupB) (j:=4) (k:=7133184) hA.post
    (by lia) (by decide) (by simp [midAddr,source] <;> omega)
    (by simp [midAddr,source,work] <;> omega) (by unfold work;decide) (by rw [hza,hz];exact Nat.le_trans (by decide) hs)
  have hzb:=hB.size
  have hC:=choose_run I (midAddr ∘ groupC) (j:=4) (k:=7133184) hB.post
    (by lia) (by decide) (by simp [midAddr,source] <;> omega)
    (by simp [midAddr,source,work] <;> omega) (by unfold work;decide) (by rw [hzb,hza,hz];exact Nat.le_trans (by decide) hs)
  rw [middle_shape,semXIR_seq,semXIR_seq,semXIR_seq]
  refine ⟨hC.post,hC.size.trans (hzb.trans (hza.trans hz)),?_,?_,?_,?_⟩
  · intro i hi
    rw [hC.frame _ (by unfold frozen work;lia) (by lia),
      hB.frame _ (by unfold frozen work;lia) (by lia),hA.copy _ hi,
      hf _ (by simp [midAddr,source] <;> omega)]
    rfl
  · intro i hi
    rw [hC.frame _ (by unfold frozen work;lia) (by lia),hB.copy _ hi,
      hA.frame _ (by simp [frozen,midAddr,source] <;> omega) (by simp [midAddr,source,work] <;> omega),
      hf _ (by simp [midAddr,source] <;> omega)]
    rfl
  · intro i hi
    rw [show work+2*7133184=work+7133184+7133184 by lia,hC.copy _ hi,
      hB.frame _ (by simp [frozen,midAddr,source] <;> omega) (by simp [midAddr,source,work] <;> omega),
      hA.frame _ (by simp [frozen,midAddr,source] <;> omega) (by simp [midAddr,source,work] <;> omega),
      hf _ (by simp [midAddr,source] <;> omega)]
    rfl
  intro i h hi
  rw [hC.frame _ h (by unfold work at hi ⊢;lia),hB.frame _ h (by unfold work at hi ⊢;lia),hA.frame _ h (by unfold work at hi ⊢;lia),
    hf _ (by unfold frozen at h;lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckSelected
section SourceFrontCheckPadding
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6800
def pad:XIR := .seq (.store 1117 1102) (.blk [.op .add 1117 1117 1101])
structure Padded (dst:Nat) (M:Mem) (j:Nat) (t:St):Prop where
  valid:Inv t.M
  size:t.M.size=M.size
  dst_eq:rd t.M 1117=toWord (dst+j)
  clear : ∀ l < j,rd t.M (dst+l)=0
  frame : ∀ i,i≠201→i≠4→i≠1117→(i < dst∨dst+j≤ i)→ rd t.M i=rd M i
variable {s:St} {M:Mem} {dst n j k:Nat}
theorem advance (I:Array Word) (h:Padded dst M j s)
    (he:rd M 1101=1) (hz:rd M 1102=0)
    (hs:dst+j < M.size) (h₀:1121 < dst) (ht:dst+j < 2^64) :
    Padded dst M (j+1) (decS 201 (semXIR I pad s)):=by
  have hm:=h.size
  let t:=semXIR I (.store 1117 1102) s
  obtain ⟨hv,hf,hi⟩:=store_sem I s h.valid (v:=1102)
    (by decide) (by decide) h.dst_eq (by unfold regs;lia) ht (by lia)
  have hsz:t.M.size=M.size:=(size_sem I _ s).trans hm
  let p:=XIR.blk [.op .add 1117 1117 1101]
  have hfw (i:Nat) (he:i≠1117):rd (semXIR I p t).M i=rd t.M i :=
    rd_set_ne he.symm
  have hdst:rd (semXIR I p t).M 1117=toWord (dst+(j+1)):=by
    simp only [p,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self (by lia:1117 < t.M.size)]
    unfold t
    rw [hf _ (by lia) (by decide),hf _ (by lia) (by decide),h.dst_eq,
      h.frame 1101 (by decide) (by decide) (by decide) (by lia),he]
    exact (BitVec.ofNat_add (dst+j) 1).symm
  rw [pad,semXIR_seq]
  refine ⟨inv_decS (inv_sem I (P:=p) (by simp [p,WF,Prim.dst]) hi) (by decide),?_,?_,?_,?_⟩
  · exact (size_set _ _ _).trans ((size_sem I p t).trans hsz)
  · rw [rd_decS (by decide)];exact hdst
  · intro i hi'
    rw [rd_decS (by lia),hfw _ (by lia)]
    by_cases he':i=j
    · subst i
      exact hv.trans ((h.frame 1102 (by decide) (by decide) (by decide) (by lia)).trans hz)
    exact (hf _ (by lia) (by unfold cTmp;lia)).trans (h.clear _ (by lia))
  intro i ic it ip idst
  rw [rd_decS ic.symm,hfw _ ip,hf _ (by lia) it,h.frame _ ic it ip (by lia)]
theorem padding (I:Array Word) (h:Before n dst s.M) (hz:rd s.M 1102=0)
    (h₀:1121 < dst) (hs:dst+k≤s.M.size) (ht:dst+k≤2^64) :
    Padded dst s.M k (semXIR I (.loopK 201 1100 (toWord k) pad) s):=by
  have hn:k≤(rd s.M 1100).toNat:=by
    rw [h.max,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide]
    omega
  refine run_full I pad (Padded dst s.M) h.ready.valid (by decide) (by decide)
    (by decide) (by omega) hn ?_ ?_
  · refine ⟨inv_entryK h.ready.valid (by decide),?_,?_,fun _ hi => by omega,?_⟩
    · exact size_entryK _ _ _ _
    · rw [entryK_frame _ (by decide) (by decide)];exact h.dst_eq
    exact fun _ ic it _ _ => entryK_frame _ ic.symm it.symm
  intro j t hj h'
  exact advance I h' h.ready.one hz (by omega) h₀ (by omega)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckPadding
section SourceFrontCheckFinalWindow
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6800
structure SelectedLast (n:Nat) (M N:Mem):Prop where
  ready:Ready n N
  size:N.size=M.size
  entry : ∀ j < 100224,rd N (work+j)=rd M (lastAddr n+j)
  pad : ∀ j < 1152,rd N (work+100224+j)=0
  frame : ∀ i,frozen i→(i < work∨work+101376≤ i)→ rd N i=rd M i
attribute [local irreducible] semXIR
variable {s:St} {n:Nat}
theorem selected_last (I:Array Word) (hr:Ready n s.M)
    (hc:Constants 256 352 s.M) (hn:n < 3) (hs:work+101376≤s.M.size) :
    SelectedLast n s.M (semXIR I Last.z26.ir s).M:=by
  obtain ⟨hb,hz,hf⟩:=begin_run I hr hc (by unfold work at hs;omega)
  have hA:=choose_run I lastAddr (j:=2) (k:=100224) hb
    (by omega) (by decide) (by simp [lastAddr,source];omega)
    (by simp [lastAddr,source,work];omega) (by decide)
    (by rw [hz];exact Nat.le_trans (by decide) hs)
  have hzero:=((hA.frame 1102 (by unfold frozen;decide) (by decide)).trans
    (hf _ (by decide))).trans hc.zero
  have hP:=padding I (k:=1152) hA.post hzero (by decide)
    (by rw [hA.size,hz];exact hs) (by decide)
  rw [show Last.z26.ir = .seq startMove (.seq Last.z20.ir Last.z24.ir) by rfl,
    semXIR_seq,semXIR_seq,last_shape,show Last.z24.ir = .loopK 201 1100 (toWord 1152) pad by rfl]
  refine ⟨⟨hP.valid,?_,?_,?_⟩,hP.size.trans (hA.size.trans hz),?_,hP.clear,?_⟩
  · exact lt_of_lt_of_eq hA.post.ready.size hP.size.symm
  · exact (hP.frame 1115 (by decide) (by decide) (by decide) (by decide)).trans hA.post.ready.index
  · exact (hP.frame 1101 (by decide) (by decide) (by decide) (by decide)).trans hA.post.ready.one
  · intro i hi
    rw [hP.frame _ (by unfold work;omega) (by unfold work;omega)
      (by unfold work;omega) (by omega),hA.copy i hi,hf _ (by simp [lastAddr,source];omega)]
  intro i h hi
  unfold frozen at h
  rw [hP.frame _ h.2.1 h.1 (by omega) (by unfold work at hi ⊢;omega),
    hA.frame _ h (by unfold work at hi ⊢;omega),hf _ (by omega)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Copy
end SourceFrontCheckFinalWindow
section SourceFrontCheckPivotScan
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5800
variable {s:St} {i j p w:Nat}
def safe (j:Nat):=j≠1116∧j≠1130∧j≠1131∧j≠1133∧j≠1134
theorem pick (I:Array Word) (hs:1134 < s.M.size) (hp:rd s.M 1131=toWord p)
    (hi:rd s.M 1123=toWord i) (hw:rd s.M 1103=toWord w) (hl:1134 < p) (hu:p+i < 2^64) :
    let M:=(semXIR I Last.z38.ir s).M
    rd M 1130=(if rd s.M (p+i)=0 then rd s.M 1130 else toWord p) ∧
    rd M 1131=toWord (p+w) ∧ ∀ j,safe j→ rd M j=rd s.M j:=by
  have h:rd (semXIR I Last.z32.ir s).M 1134=rd s.M (p+i):=by
    simp only [Last.z32,Last.z30,Last.z31,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run]
    rw [rd_set_self (by rw [size_set];omega),rd_set_self (by omega:1133 < s.M.size),
      hp,hi,show XOp.add.eval (toWord p) (toWord i)=toWord (p+i) from
        (BitVec.ofNat_add p i).symm,toNat_toWord hu,rd_set_ne (by omega:1133≠p+i)]
  have he:semXIR I Last.z38.ir s =
      semXIR I Last.z36.ir (if rd s.M (p+i)=0 then
        semXIR I Last.z34.ir (semXIR I Last.z32.ir s)
      else semXIR I Last.z33.ir (semXIR I Last.z32.ir s)):=by
    rw [← h];rfl
  dsimp only
  rw [he]
  split <;> refine ⟨?_,?_,?_⟩
  all_goals
    try intro t ht; unfold safe at ht
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z32,Last.z30,Last.z31,Last.z36,Last.z33,Last.z34,Op.ir,semXIR,runPrims_cons,
       runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hp,hw]
  all_goals first | exact (BitVec.ofNat_add _ _).symm | simp [XOp.eval]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotScan
section SourceFrontCheckPivotFind
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
def Find (M:Mem) (x i w n:Nat) (v:Word) :=
  ∃ p≤n,v=toWord (x+p*w) ∧
    ∀ j < n,rd M (x+j*w+i)≠0→p < n∧rd M (x+p*w+i)≠0
structure Scanned (M:Mem) (x i w:Nat) (n:Nat) (t:St):Prop where
  valid:Inv t.M
  size:t.M.size=M.size
  ptr:rd t.M 1131=toWord (x+n*w)
  best:Find M x i w n (rd t.M 1130)
  frame : ∀ j,safe j→j≠4→j≠203→ rd t.M j=rd M j
def scan (cap:Nat):XIR := .loopK 203 1132 (toWord cap) Last.z38.ir
theorem last_scan:Last.z39.ir=scan 352:=rfl
theorem middle_scan:Middle.z66.ir=scan 5184:=rfl
attribute [local irreducible] semXIR
theorem scan_run (I:Array Word) (h:Inv s.M) (hs:1134 < s.M.size)
    (hp:rd s.M 1131=toWord x) (hb:rd s.M 1130=toWord x)
    (hi:rd s.M 1123=toWord i) (hw:rd s.M 1103=toWord w)
    (hc:rd s.M 1132=toWord n) (hn:n≤m) (hm:m < 2^64)
    (hl:1134 < x) (hu:x+n*w+i < 2^64) :
    Scanned s.M x i w n (semXIR I (scan m) s):=by
  refine run_prefix I Last.z38.ir (Scanned s.M x i w) h
    (by decide) (by decide) (by decide) hm (by decide) hc hn ?_ ?_
  · refine ⟨inv_entryK h (by decide),size_entryK ..,?_,?_,?_⟩
    · rw [entryK_frame _ (by decide) (by decide),hp,zero_mul,add_zero]
    · rw [entryK_frame _ (by decide) (by decide),hb]
      exact ⟨0,le_rfl,by simp,by intros;lia⟩
    exact fun _ _ h4 h₂ => entryK_frame _ h₂.symm h4.symm
  intro j t hj ht
  have hw':=Nat.mul_le_mul_right w hj.le
  have ht':=ht.size
  obtain ⟨hv,hp',hf⟩:=pick I (by lia) ht.ptr
    ((ht.frame _ (by unfold safe;decide) (by decide) (by decide)).trans hi)
    ((ht.frame _ (by unfold safe;decide) (by decide) (by decide)).trans hw)
    (by lia) (by lia)
  have wf:WF Last.z38.ir:=by simp +decide [Last.z38,Last.z37,Last.z36,Last.z35,Last.z34,Last.z33,Last.z32,Last.z31,Last.z30,Op.ir,WF,Prim.dst]
  refine ⟨inv_decS (inv_sem I wf ht.valid) (by decide),?_,?_,?_,?_⟩
  · simp only [decS,size_set,size_sem,ht.size]
  · rw [rd_decS (by decide),hp',Nat.succ_mul,add_assoc]
  · rw [rd_decS (by decide),hv,ht.frame _ (by unfold safe;lia) (by lia) (by lia)]
    split
    · rename_i hz
      obtain ⟨p,hp,he,ha⟩:=ht.best
      refine ⟨p,by lia,he,?_⟩
      intro l h₁ h₂
      have hne:l≠j:=by intro eq;subst l;exact h₂ hz
      exact ⟨by lia,(ha l (by lia) h₂).2⟩
    · rename_i hz
      exact ⟨j,by lia,rfl,fun _ _ _ => ⟨by lia,hz⟩⟩
  intro i hi hi' hi''
  rw [rd_decS hi''.symm,hf _ hi,ht.frame _ hi hi' hi'']
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotFind
section SourceFrontCheckPivotPair
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
attribute [local irreducible] semXIR
variable {a b q:Nat}
def validPtr (i:Nat):=i≠4∧i≠1134∧i≠1136∧i < 65536
def lowSafe (i:Nat):=i≠4∧i≠1134∧i≠1136
def swapPair (p q:Nat):=Op.seq (.seq (.load 1134 p) (.load 1136 q))
    (.seq (.store p 1136) (.store q 1134))
def swapAt (M:Mem) (a b i:Nat) :=
  if i=b then rd M a else if i=a then rd M b else rd M i
theorem pair (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hp:validPtr p) (hq:validPtr q) (ha:65536≤a) (hb:65536≤b)
    (hma:a < 2^34) (hmb:b < 2^34)
    (h1:rd s.M p=toWord a) (h2:rd s.M q=toWord b) :
    let u:=semXIR I (swapPair p q).ir s
    Inv u.M∧2^34≤u.M.size ∧
      ∀ i,lowSafe i→ rd u.M i=swapAt s.M a b i:=by
  let x:=semXIR I (.load 1134 p) s
  let y:=semXIR I (.load 1136 q) x
  let z:=semXIR I (.store p 1136) y
  let v:=semXIR I (.store q 1134) z
  have hx:Inv x.M:=inv_sem I (by simp +decide [WF]) hi
  have hy:Inv y.M:=inv_sem I (by simp +decide [WF]) hx
  have hz:Inv z.M:=inv_sem I (show WF (.store p 1136) from hp.1) hy
  have hv:Inv v.M:=inv_sem I (show WF (.store q 1134) from hq.1) hz
  have hsx:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
  have hsy:2^34≤y.M.size:=(size_sem ..).symm ▸ hsx
  have hsz:2^34≤z.M.size:=(size_sem ..).symm ▸ hsy
  have hsv:2^34≤v.M.size:=(size_sem ..).symm ▸ hsz
  have hfx {i:Nat} (he:i≠1134):rd x.M i=rd s.M i:=by
    unfold x;rw [semXIR];exact rd_set_ne (Ne.symm he)
  have hfy {i:Nat} (he:i≠1136):rd y.M i=rd x.M i:=by
    unfold y;rw [semXIR];exact rd_set_ne (Ne.symm he)
  have hf (i:Nat) (he:lowSafe i):rd y.M i=rd s.M i :=
    (hfy he.2.2).trans (hfx he.2.1)
  have hya:rd y.M 1134=rd s.M a:=by
    rw [hfy (by decide)]
    unfold x;rw [semXIR];dsimp only
    rw [rd_set_self (by lia),h1,toNat_toWord (by lia)]
  have hyb:rd y.M 1136=rd s.M b:=by
    unfold y;rw [semXIR];dsimp only
    rw [rd_set_self (by lia),hfx hq.2.1,h2,toNat_toWord (by lia),hfx (by lia)]
  have hyp:rd y.M p=toWord a:=(hf p ⟨hp.1,hp.2.1,hp.2.2.1⟩).trans h1
  have hfz {i:Nat} (he:i≠4):rd z.M i=if i=a then rd s.M b else rd y.M i:=by
    unfold z;rw [semXIR]
    exact (rd_storeM hy (v:=1136) hyp (by unfold regs;lia) (by lia) (by lia)
      hp.1 (by decide) he).trans (congrArg (fun t => if i=a then t else rd y.M i) hyb)
  have hzq:rd z.M q=toWord b:=by
    rw [hfz hq.1,ite_eq_right (by have:=hq.2.2.2;lia),hf q ⟨hq.1,hq.2.1,hq.2.2.1⟩,h2]
  have hza:rd z.M 1134=rd s.M a:=by rw [hfz (by decide),ite_eq_right (by lia),hya]
  simp only [swapPair,Op.ir,semXIR_seq]
  refine ⟨hv,hsv,?_⟩
  intro i he
  change rd v.M i=_
  unfold v;rw [semXIR];dsimp only
  rw [rd_storeM hz (v:=1134) hzq (by unfold regs;lia) (by lia) (by lia)
    hq.1 (by decide) he.1,hza,hfz he.1,hf i he]
  rfl
def bump:=Op.block [.op .add 1131 1131 1101,.op .add 1135 1135 1101]
def safePair (i:Nat):=lowSafe i∧i≠1131∧i≠1135
theorem swap_step (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ha:65536≤a) (hb:65536≤b) (hma:a < 2^34) (hmb:b < 2^34)
    (h1:rd s.M 1131=toWord a) (h2:rd s.M 1135=toWord b) (ho:rd s.M 1101=1) :
    let u:=semXIR I Last.z50.ir s
    Inv u.M∧2^34≤u.M.size ∧
    rd u.M 1131=toWord (a+1)∧rd u.M 1135=toWord (b+1) ∧
      ∀ i,safePair i→ rd u.M i=swapAt s.M a b i:=by
  let x:=semXIR I (swapPair 1131 1135).ir s
  let u:=semXIR I bump.ir x
  have he:semXIR I Last.z50.ir s=u:=by
    simp only [Last.z50,Last.z44,Last.z49,Last.z48,u,x,bump,swapPair,Op.ir,semXIR_seq]
    rfl
  obtain ⟨hx,hxs,hf⟩:=pair I hi hs (by unfold validPtr;decide) (by unfold validPtr;decide)
    ha hb hma hmb h1 h2
  change 2^34≤x.M.size at hxs
  have hg (i:Nat) (he:lowSafe i) (hu:i < 65536):rd x.M i=rd s.M i:=by
    refine (hf i he).trans ?_
    rw [swapAt,ite_eq_right (by lia),ite_eq_right (by lia)]
  have ht:rd x.M 1131=toWord a:=(hg _ (by unfold lowSafe;decide) (by decide)).trans h1
  have hv:rd x.M 1135=toWord b:=(hg _ (by unfold lowSafe;decide) (by decide)).trans h2
  have hl:rd x.M 1101=toWord 1:=(hg _ (by unfold lowSafe;decide) (by decide)).trans ho
  rw [he]
  refine ⟨inv_sem I (by simp +decide [bump,Op.ir,WF]) hx,(size_sem ..).symm ▸ hxs,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ht,hl]
    exact (BitVec.ofNat_add _ _).symm
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hv,hl]
    exact (BitVec.ofNat_add _ _).symm
  · intro i h
    simp only [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne (Ne.symm h.2.1),rd_set_ne (Ne.symm h.2.2)]
    exact hf i h.1
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotPair
section SourceFrontCheckSwap
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
variable {a b:Nat}
structure Swapped (M:Mem) (a b:Nat) (n:Nat) (s:St):Prop where
  valid:Inv s.M
  size:2^34≤s.M.size
  x:rd s.M 1131=toWord (a+n)
  y:rd s.M 1135=toWord (b+n)
  first : ∀ j < n,rd s.M (a+j)=rd M (b+j)
  second : ∀ j < n,rd s.M (b+j)=rd M (a+j)
  frame : ∀ j,safePair j→j≠203→(j < a∨a+n≤j)→(j < b∨b+n≤j) →
    rd s.M j=rd M j
attribute [local irreducible] semXIR
theorem swap_run (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ha:65536≤a) (hb:65536≤b) (hma:a+n≤2^34) (hmb:b+n≤2^34)
    (h1:rd s.M 1131=toWord a) (h2:rd s.M 1135=toWord b) (ho:rd s.M 1101=1)
    (hle:a=b∨a+n≤b) (hx:rd s.M 1100=0xffffffffffffffff) :
    Swapped s.M a b n (semXIR I (.loopK 203 1100 (toWord n) Last.z50.ir) s):=by
  have hn:n≤(rd s.M 1100).toNat:=by
    rw [hx,show (0xffffffffffffffff:Word).toNat=2^64-1 by decide]
    lia
  refine run_full I Last.z50.ir (Swapped s.M a b) hi
    (by decide) (by decide) (by decide) (by lia) hn ?_ ?_
  · refine ⟨inv_entryK hi (by decide),?_,?_,?_,fun _ hj => by lia,fun _ hj => by lia,?_⟩
    · rw [size_entryK];exact hs
    · rw [entryK_frame _ (by decide) (by decide),h1,Nat.add_zero]
    · rw [entryK_frame _ (by decide) (by decide),h2,Nat.add_zero]
    exact fun _ h h' _ _ => entryK_frame _ h'.symm h.1.1.symm
  intro j t hj ht
  obtain ⟨hv,hs',hp,hq,hf⟩:=swap_step I ht.valid ht.size (by lia) (by lia)
    (by lia) (by lia) ht.x ht.y
    ((ht.frame 1101 (by unfold safePair lowSafe;decide) (by decide) (by lia) (by lia)).trans ho)
  refine ⟨inv_decS hv (by decide),?_,?_,?_,?_,?_,?_⟩
  · simp only [decS,size_set];exact hs'
  · rw [rd_decS (by decide)];exact hp
  · rw [rd_decS (by decide)];exact hq
  · intro l hl
    rw [rd_decS (by lia),hf _ (by unfold safePair lowSafe;lia),swapAt]
    by_cases he:l=j
    · subst l
      rw [ite_eq_left rfl,ht.frame _ (by unfold safePair lowSafe;lia) (by lia) (by lia) (by lia),
        ht.frame _ (by unfold safePair lowSafe;lia) (by lia) (by lia) (by lia)]
      split
      · congr 1
      rfl
    rw [ite_eq_right (by lia),ite_eq_right (by lia),ht.first l (by lia)]
  · intro l hl
    rw [rd_decS (by lia),hf _ (by unfold safePair lowSafe;lia),swapAt]
    by_cases he:l=j
    · subst l
      rw [ite_eq_left rfl,ht.frame _ (by unfold safePair lowSafe;lia) (by lia) (by lia) (by lia)]
    rw [ite_eq_right (by lia),ite_eq_right (by lia),ht.second l (by lia)]
  intro l hl hc he he'
  rw [rd_decS hc.symm,hf _ hl,swapAt,ite_eq_right (by lia),ite_eq_right (by lia),
    ht.frame _ hl hc (by lia) (by lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckSwap
section SourceFrontCheckPivotSearch
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
def search (m:Nat):=XIR.seq Last.z29.ir (scan m)
def swapRows (w:Nat):=XIR.seq Last.z41.ir (.loopK 203 1100 (toWord w) Last.z50.ir)
theorem middle_search:Middle.z67.ir=search 5184:=rfl
theorem last_search:Last.z40.ir=search 352:=rfl
theorem middle_swap:Middle.z79.ir=swapRows 4128:=rfl
theorem last_swap:Last.z52.ir=swapRows 288:=rfl
def untouched (j:Nat):=j > 8∧j≠203∧j≠1116∧(j < 1130∨j > 1136)
theorem scan_pre (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord x) (hi:rd s.M 1123=toWord i)
    (hm:rd s.M 1107=toWord m) (he:i < m) (hb:m < 2^64) :
    let N:=(semXIR I Last.z29.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord x∧rd N 1130=toWord x ∧
      rd N 1132=toWord (m-i) ∧ ∀ j,(j < 1130∨1132 < j)→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z29,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_,?_⟩
  all_goals
    try intro t ht
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z29,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hp,hi,hm,
        sub_toWord hb he.le]
  all_goals simp [XOp.eval]
attribute [local irreducible] semXIR
theorem found (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord x) (hi:rd s.M 1123=toWord i)
    (hm:rd s.M 1107=toWord m) (hw:rd s.M 1103=toWord w)
    (he:i < m) (hm':m < 2^64) (hl:65536≤x) (hu:x+(m-i)*w+i < 2^64)
    (hn : ∃ j < m-i,rd s.M (x+j*w+i)≠0) :
    let N:=(semXIR I (search m) s).M
    Inv N∧2^34≤N.size∧(∀ j,untouched j→ rd N j=rd s.M j) ∧
    ∃ p < m-i,rd N 1130=toWord (x+p*w)∧rd s.M (x+p*w+i)≠0:=by
  obtain ⟨hv',hs',hp',hb,hc,hf⟩:=scan_pre I hv hs hp hi hm he hm'
  have h:=scan_run I hv' (by lia) hp' hb ((hf _ (by decide)).trans hi)
    ((hf _ (by decide)).trans hw) hc (Nat.sub_le m i) hm' (by lia) hu
  rw [search,semXIR_seq]
  refine ⟨h.valid,h.size.symm ▸ hs',?_,?_⟩
  · intro j hj
    unfold untouched at hj
    exact (h.frame j (by unfold safe;lia) (by lia) (by lia)).trans (hf j (by lia))
  obtain ⟨p,_,h₁,h₂⟩:=h.best
  obtain ⟨j,hj,hn⟩:=hn
  obtain ⟨ha,hb'⟩:=h₂ j hj (by rw [hf _ (by lia)]; exact hn)
  rw [hf _ (by lia)] at hb'
  exact ⟨p,ha,h₁,hb'⟩
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotSearch
section SourceFrontCheckJoint
namespace Quad.Recovery.Masks.Decoder
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {K I J X L:Type} [Field K] [DecidableEq I]
    [AddCommGroup X] [Module K X] (D:Decoder K I J X)
structure Located (y:L→I→K) (l:L) (j:J) (t:I):Prop where
  nonzero : ∀ l' j',D.test (y l') j'≠0→D.test (y l) j≠0
  usable:D.column t j≠0
  found : ∀ i,D.column i j≠0 →
    (∀ k,D.test (y l) k * D.column i j=D.test (y l) j * D.column i k) →
    ∀ k,D.test (y l) k * D.column t j=D.test (y l) j * D.column t k
def consistent (y:L→I→K) (j:J) (t:I) :=
  ∀ l k,D.test (y l) k * D.column t j=D.test (y l) j * D.column t k
def recovered (y:L→I→K) (j:J) (t:I) (l:L) :=
  D.read (y l - (D.test (y l) j / D.column t j) • Pi.single t 1)
variable {D} {y:L→I→K} {l:L} {j:J} {t i:I} {x:L→X}
theorem residual_eq (h : ∀ l p,p≠i→D.A (x l) p=y l p) (u:L) :
    D.test (y u)=(y u i - D.A (x u) i) • D.column i:=by
  have he:y u - D.A (x u)=(y u i - D.A (x u) i) • Pi.single i 1:=by
    funext p
    by_cases hp:p=i
    · subst p; simp
    · simp [hp,h u p hp]
  have ht:=congrArg D.test he
  rwa [map_sub,D.valid,sub_zero,map_smul] at ht
theorem joint_sound (mark:D.Located y l j t) (ok:D.consistent y j t) :
    ∀ u p,p≠t→D.A (D.recovered y j t u) p=y u p:=by
  intro u p hp
  have hx:D.test (y u)=(D.test (y u) j / D.column t j) • D.column t:=by
    funext k
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
    exact (eq_div_iff mark.usable).mpr (ok u k)
  unfold recovered
  rw [D.exact]
  · simp [hp]
  rw [map_sub,map_smul,sub_eq_zero]
  exact hx
theorem joint_complete (mark:D.Located y l j t)
    (h : ∀ u p,p≠i→D.A (x u) p=y u p) :
    D.consistent y j t:=by
  by_cases hn:D.test (y l) j=0
  · have hz (u:L) (k:J):D.test (y u) k=0:=by
      by_contra hf
      exact mark.nonzero u k hf hn
    intro u k
    rw [hz,hz,zero_mul,zero_mul]
  let e (u:L):=y u i - D.A (x u) i
  have he (u:L) (k:J):D.test (y u) k=e u * D.column i k :=
    congrFun (residual_eq h u) k
  rw [he l j] at hn
  have hh:=mark.found i (right_ne_zero_of_mul hn) (by intro k;rw [he,he];ring)
  intro u k
  have hh':=hh k
  rw [he,he,mul_assoc,mul_assoc] at hh'
  have hc:=mul_left_cancel₀ (left_ne_zero_of_mul hn) hh'
  rw [he,he,mul_assoc,mul_assoc,hc]
end Quad.Recovery.Masks.Decoder
end SourceFrontCheckJoint
section SourceFrontCheckLocate
namespace Quad.Recovery.Masks.Decoder
set_option autoImplicit false
set_option maxHeartbeats 410000
variable {K I J X L:Type} [Field K] [DecidableEq I]
    [AddCommGroup X] [Module K X] (D:Decoder K I J X)
    [DecidableEq J] [DecidableEq K] [Fintype J]
def accepts (r:J→K) (j:J) (i:I):Bool :=
  decide (D.column i j≠0 ∧ ∀ k,r k * D.column i j=r j * D.column i k)
def locate (ps:List I) (unit:J→I) (r:J→K) (j:J):I :=
  ((ps.reverse).find? (D.accepts r j)).getD (unit j)
structure Order (ps:List I) (unit:J→I):Prop where
  cover : ∀ i,i∈ps ∨ ∃ a,i=unit a
  basis : ∀ j,D.column (unit j)=Pi.single j 1
variable {D} {y:L→I→K} {l:L} {j:J} {ps:List I} {unit:J→I}
theorem located (ord:D.Order ps unit)
    (pick : ∀ u k,D.test (y u) k≠0→D.test (y l) j≠0) :
    D.Located y l j (D.locate ps unit (D.test (y l)) j):=by
  unfold locate
  cases he:ps.reverse.find? (D.accepts (D.test (y l)) j) with
  | some i =>
    have hp:=List.find?_some he
    simp only [accepts,decide_eq_true_eq] at hp
    exact ⟨pick,hp.1,fun _ _ _ => hp.2⟩
  | none =>
    refine ⟨pick,?_,?_⟩
    · simp [ord.basis]
    intro i hn hh
    rcases ord.cover i with hi|⟨k,rfl⟩
    · exact False.elim ((List.find?_eq_none.mp he i (by simpa using hi))
        (decide_eq_true ⟨hn,hh⟩))
    by_cases hj:j=k
    · subst k; exact hh
    simp [ord.basis,hj] at hn
def pickEntry (y:L→I→K) (pairs:List (J × L)) (default:J × L) :=
  (pairs.reverse.find? (fun p => decide (D.test (y p.2) p.1≠0))).getD default
theorem pick_nonzero (pairs:List (J × L)) (default:J × L)
    (all : ∀ p,p∈pairs) (y:L→I→K) (D:Decoder K I J X) :
    let p:=D.pickEntry y pairs default
    ∀ u k,D.test (y u) k≠0→D.test (y p.2) p.1≠0:=by
  dsimp only [pickEntry]
  cases he:pairs.reverse.find? (fun p => decide (D.test (y p.2) p.1≠0)) with
  | some p =>
    have hp:=List.find?_some he
    exact fun _ _ _ => of_decide_eq_true hp
  | none =>
    intro u k h
    exact False.elim ((List.find?_eq_none.mp he (k,u) (by simpa using all (k,u)))
      (decide_eq_true h))
end Quad.Recovery.Masks.Decoder
end SourceFrontCheckLocate
section SourceFrontCheckTrialJoint
namespace Quad.Recovery.Masks.Decoder
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {K I J X L:Type} [Field K] [DecidableEq I]
    [AddCommGroup X] [Module K X] (D:Decoder K I J X)
    [DecidableEq J] [DecidableEq K] [Fintype J] [Fintype L]
def together (ps:List I) (unit:J→I) (pairs:List (J × L)) (default:J × L)
    (y:L→I→K):Option (L→X) :=
  let p:=D.pickEntry y pairs default
  let t:=D.locate ps unit (D.test (y p.2)) p.1
  if ∀ l k,D.test (y l) k * D.column t p.1=D.test (y l) p.1 * D.column t k then
    some (D.recovered y p.1 t)
  else none
variable {D} {ps:List I} {unit:J→I} {pairs:List (J × L)}
    {default:J × L} {y:L→I→K} {x:L→X}
theorem together_sound (ord:D.Order ps unit) (all : ∀ p,p∈pairs)
    (h:D.together ps unit pairs default y=some x) :
    ∃ t,∀ l i,i≠t→D.A (x l) i=y l i:=by
  have hh:=located ord (pick_nonzero pairs default all y D)
  dsimp only [together] at h
  split at h
  · rename_i hc
    cases Option.some.inj h
    exact ⟨_,joint_sound hh hc⟩
  contradiction
theorem together_complete (ord:D.Order ps unit) (all : ∀ p,p∈pairs) {t:I}
    (h : ∀ l i,i≠t→D.A (x l) i=y l i) :
    ∃ x',D.together ps unit pairs default y=some x':=by
  have hh:=located ord (pick_nonzero pairs default all y D)
  have he:=joint_complete hh h
  dsimp only [together]
  unfold consistent at he; rw [ite_eq_left he]
  exact ⟨_,rfl⟩
end Quad.Recovery.Masks.Decoder
end SourceFrontCheckTrialJoint
section SourceFrontCheckFactor
namespace Quad.Recovery.Masks
open Decoder
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {K P J X:Type} [Field K] [AddCommGroup X] [Module K X]
structure Factors (K P J X:Type) [Field K] [AddCommGroup X] [Module K X] where
  raw:X →ₗ[K] ((P ⊕ J)→K)
  L:(P→K) ≃ₗ[K] (P→K)
  U:X ≃ₗ[K] (P→K)
  B:(P→K) →ₗ[K] (J→K)
  R:(P→K) →ₗ[K] (J→K)
  upper : ∀ x p,raw x (Sum.inl p)=L (U x) p
  lower : ∀ x j,raw x (Sum.inr j)=B (U x) j
  right : ∀ z,R (L z)=B z
namespace Factors
variable (F:Factors K P J X)
def top (K P J:Type) [Field K]:((P ⊕ J)→K) →ₗ[K] (P→K) where
  toFun y p:=y (.inl p)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def bot (K P J:Type) [Field K]:((P ⊕ J)→K) →ₗ[K] (J→K) where
  toFun y j:=y (.inr j)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def residual:((P ⊕ J)→K) →ₗ[K] (J→K):=bot K P J - F.R.comp (top K P J)
theorem top_raw (x:X):top K P J (F.raw x)=F.L (F.U x):=funext (F.upper x)
theorem bot_raw (x:X):bot K P J (F.raw x)=F.B (F.U x):=funext (F.lower x)
theorem parity (p:P→K):F.R p=F.B (F.L.symm p):=by
  simpa using F.right (F.L.symm p)
def decoder:Decoder K (P ⊕ J) J X where
  A:=F.raw
  read y:=F.U.symm (F.L.symm (top K P J y))
  test:=F.residual
  valid:=by
    intro x
    change bot K P J (F.raw x) - F.R (top K P J (F.raw x))=0
    rw [F.top_raw,F.bot_raw,F.right,sub_self]
  exact:=by
    intro y h
    change bot K P J y - F.R (top K P J y)=0 at h
    rw [sub_eq_zero,F.parity] at h
    funext i
    cases i with
    | inl p => rw [F.upper,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]; rfl
    | inr j => rw [F.lower,LinearEquiv.apply_symm_apply]; exact congrFun h.symm j
variable [DecidableEq P] [DecidableEq J]
theorem pivot_col (p:P) :
    F.decoder.column (.inl p) = - F.R (Pi.single p 1):=by
  have hb:bot K P J (Pi.single (.inl p) 1)=0:=by
    funext j
    simp [bot,Pi.single_eq_of_ne (show Sum.inr j≠Sum.inl p by simp)]
  have ht:top K P J (Pi.single (.inl p) 1)=Pi.single p 1:=by
    funext q
    by_cases he:q=p
    · subst q; simp [top]
    simp [top,Pi.single_eq_of_ne he,Pi.single_eq_of_ne (show Sum.inl (β:=J) q ≠ .inl p by simp [he])]
  change bot K P J (Pi.single (.inl p) 1) - F.R (top K P J (Pi.single (.inl p) 1))=_
  rw [hb,ht,zero_sub]
theorem unit_col (j:J):F.decoder.column (.inr j)=Pi.single j 1:=by
  have ht:top K P J (Pi.single (.inr j) 1)=0:=by
    funext p
    simp [top,Pi.single_eq_of_ne (show Sum.inl p≠Sum.inr j by simp)]
  have hb:bot K P J (Pi.single (.inr j) 1)=Pi.single j 1:=by
    funext k
    by_cases he:k=j
    · subst k; simp [bot]
    simp [bot,Pi.single_eq_of_ne he,Pi.single_eq_of_ne (show Sum.inr (α:=P) k ≠ .inr j by simp [he])]
  change bot K P J (Pi.single (.inr j) 1) - F.R (top K P J (Pi.single (.inr j) 1))=_
  rw [ht,hb,map_zero,sub_zero]
theorem ordered (pivots:List P) (h : ∀ p,p∈pivots) :
    F.decoder.Order (pivots.map Sum.inl) Sum.inr:=by
  refine ⟨?_,F.unit_col⟩
  rintro (p|j)
  · exact Or.inl (List.mem_map.mpr ⟨_,h p,rfl⟩)
  exact Or.inr ⟨j,rfl⟩
def propagated (i:P ⊕ J):=F.L.symm (top K P J (Pi.single i 1))
theorem corrected (y:(P ⊕ J)→K) (i:P ⊕ J) (e:K) :
    F.decoder.read (y - e • Pi.single i 1) =
    F.U.symm (F.L.symm (top K P J y) - e • F.propagated i):=by
  simp only [decoder,propagated,map_sub,map_smul]
end Factors
end Quad.Recovery.Masks
end SourceFrontCheckFactor
section SourceFrontCheckTri
namespace Quad.Recovery.Masks.Tri
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
variable {K:Type} [Field K] {k:Nat} {J I:Type} [Fintype I]
abbrev V (K:Type) (k:Nat):=Fin k→K
def lin (a:J→I→K):(I→K) →ₗ[K] (J→K) where
  toFun x i := ∑ j,a i j * x j
  map_add' x y:=by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x:=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
def tri (row:Fin k→Finset (Fin k)) (a:Fin k→V K k)
    (u:V K k):V K k →ₗ[K] V K k where
  toFun x i:=u i * x i + ∑ j∈row i,a i j * x j
  map_add' x y:=by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]; abel
  map_smul' c x:=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_add]
    rw [mul_left_comm (a:=u i) (b:=c)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by ring)
theorem tri_inj (row:Fin k→Finset (Fin k)) (a:Fin k→V K k)
    (u:V K k) (nz : ∀ i,u i≠0) (order:Fin k→Nat)
    (h : ∀ i,∀ j∈row i,order j < order i) :
    Function.Injective (tri row a u):=by
  intro x y he
  have aux (n:Nat) : ∀ i,order i=n→x i=y i:=by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have he':=congrFun he i
      change u i * x i + ∑ j∈row i,a i j * x j =
        u i * y i + ∑ j∈row i,a i j * y j at he'
      have hv:(∑ j∈row i,a i j * x j) = ∑ j∈row i,a i j * y j:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih (order j) ((h i j hj).trans_eq hi) j rfl]
      rw [hv] at he'
      exact mul_left_cancel₀ (nz i) (add_right_cancel he')
  exact funext fun i => aux (order i) i rfl
def inverse (A:V K k →ₗ[K] V K k) (hi:Function.Injective A):V K k ≃ₗ[K] V K k :=
  LinearEquiv.ofBijective A ⟨hi,LinearMap.surjective_of_injective hi⟩
def lower (a:Fin k→V K k) (u:V K k) (nz : ∀ i,u i≠0) :=
  inverse (tri Iio a u) (tri_inj Iio a u nz Fin.val (fun i j h => Fin.lt_def.mp (mem_Iio.mp h:j < i)))
def upper (a:Fin k→V K k) :=
  inverse (tri Ioi a (fun _ => 1)) (tri_inj Ioi a _ (fun _ => one_ne_zero)
    (fun i => k-i.val) (fun i j h => by
      have h':=mem_Ioi.mp h
      omega))
theorem lower_apply (a:Fin k→V K k) (u:V K k) (nz : ∀ i,u i≠0) (x:V K k) (i:Fin k) :
    lower a u nz x i=u i * x i + ∑ j∈Iio i,a i j * x j:=rfl
theorem upper_apply (a:Fin k→V K k) (x:V K k) (i:Fin k) :
    upper a x i=x i + ∑ j∈Ioi i,a i j * x j:=by
  change 1 * x i + _=_
  rw [one_mul]
end
end Quad.Recovery.Masks.Tri
end SourceFrontCheckTri
section SourceFrontCheckPivots
namespace Quad.Recovery.Masks.Tri
open Finset
set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
variable {K:Type} [Field K] {k:Nat} {J:Type}
structure Front (K:Type) [Field K] (k:Nat) (J:Type) where
  raw:V K k →ₗ[K] ((Fin k ⊕ J)→K)
  a:Fin k→V K k
  u:V K k
  bottom:J→V K k
  upperRows : ∀ x p,raw x (.inl p)=tri Iio a u (upper a x) p
  lowerRows : ∀ x j,raw x (.inr j)=lin bottom (upper a x) j
  failed : ∀ i,u i=0→(∀ p,i < p→a p i=0) ∧ ∀ j,bottom j i=0
namespace Front
variable (D:Front K k J)
theorem full (h:Function.Injective D.raw) (i:Fin k):D.u i≠0:=by
  intro he
  let e:V K k:=Pi.single i 1
  have hp:=D.failed i he
  have hz:D.raw ((upper D.a).symm e)=D.raw 0:=by
    rw [map_zero]
    funext p
    cases p with
    | inl p =>
      rw [D.upperRows,LinearEquiv.apply_symm_apply]
      change D.u p * e p + ∑ j∈Iio p,D.a p j * e j=0
      have h₀:D.u p * e p=0:=by
        by_cases hi:p=i
        · subst p;rw [he,zero_mul]
        simp [e,hi]
      rw [h₀,zero_add]
      apply sum_eq_zero
      intro j hj
      by_cases hi:j=i
      · subst j;rw [hp.1 p (mem_Iio.mp hj),zero_mul]
      simp [e,hi]
    | inr j =>
      rw [D.lowerRows,LinearEquiv.apply_symm_apply]
      change ∑ h,D.bottom j h * e h=0
      apply sum_eq_zero
      intro l _
      by_cases hl:l=i
      · subst l;rw [hp.2,zero_mul]
      simp [e,hl]
  have he':=congrArg (upper D.a) (h hz)
  rw [LinearEquiv.apply_symm_apply,map_zero] at he'
  have hbad:=congrFun he' i
  simp [e] at hbad
def factor (h:Function.Injective D.raw) (R:J→V K k)
    (hr : ∀ x,lin R (tri Iio D.a D.u x)=lin D.bottom x) :
    Factors K (Fin k) J (V K k) where
  raw:=D.raw
  L:=lower D.a D.u (D.full h)
  U:=upper D.a
  B:=lin D.bottom
  R:=lin R
  upper:=D.upperRows
  lower:=D.lowerRows
  right:=hr
end Front
end
end Quad.Recovery.Masks.Tri
end SourceFrontCheckPivots
section SourceFrontCheckRightSolve
namespace Quad.Recovery.Masks.Tri
open Finset
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
variable {K:Type} [Field K] {k:Nat} {J:Type}
theorem triangle (f:Fin k→Fin k→K) :
    (∑ i,∑ j∈Iio i,f i j) = ∑ j,∑ i∈Ioi j,f i j:=by
  have small (i:Fin k):Iio i=univ.filter (fun j => j < i):=by ext; simp
  have large (j:Fin k):Ioi j=univ.filter (fun i => j < i):=by ext; simp
  simp only [small,large,sum_filter]
  rw [sum_comm]
namespace Front
variable (D:Front K k J)
def Reversed (R:J→V K k):Prop := ∀ j p,
    R j p=(D.bottom j p - ∑ i∈Ioi p,R j i * D.a i p) * (D.u p)⁻¹
theorem row_equation (hi:Function.Injective D.raw) {R:J→V K k} (h:D.Reversed R)
    (j:J) (p:Fin k) :
    D.bottom j p=R j p * D.u p + ∑ i∈Ioi p,R j i * D.a i p:=by
  rw [h j p,mul_assoc,inv_mul_cancel₀ (D.full hi p),mul_one,sub_add_cancel]
theorem reverse_ok (hi:Function.Injective D.raw) {R:J→V K k} (h:D.Reversed R)
    (x:V K k):lin R (tri Iio D.a D.u x)=lin D.bottom x:=by
  funext j
  change (∑ p,R j p * (D.u p * x p + ∑ i∈Iio p,D.a p i * x i)) =
    ∑ p,D.bottom j p * x p
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [triangle (fun i p => R j i * (D.a i p * x p)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.row_equation hi h j i,add_mul,Finset.sum_mul]
  simp only [mul_assoc]
def split (hi:Function.Injective D.raw) {R:J→V K k} (h:D.Reversed R) :=
  D.factor hi R (D.reverse_ok hi h)
theorem forward_eq (hi:Function.Injective D.raw) (r:V K k) (y:V K k)
    (h : ∀ i,y i=(r i - ∑ j∈Iio i,D.a i j * y j) * (D.u i)⁻¹) :
    y=(lower D.a D.u (D.full hi)).symm r:=by
  apply (lower D.a D.u (D.full hi)).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [lower_apply,h i,mul_comm (D.u i),mul_assoc,inv_mul_cancel₀ (D.full hi i),
    mul_one,sub_add_cancel]
theorem backward_eq (r:V K k) (y:V K k)
    (h : ∀ i,y i=r i - ∑ j∈Ioi i,D.a i j * y j) :
    y=(upper D.a).symm r:=by
  apply (upper D.a).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [upper_apply,h i,sub_add_cancel]
end Front
end
end Quad.Recovery.Masks.Tri
end SourceFrontCheckRightSolve
section SourceFrontCheckColumns
namespace Quad.Recovery.Masks.Tri
open Finset
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
variable {K:Type} [Field K] {k:Nat} {J:Type}
def pivotRow (a:Fin k→V K k) (u:V K k) (i j:Fin k) :=
  if j < i then a i j else if j=i then u i else 0
def action (a:V K k) (x:V K k) := ∑ i,a i * x i
theorem pivot_action (a:Fin k→V K k) (u x:V K k) (i:Fin k) :
    action (pivotRow a u i) x=tri Iio a u x i:=by
  change _=u i * x i + ∑ j∈Iio i,a i j * x j
  rw [show Iio i=univ.filter (fun j => j < i) by ext;simp,Finset.sum_filter]
  have he:u i * x i = ∑ j,if j=i then u i * x i else 0:=by simp
  rw [he,← sum_add_distrib]
  unfold action
  apply sum_congr rfl
  intro j _
  by_cases h:j=i
  · subst j;simp [pivotRow]
  by_cases lt:j < i <;> simp [pivotRow,h,lt]
theorem upper_action (a:Fin k→V K k) (r b:V K k) (h : ∀ p,
    b p=r p + ∑ i∈Iio p,r i * a i p) (x:V K k) :
    action b x=action r (upper a x):=by
  unfold action
  simp only [upper_apply,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [← triangle (fun p i => r i * (a i p * x p)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i,add_mul,sum_mul]
  simp only [mul_assoc]
structure Decomposition (raw:Fin k ⊕ J→V K k) (a:Fin k→V K k)
    (u:V K k) (b:J→V K k):Prop where
  top : ∀ i p,raw (.inl i) p =
    pivotRow a u i p + ∑ t∈Iio p,pivotRow a u i t * a t p
  bot : ∀ j p,raw (.inr j) p=b j p + ∑ t∈Iio p,b j t * a t p
  failed : ∀ i,u i=0→(∀ p,i < p→a p i=0) ∧ ∀ j,b j i=0
variable {raw:Fin k ⊕ J→V K k} {a:Fin k→V K k}
    {u:V K k} {b:J→V K k}
def Decomposition.front (h:Decomposition raw a u b):Front K k J where
  raw:=lin raw
  a:=a
  u:=u
  bottom:=b
  upperRows x i:=(upper_action _ _ _ (h.top i) x).trans (pivot_action a u _ i)
  lowerRows x j:=upper_action _ _ _ (h.bot j) x
  failed:=h.failed
end
end Quad.Recovery.Masks.Tri
end SourceFrontCheckColumns
section SourceFrontCheckRows
namespace Quad.Recovery.Masks
open Finset
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {K I J X L S:Type} [Field K] [AddCommGroup X] [Module K X]
    [DecidableEq S] [DecidableEq I] [DecidableEq J]
structure Table (K I J X L S:Type) [Field K] [AddCommGroup X] [Module K X]
    [DecidableEq I] [DecidableEq J] (mask:Finset S)
    (A:X→S→K) (b:L→S→K) where
  D:Decoder K I J X
  y:L→I→K
  pivots:List I
  unit:J→I
  ordered:D.Order pivots unit
  pairs:List (J × L)
  all : ∀ p,p∈pairs
  default:J × L
  row:I→Option S
  covers : ∀ s∈mask,∃ i,row i=some s
  contained : ∀ i s,row i=some s→s∈mask
  distinct : ∀ i j s,row i=some s→ row j=some s→i=j
  matchesRow : ∀ i s,row i=some s → ∀ x l,D.A x i=y l i↔A x s=b l s
  dummy : ∀ i,row i=none → ∀ x l,D.A x i=y l i
namespace Table
variable [DecidableEq K] [Fintype J] [Fintype L]
    {mask:Finset S} {A:X→S→K} {b:L→S→K}
    (T:Table K I J X L S mask A b)
def run:=T.D.together T.pivots T.unit T.pairs T.default T.y
theorem sound {x:L→X} (h:T.run=some x) :
    ∃ E:Finset S,E.card≤1 ∧ ∀ s∈mask,s∉E → ∀ l,A (x l) s=b l s:=by
  obtain ⟨t,ht⟩:=Decoder.together_sound T.ordered T.all h
  cases he:T.row t with
  | none =>
    refine ⟨∅,by simp,?_⟩
    intro s hs _ l
    obtain ⟨i,hi⟩:=T.covers s hs
    exact (T.matchesRow _ _ hi _ _).mp (ht l _ (by intro hi';rw [hi',he] at hi;contradiction))
  | some u =>
    refine ⟨{u},by simp,?_⟩
    intro s hs hn l
    obtain ⟨i,hi⟩:=T.covers s hs
    apply (T.matchesRow _ _ hi _ _).mp
    apply ht
    intro hi'
    rw [hi',he] at hi
    exact hn (mem_singleton.mpr (Option.some.inj hi).symm)
theorem complete [Nonempty I] {E:Finset S} {truth:L→X}
    (few:E.card≤1) (good : ∀ s∈mask,s∉E → ∀ l,A (truth l) s=b l s) :
    ∃ x,T.run=some x:=by
  obtain ⟨t,ht⟩ : ∃ t,∀ i s,T.row i=some s→s∈E→i=t:=by
    by_cases existsBad : ∃ i s,T.row i=some s∧s∈E
    · obtain ⟨i,s,hi,hs⟩:=existsBad
      refine ⟨i,fun j u hj hu => ?_⟩
      have hu':=card_le_one.mp few u hu s hs
      subst u
      exact T.distinct _ _ _ hj hi
    exact ⟨Classical.arbitrary _,fun i s hi hs => False.elim (existsBad ⟨i,s,hi,hs⟩)⟩
  refine Decoder.together_complete T.ordered T.all (x:=truth) (t:=t) ?_
  intro l i hi
  cases he:T.row i with
  | none => exact T.dummy i he _ _
  | some s =>
    exact (T.matchesRow _ _ he _ _).mpr
      (good s (T.contained _ _ he) (fun hs => hi (ht _ _ he hs)) l)
end Table
end Quad.Recovery.Masks
end SourceFrontCheckRows
section SourceFrontCheckStage
namespace Quad.Recovery.Masks.Tri
open Finset Eliminate
set_option autoImplicit false
set_option maxHeartbeats 475000
noncomputable section
variable {K:Type} [Field K] {k g m z n:Nat} {J L:Type}
theorem denotation (a x:V K k):dot a x=action a x:=by
  induction k with
  | zero => simp [dot,action]
  | succ k ih =>
    rw [dot,ih]
    unfold action
    rw [Fin.sum_univ_succ]
abbrev Index (g m:Nat):=Fin g × Fin m
structure Sample (a:Site g→V K k) (obs:L→Site g→K) (mask:Finset (Index g m))
    (raw:Fin k ⊕ J→V K k) (y:L→(Fin k ⊕ J)→K) where
  row:Fin k ⊕ J→Option (Index g m)
  covers : ∀ s∈mask,∃ i,row i=some s
  contained : ∀ i s,row i=some s→s∈mask
  distinct : ∀ i j s,row i=some s→ row j=some s→i=j
  selected : ∀ i s,row i=some s→ raw i=a (point s) ∧ ∀ l,y l i=obs l (point s)
  padded : ∀ i,row i=none→ raw i=0 ∧ ∀ l,y l i=0
variable {a:Site g→V K k} {obs:L→Site g→K} {mask:Finset (Index g m)}
    {raw:Fin k ⊕ J→V K k} {y:L→(Fin k ⊕ J)→K}
    {A:Fin k→V K k} {u:V K k} {B:J→V K k}
theorem Sample.independent (h:Sample a obs mask raw y)
    {v:V K k} {bad:Finset (Site g)} {obs':Site g→K}
    (hc:Conditions a obs' v bad m z n) (hm:z < mask.card) :
    Function.Injective (lin raw):=by
  intro x y' he
  refine hc.distance x y' (mask.map point) ?_ (by rwa [card_map]) ?_
  · intro p hp
    obtain ⟨q,_,rfl⟩:=mem_map.mp hp
    exact q.2.isLt
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_map.mp hp
  obtain ⟨i,hi⟩:=h.covers q hq
  rw [code,code,← (h.selected _ _ hi).1,denotation,denotation]
  exact congrFun he i
variable [DecidableEq J]
def Sample.table (h:Sample a obs mask raw y) (dec:Decomposition raw A u B)
    (hi:Function.Injective (lin raw)) {R:J→V K k}
    (hr:dec.front.Reversed R) (pairs:List (J × L)) (all : ∀ p,p∈pairs)
    (init:J × L) :
    Table K (Fin k ⊕ J) J (V K k) L (Index g m) mask
      (fun x p => code a x (point p)) (fun l p => obs l (point p)) where
  D:=(dec.front.split hi hr).decoder
  y:=y
  pivots:=(List.finRange k).map Sum.inl
  unit:=Sum.inr
  ordered:=(dec.front.split hi hr).ordered _ (by simp)
  pairs:=pairs
  all:=all
  default:=init
  row:=h.row
  covers:=h.covers
  contained:=h.contained
  distinct:=h.distinct
  matchesRow:=by
    intro i s hs x l
    change action (raw i) x=y l i↔_
    rw [(h.selected _ _ hs).1,(h.selected _ _ hs).2,code,denotation]
  dummy:=by
    intro i hi x l
    change action (raw i) x=y l i
    rw [(h.padded i hi).1,(h.padded i hi).2]
    simp [action]
end
end Quad.Recovery.Masks.Tri
end SourceFrontCheckStage
section SourceFrontCheckForward
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
abbrev Buf (K:Type):=Nat→Nat→K
variable {K:Type} [Field K] {k m n i t e p c:Nat}
  {A P Q:Buf K}
theorem below (f:Nat→K) (j:Fin k) :
    ∑ a∈Iio j,f a.val = ∑ a∈range j.val,f a:=by
  refine sum_bij' (fun (a:Fin k) _ => a.val)
    (fun (a:Nat) ha => (⟨a,(mem_range.mp ha).trans j.isLt⟩:Fin k)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp h))
  · exact fun _ h => mem_Iio.mpr (mem_range.mp h)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  exact fun _ _ => rfl
def left (P:Buf K) (p c:Nat):K :=
  if c < p then P p c else if c=p then (P p p)⁻¹ else 0
def done (i t e c:Nat):=min c (if c < e then i else t)
structure Forward (m n i t e:Nat) (A P:Buf K):Prop where
  nz : ∀ p < i,P p p≠0
  top : ∀ p < i,∀ c < n,A p c =
    left P p c + ∑ h∈range c,left P p h * P h c
  bot : ∀ p,i≤p→p < m → ∀ c < n,A p c =
    P p c + ∑ h∈range (done i t e c),P p h * P h c
def Full (k m:Nat) (A:Buf K) :=
  Function.Injective (lin (fun p:Fin m => fun c:Fin k => A p.val c.val))
theorem initial (A:Buf K):Forward m n 0 0 e A A:=by
  constructor
  · intros;lia
  · intros;lia
  intros
  simp [done]
theorem active (h:Forward m n i t e A P) (hfull:Full k m A)
    (hk:k≤n) (hi:i < k) (he:i < e) :
    ∃ p,i≤p∧p < m∧P p i≠0:=by
  by_contra! hx
  let a:=fun r c:Fin k => if c.val≤ i then P r.val c.val else 0
  let b:=fun p:Fin m => fun c:Nat =>
    if c≤ i then (if p.val < i then left P p.val c else P p.val c)
    else A p.val c
  have hz (p:Fin m):b p i=0:=by
    unfold b
    rw [ite_eq_left le_rfl]
    by_cases hp:p.val < i
    · simp [hp,left,show ¬i < p.val by lia,show i≠p.val by lia]
    rw [ite_eq_right hp,hx _ (by lia) p.isLt]
  have hd (p:Fin m) (c:Fin k) :
      A p.val c.val=b p c.val + ∑ j∈Iio c,b p j.val * a j c:=by
    by_cases hc:c.val≤ i
    · have h₀:c.val < n:=by lia
      simp only [a,ite_eq_left hc,below (fun j => b p j * P j c.val) c]
      have hb (j:Nat) (hj:j≤c.val) :
          b p j=if p.val < i then left P p.val j else P p.val j:=by
        unfold b;rw [ite_eq_left (hj.trans hc)]
      rw [hb _ le_rfl]
      by_cases hp:p.val < i
      · rw [ite_eq_left hp,h.top _ hp _ h₀]
        congr 1;apply sum_congr rfl
        intro j hj
        rw [hb j (mem_range.mp hj).le,ite_eq_left hp]
      rw [ite_eq_right hp,h.bot _ (by lia) p.isLt _ h₀,
        show done i t e c.val=c.val by simp [done,show c.val < e by lia,hc]]
      congr 1;apply sum_congr rfl
      intro j hj
      rw [hb j (mem_range.mp hj).le,ite_eq_right hp]
    simp [a,b,hc]
  let v:V K k:=Pi.single (⟨i,hi⟩:Fin k) 1
  let x:=(upper a).symm v
  have h0:lin (fun p:Fin m => fun c:Fin k => A p.val c.val) x =
      lin (fun p:Fin m => fun c:Fin k => A p.val c.val) 0:=by
    rw [map_zero]
    funext p
    change action (fun c:Fin k => A p.val c.val) x=0
    rw [upper_action a (fun c:Fin k => b p c.val) _ (hd p),
        show upper a x=v from LinearEquiv.apply_symm_apply _ _]
    apply sum_eq_zero
    intro j _
    by_cases h':j=⟨i,hi⟩
    · subst j;change b p i * _=0;rw [hz,zero_mul]
    simp [v,h']
  have hzero:=congrArg (upper a) (hfull h0)
  change upper a ((upper a).symm v)=_ at hzero
  rw [LinearEquiv.apply_symm_apply,map_zero] at hzero
  have hbad:=congrFun hzero ⟨i,hi⟩
  simp [v] at hbad
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckForward
section SourceFrontCheckPromote
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
theorem left_sum (P:Buf K) (p c:Nat) :
    left P p c + ∑ h∈range c,left P p h * P h c =
      (if c≤p then left P p c else (P p p)⁻¹ * P p c) +
      ∑ h∈range (min p c),P p h * P h c:=by
  by_cases hp:c≤p
  · rw [ite_eq_left hp,min_eq_right hp]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [left,ite_eq_left ((mem_range.mp hj).trans_le hp)]
  rw [ite_eq_right hp,min_eq_left (by omega)]
  have hh:(∑ h∈range c,left P p h * P h c) =
      ∑ h∈range (p+1),left P p h * P h c:=by
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro j _ hj
    simp only [mem_range] at hj
    simp [left,show ¬j < p by omega,show j≠p by omega]
  rw [hh,sum_range_succ,show left P p c=0 by
    simp [left,show ¬c < p by omega,show c≠p by omega],zero_add,add_comm,
    show left P p p=(P p p)⁻¹ by simp [left]]
  congr 1;apply sum_congr rfl
  intro j hj
  rw [left,ite_eq_left (mem_range.mp hj)]
structure Pivot (m n i t e:Nat) (P Q:Buf K):Prop where
  nz:P i i≠0
  prev : ∀ p < i,∀ c < n,Q p c=P p c
  diag:Q i i=(P i i)⁻¹
  same : ∀ p,i≤p→p < m → ∀ c < i,Q p c=P p c
  inside : ∀ c,i < c→c < e→Q i c=P i c * (P i i)⁻¹
  right : ∀ c,e≤c→c < n→Q i c =
    (P i c - ∑ h∈Ico t i,P i h * P h c) * (P i i)⁻¹
  elim : ∀ p,i < p→p < m → ∀ c,i < c→c < e→Q p c=P p c - P p i * Q i c
  keep : ∀ p,i < p→p < m → ∀ c,(c=i∨e≤c)→c < n→Q p c=P p c
theorem previous (h:Forward m n i t e A P) (hp:p < i) (hi:i≤n)
    (he : ∀ r < i,∀ c < n,Q r c=P r c) (hc:c < n) :
    A p c=left Q p c + ∑ j∈range c,left Q p j * Q j c:=by
  rw [h.top p hp c hc,left_sum,left_sum,he _ hp p (by lia),he _ hp _ hc]
  unfold left
  rw [he _ hp _ hc,he _ hp p (by lia)]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [he _ hp j (by lia),he j (by lia) _ hc]
theorem promote (h:Forward m n i t e A P) (u:Pivot m n i t e P Q)
    (hm:i < m) (ht:t≤ i) (hi:i < e) (he:e≤n) (hc:c < n) :
    A i c=left Q i c + ∑ j∈range c,left Q i j * Q j c:=by
  have hs:(∑ j∈range (min i c),Q i j * Q j c) =
      ∑ j∈range (min i c),P i j * P j c:=by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [u.same i le_rfl hm j (by lia),u.prev j (by lia) _ hc]
  rw [left_sum,hs,h.bot i le_rfl hm c hc]
  by_cases h₀:c < i
  · simp [h₀,left,done,show c < e by lia,show c≤ i by lia,u.same i le_rfl hm _ h₀]
  by_cases h₁:c=i
  · subst c;simp [done,hi,left,u.diag]
  rw [ite_eq_right (by lia : ¬c≤ i),min_eq_left (by lia),u.diag,inv_inv]
  by_cases h₂:c < e
  · rw [u.inside c (by lia) h₂,show done i t e c=i by simp [done,h₂,show i≤c by lia],
      mul_comm (P i i),mul_assoc,inv_mul_cancel₀ u.nz,mul_one]
  rw [u.right c (by lia) hc,show done i t e c=t by simp [done,h₂,show t≤c by lia],
    mul_comm (P i i),mul_assoc,inv_mul_cancel₀ u.nz,mul_one,sum_Ico_eq_sub _ ht]
  abel
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckPromote
section SourceFrontCheckElimStep
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
theorem eliminate (h:Forward m n i t e A P) (u:Pivot m n i t e P Q)
    (ht:t≤ i) (hi:i < e) (he:e≤n)
    (hp:i < p) (hm:p < m) (hc:c < n) :
    A p c=Q p c + ∑ j∈range (done (i+1) t e c),Q p j * Q j c:=by
  have hd:done i t e c≤ i:=by unfold done;split <;> lia
  have hs:(∑ j∈range (done i t e c),Q p j * Q j c) =
      ∑ j∈range (done i t e c),P p j * P j c:=by
    refine sum_congr rfl (fun j hj => ?_)
    have h':=(mem_range.mp hj).trans_le hd
    rw [u.same p hp.le hm j h',u.prev j h' c hc]
  rw [h.bot p hp.le hm c hc,← hs]
  by_cases h₁:c < i
  · rw [u.same p hp.le hm c h₁,
      show done (i+1) t e c=done i t e c by unfold done;split <;> lia]
  by_cases h₂:c=i∨e≤c
  · rw [u.keep p hp hm c h₂ hc,
      show done (i+1) t e c=done i t e c by unfold done;split <;> lia]
  rw [u.elim p hp hm c (by lia) (by lia),
    show done (i+1) t e c=i+1 by simp [done,show c < e by lia,show i+1≤c by lia],
    show done i t e c=i by simp [done,show c < e by lia,show i≤c by lia],
    sum_range_succ,u.keep p hp hm i (Or.inl rfl) (by lia)]
  abel
theorem advance (h:Forward m n i t e A P) (u:Pivot m n i t e P Q)
    (hm:i < m) (ht:t≤ i) (hi:i < e) (he:e≤n) :
    Forward m n (i+1) t e A Q:=by
  constructor
  · intro p hp
    by_cases h':p=i
    · subst p;rw [u.diag];exact inv_ne_zero u.nz
    rw [u.prev p (by lia) p (by lia)]; exact h.nz p (by lia)
  · intro p hp c hc
    by_cases h':p=i
    · subst p; exact promote h u hm ht hi he hc
    exact previous h (by lia) (by lia) u.prev hc
  exact fun _ hp hm₁ _ hc => eliminate h u ht hi he hp hm₁ hc
structure Trailing (m n t e:Nat) (P Q:Buf K):Prop where
  above : ∀ p < e,∀ c < n,Q p c=P p c
  before : ∀ p,e≤p→p < m → ∀ c < e,Q p c=P p c
  after : ∀ p,e≤p→p < m → ∀ c,e≤c→c < n →
    Q p c=P p c - ∑ j∈Ico t e,P p j * P j c
theorem finish (h:Forward m n e t e A P) (u:Trailing m n t e P Q)
    (ht:t≤e) (he:e≤n) (next:Nat) :
    Forward m n e e next A Q:=by
  constructor
  · intro p hp;rw [u.above _ hp p (by lia)];exact h.nz _ hp
  · intro p hp c hc; exact previous h hp he u.above hc
  intro p hp hm c hc
  have hs:(∑ j∈range (min c e),Q p j * Q j c) =
      ∑ j∈range (min c e),P p j * P j c:=by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [u.before p hp hm j (by lia),u.above j (by lia) c hc]
  rw [show done e e next c=min c e by simp [done],hs,h.bot p hp hm c hc]
  by_cases h':c < e
  · simp [done,h',u.before p hp hm c h']
  rw [u.after p hp hm c (by lia) hc,min_eq_right (by lia),
    show done e t e c=t by simp [done,h',show t≤c by lia],sum_Ico_eq_sub _ ht]
  abel
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckElimStep
section SourceFrontCheckExchange
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
variable {j:Nat}
def exchange (i j:Nat) (A:Buf K):Buf K:=fun p => A (Equiv.swap i j p)
theorem exchanged (h:Forward m n i t e A P)
    (hn:i≤n) (ht:t≤ i) (hj:i≤j) (hm:j < m)
    (hs : ∀ r < m,∀ c < n,Q r c=exchange i j P r c) :
    Forward m n i t e (exchange i j A) Q:=by
  have hp (r:Nat) (hr:r < i):Equiv.swap i j r=r :=
    Equiv.swap_apply_of_ne_of_ne (by lia) (by lia)
  have hq (r:Nat) (hr:r < i) (c:Nat) (hc:c < n):Q r c=P r c:=by
    rw [hs r (by lia) _ hc,exchange,hp _ hr]
  constructor
  · intro r hr
    by_cases hn:r < n
    · rw [hq _ hr _ hn];exact h.nz _ hr
    exfalso;lia
  · intro r hr c hc
    rw [exchange,hp _ hr]
    exact previous h hr (by lia) hq hc
  intro r hr hm' c hc
  have hs':i≤Equiv.swap i j r∧Equiv.swap i j r < m:=by
    by_cases hi:r=i
    · subst r;simp [hj,hm]
    by_cases hj':r=j
    · subst r;simp;lia
    rw [Equiv.swap_apply_of_ne_of_ne hi hj'];lia
  rw [exchange,h.bot _ hs'.1 hs'.2 c hc,hs r hm' c hc,exchange]
  congr 1
  apply sum_congr rfl
  intro l hl
  have hd:done i t e c≤ i:=by unfold done;split <;> lia
  have h₁:=(mem_range.mp hl).trans_le hd
  rw [hq _ h₁ c hc,hs r hm' l (by lia),exchange]
theorem full_swapped (h:Full k m A) (hj:i≤j) (hm:j < m) :
    Full k m (exchange i j A):=by
  intro x y he
  apply h
  funext p
  have h':Equiv.swap i j p.val < m:=by
    by_cases hi:p.val=i
    · rw [hi,Equiv.swap_apply_left];exact hm
    by_cases hj':p.val=j
    · rw [hj',Equiv.swap_apply_right];lia
    rw [Equiv.swap_apply_of_ne_of_ne hi hj'];exact p.isLt
  have hh:=congrFun he ⟨_,h'⟩
  change action (fun c:Fin k => A (Equiv.swap i j (Equiv.swap i j p.val)) c.val) x =
    action (fun c:Fin k => A (Equiv.swap i j (Equiv.swap i j p.val)) c.val) y at hh
  rw [Equiv.swap_apply_self] at hh
  exact hh
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckExchange
section SourceFrontCheckFinishForward
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
variable {r:Nat}
def raw (A:Buf K) (k r:Nat):Fin k ⊕ Fin r→V K k
  | .inl j => fun c => A j.val c.val
  | .inr j => fun c => A (k+j.val) c.val
def rhs (A:Buf K) (k r c:Nat):Fin k ⊕ Fin r→K
  | .inl j => A j.val (k+c)
  | .inr j => A (k+j.val) (k+c)
def central (P:Buf K) (k:Nat):Fin k→V K k:=fun j c => P j.val c.val
def diag (P:Buf K) (k:Nat):V K k:=fun j => (P j.val j.val)⁻¹
def rest (P:Buf K) (k r:Nat):Fin r→V K k:=fun j c => P (k+j.val) c.val
def y (P:Buf K) (k c:Nat):V K k:=fun j => P j.val (k+c)
theorem full_to_raw (h:Full k (k+r) A) :
    Function.Injective (lin (raw A k r)):=by
  intro x z he
  apply h
  funext p
  by_cases hp:p.val < k
  · exact congrFun he (.inl ⟨_,hp⟩)
  have ht:=congrFun he (.inr ⟨p.val-k,by omega⟩)
  change action (fun c:Fin k => A (k+(p.val-k)) c.val) x =
      action (fun c:Fin k => A (k+(p.val-k)) c.val) z at ht
  rw [show k+(p.val-k)=p.val by omega] at ht
  exact ht
variable (h:Forward (k+r) (k+32) k k e A P)
include h
theorem complete :
    Decomposition (raw A k r) (central P k) (diag P k) (rest P k r):=by
  constructor
  · intro j p
    have hl (c:Fin k):pivotRow (central P k) (diag P k) j c=left P j.val c.val:=by
      simp only [pivotRow,central,diag,left,Fin.lt_def,Fin.ext_iff]
    simp only [hl,raw,central,below (fun i => left P j.val i * P i p.val) p]
    exact h.top _ j.isLt _ (by omega)
  · intro j p
    simp only [raw,rest,central,below (fun i => P (k+j.val) i * P i p.val) p]
    rw [h.bot (k+j.val) (by omega) (by omega) _ (by omega)]
    simp [done,p.isLt.le]
  intro i hi
  exact (inv_ne_zero (h.nz i i.isLt) hi).elim
theorem solve_top (c:Nat) (hc:c < 32) (hfull:Full k (k+r) A) :
    y P k c=(lower (central P k) (diag P k)
      ((complete h).front.full (full_to_raw hfull))).symm
        (Factors.top K (Fin k) (Fin r) (rhs A k r c)):=by
  apply ((complete h).front.forward_eq (full_to_raw hfull))
  intro j
  change P j.val (k+c) =
    (A j.val (k+c) - ∑ a∈Iio j,P j.val a.val * P a.val (k+c)) * ((P j.val j.val)⁻¹)⁻¹
  rw [below (fun a => P j.val a * P a (k+c)) j,h.top _ j.isLt _ (by lia),
    left_sum,min_eq_left (by lia),ite_eq_right (by lia : ¬k+c≤j.val),add_sub_cancel_right,
    inv_inv,mul_comm,← mul_assoc,mul_inv_cancel₀ (h.nz _ j.isLt),one_mul]
theorem solve_residual (c:Nat) (hc:c < 32) (hfull:Full k (k+r) A)
    {R:Fin r→V K k} (hr:(complete h).front.Reversed R) :
    ((complete h).front.split (full_to_raw hfull) hr).decoder.test (rhs A k r c) =
      fun j => P (k+j.val) (k+c):=by
  let F:=(complete h).front.split (full_to_raw hfull) hr
  let topY:=Factors.top K (Fin k) (Fin r) (rhs A k r c)
  have hv:F.L.symm topY=y P k c:=(solve_top h c hc hfull).symm
  funext j
  change A (k+j.val) (k+c) - F.R topY j=_
  rw [F.parity,hv]
  change A (k+j.val) (k+c) - ∑ l:Fin k,P (k+j.val) l.val * P l.val (k+c)=_
  rw [Fin.sum_univ_eq_sum_range (fun l => P (k+j.val) l * P l (k+c)) k,
    h.bot _ (by lia) (by lia) _ (by lia),show done k k e (k+c)=k by simp [done],
    add_sub_cancel_right]
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckFinishForward
section SourceFrontCheckReverse
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
variable {r:Nat} {R:Buf K}
theorem above (f:Nat→K) (j:Fin k) :
    ∑ a∈Ioi j,f a.val = ∑ a∈Ico (j.val+1) k,f a:=by
  refine sum_bij' (fun (a:Fin k) _ => a.val)
    (fun (a:Nat) ha => (⟨a,(mem_Ico.mp ha).2⟩:Fin k)) ?_ ?_ ?_ ?_ ?_
  · exact fun a h => mem_Ico.mpr ⟨Fin.lt_def.mp (mem_Ioi.mp h),a.isLt⟩
  · exact fun _ h => mem_Ioi.mpr (mem_Ico.mp h).1
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  exact fun _ _ => rfl
structure Reverse (k r i t e:Nat) (P Q:Buf K):Prop where
  top : ∀ p < k,∀ c < k+32,Q p c=P p c
  rhs : ∀ p,k≤p→p < k+r → ∀ c,k≤c→c < k+32→Q p c=P p c
  after : ∀ p,k≤p→p < k+r → ∀ c,i≤c→c < k →
    Q p c=(P p c - ∑ j∈Ico (c+1) k,Q p j * P j c) * P c c
  before : ∀ p,k≤p→p < k+r → ∀ c < i,
    Q p c=P p c - ∑ j∈Ico (if t≤c then i else e) k,Q p j * P j c
theorem reverse_start (P:Buf K):Reverse k r k t k P P:=by
  constructor
  · intros;rfl
  · intros;rfl
  · intros;lia
  intros;simp
structure Scale (k r i t:Nat) (Q R:Buf K):Prop where
  same : ∀ p < k+r,∀ c < k+32,p < k∨c < t∨i < c→R p c=Q p c
  diag : ∀ p,k≤p→p < k+r→R p i=Q p i * Q i i
  step : ∀ p,k≤p→p < k+r → ∀ c,t≤c→c < i →
    R p c=Q p c - R p i * Q i c
theorem reverse_step (h:Reverse k r (i+1) t e P Q) (u:Scale k r i t Q R)
    (ht:t≤ i) (hi:i < e) (he:e≤k):Reverse k r i t e P R:=by
  have hs (p:Nat) (hp:p < k+r) (c:Nat) (l:Nat) (hl:i < l) :
      (∑ j∈Ico l k,R p j * P j c) = ∑ j∈Ico l k,Q p j * P j c:=by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [u.same p hp j (by lia) (by lia)]
  constructor
  · intro p hp c hc
    rw [u.same p (by lia) c hc (by lia),h.top p hp c hc]
  · intro p hp hm c hc hn
    rw [u.same p hm c hn (by lia),h.rhs p hp hm c hc hn]
  · intro p hp hm c hc hn
    rw [hs p hm c (c+1) (by lia)]
    by_cases hz:c=i
    · subst c
      rw [u.diag p hp hm,h.top i (by lia) i (by lia),
        h.before p hp hm i (by lia),ite_eq_left ht]
    rw [u.same p hm c (by lia) (by lia),h.after p hp hm c (by lia) hn]
  intro p hp hm c hc
  by_cases hc':t≤c
  · rw [ite_eq_left hc',u.step p hp hm c hc' hc,h.top i (by lia) c (by lia),
      h.before p hp hm c (by lia),ite_eq_left hc',sum_Ico_eq_sub _ (by lia:i≤k),
      sum_Ico_eq_sub _ (by lia:i+1≤k),sum_range_succ]
    have hh:=hs p hm c (i+1) (by lia)
    rw [sum_Ico_eq_sub _ (by lia:i+1≤k),sum_Ico_eq_sub _ (by lia:i+1≤k),
      sum_range_succ,sum_range_succ] at hh
    linear_combination hh
  rw [ite_eq_right hc',hs p hm c e hi,u.same p hm c (by lia) (by lia),
    h.before p hp hm c (by lia),ite_eq_right hc']
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckReverse
section SourceFrontCheckReverseDone
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
variable {r:Nat} {R:Buf K}
structure Leading (k r t e:Nat) (Q R:Buf K):Prop where
  same : ∀ p < k+r,∀ c < k+32,p < k∨t≤c→R p c=Q p c
  step : ∀ p,k≤p→p < k+r → ∀ c < t,
    R p c=Q p c - ∑ j∈Ico t e,Q p j * Q j c
theorem reverse_finish (h:Reverse k r t t e P Q) (u:Leading k r t e Q R)
    (ht:t≤e) (he:e≤k) (next:Nat):Reverse k r t next t P R:=by
  have hs (p:Nat) (hp:p < k+r) (c l:Nat) (hl:t≤l) :
      (∑ j∈Ico l k,R p j * P j c) = ∑ j∈Ico l k,Q p j * P j c:=by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [u.same p hp j (by lia) (by lia)]
  constructor
  · intro p hp c hc
    rw [u.same p (by lia) c hc (by lia),h.top p hp c hc]
  · intro p hp hm c hc hn
    rw [u.same p hm c hn (by lia),h.rhs p hp hm c hc hn]
  · intro p hp hm c hc hn
    rw [u.same p hm c (by lia) (by lia),hs p hm c (c+1) (by lia),h.after p hp hm c hc hn]
  intro p hp hm c hc
  have hh:(∑ j∈Ico t e,Q p j * Q j c) = ∑ j∈Ico t e,Q p j * P j c:=by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [h.top j (by lia) c (by lia)]
  rw [show (if next≤c then t else t)=t by simp,
    hs p hm c t le_rfl,u.step p hp hm c hc,hh,h.before p hp hm c hc,
    ite_eq_right (by lia : ¬t≤c),sum_Ico_eq_sub _ he,sum_Ico_eq_sub _ ht,
    sum_Ico_eq_sub _ (ht.trans he)]
  abel
theorem split_ready (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) :
    (complete h).front.Reversed (rest Q k r):=by
  intro j p
  change Q (k+j.val) p.val=(P (k+j.val) p.val -
    ∑ l∈Ioi p,Q (k+j.val) l.val * P l.val p.val) * ((P p.val p.val)⁻¹)⁻¹
  rw [above (fun l => Q (k+j.val) l * P l p.val) p,inv_inv,
    hr.after _ (by lia) (by lia) p (by lia) p.isLt]
theorem obtained_residual (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A)
    (c:Nat) (hc:c < 32) :
    ((complete h).front.split (full_to_raw hfull) (split_ready h hr)).decoder.test (rhs A k r c) =
      fun j => Q (k+j.val) (k+c):=by
  rw [solve_residual h c hc hfull]
  funext j
  exact (hr.rhs _ (by lia) (by lia) _ (by lia) (by lia)).symm
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckReverseDone
section SourceFrontCheckRepair
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
variable {r:Nat}
def errorIndex (z:Fin k ⊕ Fin r):Nat :=
  match z with
  | .inl p => p.val
  | .inr _ => k
structure Repaired (k r:Nat) (Q X:Buf K) (z:Fin k ⊕ Fin r)
    (u amp:Nat→K):Prop where
  propagate : ∀ p < k,u p=((if p=errorIndex z then 1 else 0) -
    ∑ l∈range p,Q p l * u l) * Q p p
  solve : ∀ p < k,∀ c < 32,X p c=Q p (k+c) - amp c * u p -
    ∑ l∈Ico (p+1) k,Q p l * X l c
variable {z:Fin k ⊕ Fin r} {X:Buf K} {u amp:Nat→K}
def factors (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A) :=
  (complete h).front.split (full_to_raw hfull) (split_ready h hr)
theorem impulse (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A)
    (hh:Repaired k r Q X z u amp) :
    (fun a:Fin k => u a.val)=(factors h hr hfull).propagated z:=by
  apply (complete h).front.forward_eq (full_to_raw hfull)
  intro j
  have he:(Factors.top K (Fin k) (Fin r) (Pi.single z 1)) j =
      if j.val=errorIndex z then 1 else 0:=by
    change (Pi.single z 1:(Fin k ⊕ Fin r)→K) (.inl j)=_
    cases z with
    | inl v =>
      by_cases hj:j=v
      · subst j;simp [errorIndex]
      simp [hj,errorIndex,show j.val≠v.val from fun he => hj (Fin.ext he)]
    | inr v => simp [errorIndex,j.isLt.ne]
  rw [he]
  change u j.val=((if j.val=errorIndex z then 1 else 0) -
    ∑ v∈Iio j,P j.val v.val * u v.val) * ((P j.val j.val)⁻¹)⁻¹
  rw [hh.propagate j j.isLt,below (fun v => P j.val v * u v) j,inv_inv,hr.top _ j.isLt _ (by omega)]
  congr 2
  apply sum_congr rfl
  intro l hl
  rw [hr.top _ j.isLt l (by rw [mem_range] at hl;omega)]
theorem computed (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A)
    (hh:Repaired k r Q X z u amp) (hc:c < 32) :
    (fun p:Fin k => X p.val c) =
    (factors h hr hfull).decoder.read (rhs A k r c - amp c • Pi.single z 1):=by
  rw [Factors.corrected,← impulse h hr hfull hh]
  let topY:=Factors.top K (Fin k) (Fin r) (rhs A k r c)
  have ht:(factors h hr hfull).L.symm topY=y P k c:=(solve_top h c hc hfull).symm
  rw [ht]
  apply (complete h).front.backward_eq
  intro j
  change X j.val c=P j.val (k+c) - amp c * u j.val -
    ∑ v∈Ioi j,P j.val v.val * X v.val c
  rw [hh.solve j j.isLt c hc,above (fun v => P j.val v * X v c) j,hr.top _ j.isLt _ (by omega)]
  congr 1
  apply sum_congr rfl
  intro l hl
  rw [hr.top _ j.isLt l (by rw [mem_Ico] at hl;omega)]
def col (Q:Buf K) (z:Fin k ⊕ Fin r) (j:Fin r):K :=
  match z with
  | .inl a => Q (k+j.val) a.val
  | .inr b => if j=b then 1 else 0
theorem col_eq (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A)
    (hchar : ∀ x:K,-x=x) (z:Fin k ⊕ Fin r) (j:Fin r) :
    (factors h hr hfull).decoder.column z j=col Q z j:=by
  cases z with
  | inl p =>
    rw [Factors.pivot_col,Pi.neg_apply,hchar]
    change (∑ l:Fin k,Q (k+j.val) l.val * (Pi.single p 1:Fin k→K) l)=Q (k+j.val) p.val
    simp [Pi.single_apply]
  | inr b =>
    rw [Factors.unit_col]
    simp [col,Pi.single_apply]
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckRepair
section SourceFrontCheckCandidate
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
variable {r:Nat} {z:Fin k ⊕ Fin r}
    {a:Fin 32} {d:Fin r} {amp u:Nat→K} {X:Buf K}
def received (A:Buf K) (k r:Nat):Fin 32→(Fin k ⊕ Fin r)→K :=
  fun c => rhs A k r c.val
def matching (Q:Buf K) (a:Fin 32) (d:Fin r) (z:Fin k ⊕ Fin r) :=
  col Q z d≠0 ∧ ∀ j:Fin r,
    Q (k+j.val) (k+a.val) * col Q z d=Q (k+d.val) (k+a.val) * col Q z j
structure Choice (Q:Buf K) (a:Fin 32) (d:Fin r) (z:Fin k ⊕ Fin r)
    (amp:Nat→K):Prop where
  nz : ∀ l < 32,∀ j < r,Q (k+j) (k+l)≠0→Q (k+d.val) (k+a.val)≠0
  result:matching Q a d z∨(z = .inr d ∧ ∀ p:Fin k,¬ matching Q a d (.inl p))
  norm : ∀ l < 32,amp l=Q (k+d.val) (k+l) * (col Q z d)⁻¹
def matchesAll (Q:Buf K) (z:Fin k ⊕ Fin r) (amp:Nat→K) :=
  ∀ l < 32,∀ j:Fin r,Q (k+j.val) (k+l)=amp l * col Q z j
variable (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A)
    (hchar : ∀ x:K,-x=x) (hc:Choice Q a d z amp)
include h hr hfull hchar hc
theorem chosen :
    (factors h hr hfull).decoder.Located (received A k r) a d z:=by
  have hu:col Q z d≠0:=by
    rcases hc.result with h'|⟨rfl,_⟩
    · exact h'.1
    simp [col]
  constructor
  · intro l j
    simp only [received,factors,obtained_residual h hr hfull _ l.isLt,obtained_residual h hr hfull _ a.isLt]
    exact hc.nz _ l.isLt _ j.isLt
  · rw [col_eq h hr hfull hchar];exact hu
  intro v hn hm
  rw [col_eq h hr hfull hchar] at hn
  simp only [col_eq h hr hfull hchar] at hm ⊢
  simp only [received,factors,obtained_residual h hr hfull _ a.isLt] at hm ⊢
  rcases hc.result with hs|⟨rfl,hx⟩
  · exact hs.2
  cases v with
  | inl p => exact False.elim (hx p ⟨hn,hm⟩)
  | inr j =>
    by_cases hej:d=j
    · subst j;exact hm
    simp [col,hej] at hn
theorem agrees:matchesAll Q z amp↔(factors h hr hfull).decoder.consistent (received A k r) d z:=by
  have hn:=(chosen h hr hfull hchar hc).usable
  rw [col_eq h hr hfull hchar] at hn
  have he (l:Fin 32) (j:Fin r) :
      (factors h hr hfull).decoder.test (received A k r l) j=Q (k+j.val) (k+l.val) :=
    congrFun (obtained_residual h hr hfull l.val l.isLt) j
  simp only [Decoder.consistent,col_eq h hr hfull hchar,he]
  constructor
  · intro hs l j
    rw [hs _ l.isLt j,hc.norm _ l.isLt,← div_eq_mul_inv,div_mul_eq_mul_div,div_mul_cancel₀ _ hn]
  intro ht l hl j
  rw [hc.norm _ hl,← div_eq_mul_inv,div_mul_eq_mul_div]
  exact (eq_div_iff hn).mpr (ht ⟨l,hl⟩ j)
theorem candidate (hh:Repaired k r Q X z u amp) (ok:matchesAll Q z amp) :
    ∀ l:Fin 32,∀ p,p≠z→(lin (raw A k r)) (fun j => X j.val l.val) p =
      received A k r l p:=by
  intro l p hp
  rw [computed h hr hfull hh l.isLt,hc.norm _ l.isLt]
  have he:=Decoder.joint_sound (chosen h hr hfull hchar hc)
    ((agrees h hr hfull hchar hc).mp ok) l p hp
  unfold Decoder.recovered at he
  have hs:(factors h hr hfull).decoder.test (received A k r l) d =
      Q (k+d.val) (k+l.val):=congrFun (obtained_residual h hr hfull l.val l.isLt) d
  rw [hs,col_eq h hr hfull hchar,div_eq_mul_inv] at he
  exact he
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckCandidate
section SourceFrontCheckChosenMask
namespace Quad.Recovery.Masks.Tri.Block
open Finset
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
variable {K:Type} [Field K] {k m n i t e p c:Nat} {A P Q:Buf K}
open Eliminate
variable {r g b zc:Nat} {z:Fin k ⊕ Fin r}
    {a:Fin 32} {d:Fin r} {amp u:Nat→K} {X:Buf K}
    {C:Site g→V K k} {obs:Fin 32→Site g→K} {mask bad:Finset (Index g b)}
    {truth:Fin 32→V K k}
variable (h:Forward (k+r) (k+32) k k e A P)
    (hr:Reverse k r 0 t i P Q) (hfull:Full k (k+r) A)
    (hchar : ∀ x:K,-x=x) (hc:Choice Q a d z amp)
    (sample:Sample C obs mask (raw A k r) (received A k r))
    (valid : ∀ s∈mask,s∉bad → ∀ l,code C (truth l) (point s)=obs l (point s))
include h hr hfull hchar hc sample valid
theorem complete_mask (few:(mask∩bad).card≤1):matchesAll Q z amp:=by
  have hx : ∃ j,∀ p s,sample.row p=some s→s∈bad→p=j:=by
    by_cases hb : ∃ p s,sample.row p=some s∧s∈bad
    · obtain ⟨p,s,hp,hs⟩:=hb
      refine ⟨p,fun i s' hi h' => ?_⟩
      have he:=card_le_one.mp few s' (mem_inter.mpr ⟨sample.contained i s' hi,h'⟩)
        s (mem_inter.mpr ⟨sample.contained p s hp,hs⟩)
      subst s'
      exact sample.distinct _ _ _ hi hp
    exact ⟨.inr d,fun p s hs he => False.elim (hb ⟨p,s,hs,he⟩)⟩
  obtain ⟨j,hj⟩:=hx
  apply (agrees h hr hfull hchar hc).mpr
  apply Decoder.joint_complete (chosen h hr hfull hchar hc) (x:=truth) (i:=j)
  intro l p hp
  change action (raw A k r p) (truth l)=received A k r l p
  cases he:sample.row p with
  | none => rw [(sample.padded _ he).1,(sample.padded _ he).2];simp [action]
  | some s =>
    rw [(sample.selected _ _ he).1,(sample.selected _ _ he).2,← denotation]
    exact valid s (sample.contained _ _ he) (fun hb => hp (hj _ _ he hb)) l
theorem correct_mask (l:Fin 32) (hh:Repaired k r Q X z u amp) (ok:matchesAll Q z amp)
    (enough:zc + bad.card + 1 < mask.card)
    (unique : ∀ x (S:Finset (Index g b)),zc < S.card →
      (∀ s∈S,code C x (point s)=code C (truth l) (point s))→x=truth l) :
    (fun j:Fin k => X j.val l.val)=truth l:=by
  let ex:=(sample.row z).toFinset
  have he:ex.card≤1:=by unfold ex;cases sample.row z <;> simp
  apply unique _ (mask \ (bad∪ex))
  · have:=le_card_sdiff (bad∪ex) mask
    have:=card_union_le bad ex
    omega
  intro s hs
  obtain ⟨h₁,h₂⟩:=mem_sdiff.mp hs
  obtain ⟨p,hp⟩:=sample.covers s h₁
  have hn:p≠z:=by
    intro he';subst p
    apply h₂
    apply mem_union_right
    simp [ex,hp]
  have hd:=candidate h hr hfull hchar hc hh ok l p hn
  change action (raw A k r p) (fun j => X j.val l.val)=_ at hd
  rw [(sample.selected _ _ hp).1,(sample.selected _ _ hp).2,← denotation] at hd
  exact hd.trans (valid s h₁ (fun h' => h₂ (mem_union_left _ h')) l).symm
end
end Quad.Recovery.Masks.Tri.Block
end SourceFrontCheckChosenMask
section SourceFrontCheckPivotExchange
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Tasks.OuterSetup.Geometry.EC
open Quad.Recovery.Masks.Tri.Block
variable {a b:Nat} {t:St}
theorem swap_pre (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord a) (hq:rd s.M 1130=toWord b) :
    let N:=(semXIR I Last.z41.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord a∧rd N 1135=toWord b ∧
    ∀ j,j≠1131→j≠1135→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z41,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z41,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hp,hq]
  all_goals simp [XOp.eval]
def row (w p:Nat):=work + p*w
def cell (w p c:Nat):=row w p+c
noncomputable def buf (M:Mem) (w:Nat):Buf K:=fun p c => scalar (rd M (cell w p c))
theorem skip_cell (hi:i≠j) (hc:p < w) :
    cell w i p < row w j∨row w j + w≤cell w i p:=by
  unfold cell row
  rcases Nat.lt_or_gt_of_ne hi with h|h
  · have h₀:=Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at h₀
    omega
  have h₀:=Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at h₀
  omega
theorem swap_cells (h:Swapped M (row w i) (row w j) w t) (hc:d < w) :
    buf t.M w p d=exchange i j (buf M w) p d:=by
  unfold exchange
  by_cases h₁:p=i
  · subst p;rw [Equiv.swap_apply_left];exact congrArg scalar (h.first d hc)
  by_cases h₂:p=j
  · subst p;rw [Equiv.swap_apply_right];exact congrArg scalar (h.second d hc)
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have h₃:65536≤cell w p d:=by unfold cell row work;lia
  exact congrArg scalar (h.frame _ (by unfold safePair lowSafe;lia)
    (by lia) (skip_cell h₁ hc) (skip_cell h₂ hc))
theorem swap_ends (h:Swapped M (row w i) (row w j) w t) (hi:i < m) (hj:j < m)
    (hp:untouched p) (hd:p < work∨work + m*w≤p):rd t.M p=rd M p:=by
  have h₁:=Nat.mul_le_mul_right w hi
  have h₂:=Nat.mul_le_mul_right w hj
  rw [Nat.succ_mul] at h₁ h₂
  unfold untouched at hp
  exact h.frame _ (by unfold safePair lowSafe;lia) (by lia)
    (by unfold row;lia) (by unfold row;lia)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotExchange
section SourceFrontCheckPivotMove
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {N:Mem} {e t:Nat} {A:Buf K}
attribute [local irreducible] semXIR
def pickRows (m w:Nat):=XIR.seq (search m) (swapRows w)
structure Exchange (M N:Mem) (w m i j:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  bound:i≤j∧j < m
  diag:buf N w i i≠0
  table : ∀ p < m,∀ c < w,buf N w p c=exchange i j (buf M w) p c
  frame : ∀ p,untouched p→(p < work∨work + m*w≤p)→ rd N p=rd M p
theorem found_entry (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord (row w i)) (hi:rd s.M 1123=toWord i)
    (hm:rd s.M 1107=toWord m) (hw:rd s.M 1103=toWord w)
    (one:rd s.M 1101=1) (max:rd s.M 1100=0xffffffffffffffff)
    (he:i < m) (hn:i < w) (hm':m < 2^34) (hu:work + m*w≤2^34)
    (hnz : ∃ j,i≤j∧j < m∧buf s.M w j i≠0) :
    ∃ j,Exchange s.M (semXIR I (pickRows m w) s).M w m i j:=by
  have hn' : ∃ j < m-i,rd s.M (row w i+j*w+i)≠0:=by
    obtain ⟨j,hj,h₁,h₂⟩:=hnz
    refine ⟨j-i,by lia,fun hz => h₂ ?_⟩
    have h₃:row w i+(j-i)*w+i=cell w j i:=by
      unfold cell row
      rw [add_assoc work,← add_mul,Nat.add_sub_of_le hj]
    rw [h₃] at hz
    rw [buf,hz,scalar_zero]
  have hsum:row w i+(m-i)*w=work + m*w:=by
    rw [row,add_assoc,← add_mul,Nat.add_sub_of_le he.le]
  obtain ⟨h₁,h₂,hf,p,h₃,h₄,h₅⟩:=found I hv hs hp hi hm hw he (by lia)
    (by unfold row work;lia) (by rw [hsum];lia) hn'
  have hrow:row w i+p*w=row w (i+p):=by rw [row,row,add_mul,add_assoc]
  rw [hrow] at h₄ h₅
  obtain ⟨ha,hb,hc,hd,hg⟩:=swap_pre I h₁ h₂ ((hf 1122 (by unfold untouched;decide)).trans hp) h₄
  have endrow (j:Nat) (hj:j < m):row w j+w≤2^34:=by
    have h:=Nat.mul_le_mul_right w hj
    rw [Nat.succ_mul] at h
    unfold row;lia
  have sep:row w i=row w (i+p)∨row w i+w≤row w (i+p):=by
    rcases Nat.eq_zero_or_pos p with h|h
    · subst p;exact Or.inl rfl
    have h':=Nat.mul_le_mul_right w (show i+1≤ i+p by lia)
    rw [Nat.succ_mul] at h'
    unfold row;lia
  have hpair:=swap_run I ha hb (by unfold row work;lia) (by unfold row work;lia)
    (endrow i he) (endrow (i+p) (by lia)) hc hd
    ((hg _ (by decide) (by decide)).trans ((hf 1101 (by unfold untouched;decide)).trans one)) sep
    ((hg _ (by decide) (by decide)).trans ((hf 1100 (by unfold untouched;decide)).trans max))
  rw [pickRows,swapRows,semXIR_seq,semXIR_seq]
  have heq (r c:Nat):buf (semXIR I Last.z41.ir (semXIR I (search m) s)).M w r c =
      buf s.M w r c:=by
    have h₆:65536≤cell w r c:=by unfold cell row work;lia
    rw [buf,hg _ (by lia) (by lia),hf _ (by unfold untouched;lia)];rfl
  refine ⟨i+p,hpair.valid,hpair.size,⟨by lia,by lia⟩,?_,?_,?_⟩
  · rw [swap_cells hpair hn,exchange,Equiv.swap_apply_left,heq]
    exact fun h => h₅ (scalar_inj (h.trans scalar_zero.symm))
  · intro r _ c hc'
    rw [swap_cells hpair hc',exchange,exchange,heq]
  intro u h₁' h₂'
  rw [swap_ends hpair he (by lia:i+p < m) h₁' h₂',
    hg _ (by unfold untouched at h₁';lia) (by unfold untouched at h₁';lia),hf _ h₁']
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPivotMove
section SourceFrontCheckScaled
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
open Quad.Tasks.OuterSetup.Geometry.EC
variable {a b q:Nat}
def dstOK (p:Nat):=1101 < p∧p < 65536∧p≠1141∧p≠1142
def combine:XIR := .blk (mul 1141 1141 1139 ++ [.op .xor 1142 1142 1141])
def collect (p q:Nat):=XIR.seq (.load 1141 p) (.load 1142 q)
def scaleCell (p q:Nat):=XIR.seq (collect p q)
  (.seq combine (.seq (.store q 1142) (.blk [.op .add p p 1101,.op .add q q 1101])))
theorem scaleCell_pivot:Last.z65.ir=scaleCell 1135 1140:=rfl
theorem scaleCell_repair:Last.z282.ir=scaleCell 1135 1131:=rfl
theorem scaleCell_solve:Last.z302.ir=scaleCell 1177 1131:=rfl
theorem combined (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size) :
    let N:=(semXIR I combine s).M
    Inv N∧2^34≤N.size ∧
    scalar (rd N 1142)=scalar (rd s.M 1142) - scalar (rd s.M 1139) * scalar (rd s.M 1141) ∧
    ∀ i,8 < i→i≠1141→i≠1142→ rd N i=rd s.M i:=by
  refine ⟨inv_sem I (by simp +decide [combine,WF,mul,Prim.dst]) hv,
    (size_sem ..).symm ▸ hs,?_,?_⟩
  · simp only [combine,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run]
    rw [rd_set_self (by rw [size_runPrims];lia),
      mul_keep (Or.inr (by decide)) (by decide:1141≠1142),
      mul_run hv (by lia) (by decide) (by decide)]
    change scalar (_ ^^^ _)=_
    rw [scalar_xor,scalar_product,mul_comm,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
  intro i hi h₁ h₂
  simp only [combine,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
    rd_set_ne h₂.symm,mul_keep (Or.inr hi) h₁.symm]
theorem collected (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hq:dstOK q) (ha:rd s.M p=toWord a) (hb:rd s.M q=toWord b)
    (hl:65536≤b) (hx:a < 2^34) (hy:b < 2^34) :
    let N:=(semXIR I (collect p q) s).M
    Inv N∧2^34≤N.size∧rd N 1141=rd s.M a∧rd N 1142=rd s.M b ∧
    ∀ i,i≠1141→i≠1142→ rd N i=rd s.M i:=by
  refine ⟨inv_sem I (by simp +decide [collect,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals unfold dstOK at hq
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [collect,semXIR,rd_set_self,rd_set_ne,ha,hb,toNat_toWord]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckScaled
section SourceFrontCheckScaleEntry
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {a b q:Nat}
def incPair (p q:Nat):=XIR.blk [.op .add p p 1101,.op .add q q 1101]
theorem incPair_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:dstOK p) (hq:dstOK q) (hne:p≠q)
    (ha:rd s.M p=toWord a) (hb:rd s.M q=toWord b) (ho:rd s.M 1101=1) :
    let N:=(semXIR I (incPair p q) s).M
    Inv N∧2^34≤N.size∧rd N p=toWord (a+1)∧rd N q=toWord (b+1) ∧
    ∀ i,i≠p→i≠q→ rd N i=rd s.M i:=by
  unfold dstOK at hp hq
  refine ⟨inv_sem I (by simp [incPair,WF,Prim.dst];lia) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [incPair,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ho,ha,hb]
  all_goals exact (BitVec.ofNat_add _ _).symm
attribute [local irreducible] semXIR
theorem scaleEntry (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:dstOK p) (hq:dstOK q) (hne:p≠q)
    (ha:rd s.M p=toWord a) (hb:rd s.M q=toWord b) (ho:rd s.M 1101=1)
    (hl:65536≤b) (hx:a < 2^34) (hy:b < 2^34) :
    let N:=(semXIR I (scaleCell p q) s).M
    Inv N∧2^34≤N.size∧rd N p=toWord (a+1)∧rd N q=toWord (b+1) ∧
    scalar (rd N b)=scalar (rd s.M b) - scalar (rd s.M 1139) * scalar (rd s.M a) ∧
    ∀ i,8 < i→i≠1141→i≠1142→i≠p→i≠q→i≠b→ rd N i=rd s.M i:=by
  obtain ⟨hv',hs',h₁,h₂,hf⟩:=collected I hv hs hq ha hb hl hx hy
  obtain ⟨hv'',hs'',hvx,hg⟩:=combined I hv' hs'
  let t:=semXIR I combine (semXIR I (collect p q) s)
  have ht (i:Nat) (h:8 < i) (h':i≠1141) (h'':i≠1142):rd t.M i=rd s.M i :=
    (hg i h h' h'').trans (hf i h' h'')
  have hb':rd t.M q=toWord b:=(ht _ (by have:=hq.1;lia) hq.2.2.1 hq.2.2.2).trans hb
  obtain ⟨hw,hwf,hvi⟩:=store_sem I t hv'' (p:=q) (v:=1142)
    (by unfold dstOK at hq;unfold cTmp;lia) (by decide) hb' (by unfold regs;lia)
    (by lia) (by exact hy.trans_le hs'')
  have hsz:2^34≤(semXIR I (.store q 1142) t).M.size:=(size_sem ..).symm ▸ hs''
  have hs₁ (i:Nat) (hi:8 < i) (h₁:i≠1141) (h₂:i≠1142) (h₃:i≠b) :
      rd (semXIR I (.store q 1142) t).M i=rd s.M i :=
    (hwf i h₃ (by unfold cTmp;lia)).trans (ht _ hi h₁ h₂)
  obtain ⟨hvf,hsf,hp',hq',hf'⟩:=incPair_run I hvi hsz hp hq hne
    ((hs₁ _ (by have:=hp.1;lia) hp.2.2.1 hp.2.2.2 (by have:=hp.2.1;lia)).trans ha)
    ((hs₁ _ (by have:=hq.1;lia) hq.2.2.1 hq.2.2.2 (by have:=hq.2.1;lia)).trans hb)
    ((hs₁ _ (by decide) (by decide) (by decide) (by lia)).trans ho)
  rw [scaleCell,semXIR_seq,semXIR_seq,semXIR_seq]
  refine ⟨hvf,hsf,hp',hq',?_,?_⟩
  · rw [show (.blk [.op .add p p 1101,.op .add q q 1101]:XIR)=incPair p q by rfl,
      hf' _ (by have:=hp.2.1;lia) (by have:=hq.2.1;lia),hw,hvx,h₁,h₂,
      hf _ (by decide) (by decide)]
  exact fun i hi e₁ e₂ e₃ e₄ e₅ => (hf' _ e₃ e₄).trans (hs₁ i hi e₁ e₂ e₅)
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckScaleEntry
section SourceFrontCheckScaleSpan
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {a b q c:Nat}
def guard (p q c j:Nat):=8 < j∧j≠1141∧j≠1142∧j≠p∧j≠q∧j≠c
structure Scaled (M:Mem) (p q c a b:Nat) (n:Nat) (t:St):Prop where
  valid:Inv t.M
  size:2^34≤t.M.size
  x:rd t.M p=toWord (a+n)
  y:rd t.M q=toWord (b+n)
  updated : ∀ j < n,scalar (rd t.M (b+j))=scalar (rd M (b+j)) -
    scalar (rd M 1139) * scalar (rd M (a+j))
  frame : ∀ j,guard p q c j→(j < b∨b+n≤j)→ rd t.M j=rd M j
attribute [local irreducible] semXIR
theorem scaleSpan (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:dstOK p) (hq:dstOK q) (hne:p≠q) (he:p≠1139) (he':q≠1139)
    (ha:rd s.M p=toWord a) (hb:rd s.M q=toWord b) (ho:rd s.M 1101=1)
    (hl:65536≤b) (hx:a+n≤2^34) (hy:b+n≤2^34) (h₀:65536≤a)
    (hsep:a+n≤b∨b+n≤a)
    (hd:d≠c) (hd':cTmp≠d) (ht:rd s.M d=toWord n) (hn:n≤m)
    (hm:m < 2^64) (hc:4 < c) (hc':c < 256) :
    Scaled s.M p q c a b n (semXIR I (.loopK c d (toWord m) (scaleCell p q)) s):=by
  have h₁:=hp.1
  have h₂:=hq.1
  have h₃:=hp.2.1
  have h₄:=hq.2.1
  refine run_prefix I (scaleCell p q) (Scaled s.M p q c a b)
    hv hc hd hc' hm hd' ht hn ?_ ?_
  · refine ⟨inv_entryK hv hc,?_,?_,?_,fun _ hj => by lia,?_⟩
    · rw [size_entryK];exact hs
    · rw [entryK_frame _ (by lia) (by unfold cTmp;lia),ha,Nat.add_zero]
    · rw [entryK_frame _ (by lia) (by unfold cTmp;lia),hb,Nat.add_zero]
    intro j hj _
    exact entryK_frame _ hj.2.2.2.2.2.symm (by have:=hj.1;unfold cTmp;lia)
  intro j t hj hh
  obtain ⟨hvi,hsi,hp',hq',hv',hf⟩:=scaleEntry I hh.valid hh.size hp hq hne hh.x hh.y
    ((hh.frame 1101 (by unfold guard;lia) (by lia)).trans ho) (by lia) (by lia) (by lia)
  refine ⟨inv_decS hvi hc.le,?_,?_,?_,?_,?_⟩
  · simp only [decS,size_set];exact hsi
  · rw [rd_decS (by lia)];exact hp'
  · rw [rd_decS (by lia)];exact hq'
  · intro l hl'
    rw [rd_decS (by lia)]
    by_cases eq:l=j
    · subst l
      rw [hv',hh.frame _ (by unfold guard;lia) (by lia),
        hh.frame 1139 (by unfold guard;lia) (by lia),
        hh.frame (a+j) (by unfold guard;lia) (by lia)]
    rw [hf _ (by lia) (by lia) (by lia) (by lia) (by lia) (by lia),
      hh.updated l (by lia)]
  intro l hl' sep
  unfold guard at hl'
  rw [rd_decS (by lia),hf _ (by lia) (by lia) (by lia) (by lia) (by lia) (by lia),
    hh.frame _ hl' (by lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckScaleSpan
section SourceFrontCheckPower
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {a c:Nat}
def twiceMul (a:Nat):XIR := .blk (mul 1143 1143 1143 ++ mul 1143 1143 a)
def invAt (c d a:Nat):XIR :=
  .seq (.blk [.const 1143 1]) (.seq (.loopK c 1100 (toWord 63) (twiceMul a)) (.blk (mul d 1143 1143)))
theorem pivot_inv:Last.z81.ir=invAt 203 1144 1134:=rfl
theorem repair_inv:Last.z222.ir=invAt 201 1170 1169:=rfl
structure Iter (M:Mem) (a c n:Nat) (s:St):Prop where
  valid:Inv s.M
  size:2^34≤s.M.size
  acc:rd s.M 1143=chain (rd M a) n
  frame : ∀ i,8 < i→i≠c→i≠1143→ rd s.M i=rd M i
theorem square_mul (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (ha:8 < a) (hne:a≠1143) :
    let N:=(semXIR I (twiceMul a) s).M
    Inv N∧2^34≤N.size ∧
    rd N 1143=product (product (rd s.M 1143) (rd s.M 1143)) (rd s.M a) ∧
    ∀ i,8 < i→i≠1143→ rd N i=rd s.M i:=by
  refine ⟨inv_sem I (by simp +decide [twiceMul,WF,mul,Prim.dst]) hv,(size_sem ..).symm ▸ hs,?_⟩
  simp only [twiceMul,semXIR,runPrims_append]
  have h₁:Inv (runPrims (mul 1143 1143 1143) s.M) :=
    inv_runPrims (mul_wf (by decide:4≤1143)) hv
  constructor
  · rw [mul_run h₁ (by rw [size_runPrims];lia) (by decide) (by lia),
      mul_run hv (by lia) (by decide) (by decide),mul_keep (Or.inr ha) hne.symm]
  intro j hj hn
  rw [mul_keep (Or.inr hj) hn.symm,mul_keep (Or.inr hj) hn.symm]
theorem power63 (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (ha:256≤a) (hne:a≠1143) (hc:4 < c) (hc':c < 256)
    (hm:rd s.M 1100=0xffffffffffffffff) :
    Iter s.M a c 63 (semXIR I (.loopK c 1100 (toWord 63) (twiceMul a))
        (semXIR I (.blk [.const 1143 1]) s)):=by
  let t:=semXIR I (.blk [.const 1143 1]) s
  have ht:Inv t.M:=inv_sem I (by simp +decide [WF]) hv
  have ht':2^34≤t.M.size:=(size_sem ..).symm ▸ hs
  have hf (j:Nat) (hj:j≠1143):rd t.M j=rd s.M j:=rd_set_ne hj.symm
  have hv':63≤(rd t.M 1100).toNat:=by rw [hf _ (by decide),hm];decide
  refine run_full I (twiceMul a) (Iter s.M a c) ht hc (by lia) hc' (by decide) hv' ?_ ?_
  · refine ⟨inv_entryK ht hc,?_,?_,?_⟩
    · rw [size_entryK];exact ht'
    · rw [entryK_frame _ (by lia) (by decide)]
      exact rd_set_self (by lia:1143 < s.M.size)
    intro j hj he he'
    exact (entryK_frame _ he.symm (by unfold cTmp;lia)).trans (hf _ he')
  intro n u hn hu
  obtain ⟨hv'',hs'',hf',hstep⟩:=square_mul I hu.valid hu.size (by lia) hne
  refine ⟨inv_decS hv'' hc.le,?_,?_,?_⟩
  · simp only [decS,size_set];exact hs''
  · rw [rd_decS (by lia),hf',hu.acc,hu.frame a (by lia) (by lia) hne,chain]
  intro j hj he he'
  rw [rd_decS he.symm,hstep _ hj he',hu.frame _ hj he he']
attribute [local irreducible] chain product scalar
theorem invFinish (I:Array Word) (h:Iter M a c 63 s)
    (hd:8 < d) (hd':d < 2^34) :
    let N:=(semXIR I (.blk (mul d 1143 1143)) s).M
    Inv N∧2^34≤N.size∧scalar (rd N d)=(scalar (rd M a))⁻¹ ∧
    ∀ i,8 < i→i≠c→i≠1143→i≠d→ rd N i=rd M i:=by
  refine ⟨inv_sem I (mul_wf (by lia:4≤d)) h.valid,(size_sem ..).symm ▸ h.size,?_,?_⟩
  · simp only [semXIR]
    have he:rd (runPrims (mul d 1143 1143) s.M) d=inverse (rd M a):=by
      rw [mul_run h.valid (hd'.trans_le h.size) (by decide) (by decide),h.acc,inverse]
    exact (congrArg scalar he).trans (scalar_inverse (rd M a))
  intro j hj hj₁ hj₂ hj₃
  simp only [semXIR]
  exact (mul_keep (a:=1143) (b:=1143) (M:=s.M) (Or.inr hj) hj₃.symm).trans (h.frame _ hj hj₁ hj₂)
theorem invAt_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (ha:256≤a) (hne:a≠1143) (hc:4 < c) (hc':c < 256)
    (hm:rd s.M 1100=0xffffffffffffffff) (hd:8 < d) (hd':d < 2^34) :
    let N:=(semXIR I (invAt c d a) s).M
    Inv N∧2^34≤N.size∧scalar (rd N d)=(scalar (rd s.M a))⁻¹ ∧
    ∀ i,8 < i→i≠c→i≠1143→i≠d→ rd N i=rd s.M i:=by
  have h:=power63 I hv hs ha hne hc hc' hm
  rw [invAt,semXIR_seq,semXIR_seq]
  exact invFinish I h hd hd'
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckPower
section SourceFrontCheckScaleProduct
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
variable {a b q c:Nat}
def productCell (d a b p:Nat):=XIR.seq (.load a p)
  (.blk (mul d a b))
theorem pivot_cell:Last.z87.ir=productCell 1134 1134 1144 1131:=rfl
theorem scale_back:Last.z140.ir=productCell 1139 1139 1144 1133:=rfl
theorem repair_cell:Last.z269.ir=productCell 1139 1144 1174 1131:=rfl
attribute [local irreducible] scalar product
theorem productCell_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (ha:8 < a) (ha':a < 65536) (hb:8 < b) (hne:a≠b)
    (hd:8 < d) (hd':d < 65536) (hx:x < 2^34)
    (hp:rd s.M p=toWord x) :
    let N:=(semXIR I (productCell d a b p) s).M
    Inv N∧2^34≤N.size∧scalar (rd N d)=scalar (rd s.M x) * scalar (rd s.M b) ∧
    ∀ i,8 < i→i≠a→i≠d→ rd N i=rd s.M i:=by
  let t:=semXIR I (.load a p) s
  have ht:Inv t.M:=inv_sem I (by simp [WF];lia) hv
  have ht':2^34≤t.M.size:=(size_sem ..).symm ▸ hs
  have hf (j:Nat) (hj:j≠a):rd t.M j=rd s.M j:=rd_set_ne hj.symm
  have he:rd t.M a=rd s.M x:=by
    simp only [t,semXIR,rd_set_self (by lia:a < s.M.size),hp,toNat_toWord (by lia:x < 2^64)]
  rw [productCell,semXIR_seq]
  refine ⟨inv_sem I (mul_wf (by lia:4≤d)) ht,(size_sem ..).symm ▸ ht',?_,?_⟩
  · simp only [semXIR]
    have h:=mul_spec ht (d:=d) (a:=a) (b:=b) (by lia) (by lia) (by lia)
    rw [he,hf b hne.symm] at h
    exact h
  intro i hi h₁ h₂
  simp only [semXIR]
  exact (mul_keep (a:=a) (b:=b) (M:=t.M) (Or.inr hi) h₂.symm).trans (hf _ h₁)
def bumpPtr (p:Nat):XIR := .blk [.op .add p p 1101]
theorem bumpPtr_run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:8 < p) (hp':p < 65536) (ho:rd s.M 1101=1)
    (hx:rd s.M p=toWord x) :
    let N:=(semXIR I (bumpPtr p) s).M
    Inv N∧2^34≤N.size∧rd N p=toWord (x+1) ∧
    ∀ j,j≠p→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp [bumpPtr,WF,Prim.dst];lia) hv,
    (size_sem ..).symm ▸ hs,?_,fun _ h => rd_set_ne h.symm⟩
  simp only [bumpPtr,semXIR,runPrims_cons,runPrims_nil,Prim.run,ho,hx,
    rd_set_self (by lia:p < s.M.size)]
  exact (BitVec.ofNat_add _ _).symm
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckScaleProduct
section SourceFrontCheckNormalize
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
attribute [local irreducible] semXIR
def clean (j:Nat):=8 < j∧j≠1131∧j≠1134∧j≠203
theorem normCell (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hl:65536≤x) (hx:x < 2^34) (ho:rd s.M 1101=1)
    (hp:rd s.M 1131=toWord x) :
    let N:=(semXIR I Last.z91.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+1) ∧
    scalar (rd N x)=scalar (rd s.M x) * scalar (rd s.M 1144) ∧
    ∀ i,clean i→i≠x→ rd N i=rd s.M i:=by
  obtain ⟨hvi,hsi,he,hf⟩:=productCell_run I hv hs (a:=1134) (b:=1144) (d:=1134)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx hp
  let t:=semXIR I (productCell 1134 1134 1144 1131) s
  have ht:rd t.M 1131=toWord x:=(hf _ (by decide) (by decide) (by decide)).trans hp
  obtain ⟨hz,hg,hvg⟩:=store_sem I t hvi (v:=1134) (by decide) (by decide) ht
    (by unfold regs;lia) (by lia) (hx.trans_le hsi)
  have hsz:2^34≤(semXIR I (.store 1131 1134) t).M.size:=(size_sem ..).symm ▸ hsi
  have hgf (i:Nat) (hi:8 < i) (hx':i≠x) (hi':i≠1134) :
      rd (semXIR I (.store 1131 1134) t).M i=rd s.M i :=
    (hg _ hx' (by unfold cTmp;lia)).trans (hf i hi hi' hi')
  obtain ⟨hv',hs',hp',hk⟩:=bumpPtr_run I hvg hsz (p:=1131) (by decide) (by decide)
    ((hgf _ (by decide) (by lia) (by decide)).trans ho)
    ((hgf _ (by decide) (by lia) (by decide)).trans hp)
  rw [show Last.z91.ir = .seq (productCell 1134 1134 1144 1131)
      (.seq (.store 1131 1134) (bumpPtr 1131)) by rfl,semXIR_seq,semXIR_seq]
  refine ⟨hv',hs',hp',?_,?_⟩
  · rw [hk _ (by lia),hz,he]
  exact fun _ h hh => (hk _ h.2.1).trans (hgf _ h.1 hh h.2.2.1)
structure Normalized (M:Mem) (x:Nat) (n:Nat) (t:St):Prop where
  valid:Inv t.M
  size:2^34≤t.M.size
  ptr:rd t.M 1131=toWord (x+n)
  updated : ∀ j < n,scalar (rd t.M (x+j))=scalar (rd M (x+j)) * scalar (rd M 1144)
  frame : ∀ j,clean j→(j < x∨x+n≤j)→ rd t.M j=rd M j
theorem normSpan (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hl:65536≤x) (hx:x+n≤2^34) (ho:rd s.M 1101=1)
    (hp:rd s.M 1131=toWord x) (hc:rd s.M 1132=toWord n)
    (hn:n≤m) (hm:m < 2^64) :
    Normalized s.M x n (semXIR I (.loopK 203 1132 (toWord m) Last.z91.ir) s):=by
  refine run_prefix I Last.z91.ir (Normalized s.M x)
    hv (by decide) (by decide) (by decide) hm (by decide) hc hn ?_ ?_
  · refine ⟨inv_entryK hv (by decide),?_,?_,fun _ hj => by lia,?_⟩
    · rw [size_entryK];exact hs
    · rw [entryK_frame _ (by decide) (by decide),hp,Nat.add_zero]
    exact fun j hj _ => entryK_frame _ hj.2.2.2.symm (by unfold cTmp;have:=hj.1;lia)
  intro j t hj hh
  obtain ⟨hvi,hsi,hp',hv',hf⟩:=normCell I hh.valid hh.size (by lia) (by lia)
    ((hh.frame 1101 (by unfold clean;decide) (by lia)).trans ho) hh.ptr
  refine ⟨inv_decS hvi (by decide),?_,?_,?_,?_⟩
  · simp only [decS,size_set];exact hsi
  · rw [rd_decS (by decide)];exact hp'
  · intro l hl'
    rw [rd_decS (by lia)]
    by_cases eq:l=j
    · subst l
      rw [hv',hh.frame _ (by unfold clean;lia) (by lia),
        hh.frame 1144 (by unfold clean;lia) (by lia)]
    rw [hf _ (by unfold clean;lia) (by lia),hh.updated l (by lia)]
  intro l hl' sep
  rw [rd_decS hl'.2.2.2.symm,hf _ hl' (by lia),hh.frame _ hl' (by lia)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckNormalize
section SourceFrontCheckNormalizeSetup
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
theorem plusWord (a b:Nat):XOp.add.eval (toWord a) (toWord b)=toWord (a+b):=toWord_add _ _
theorem loadDiag (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord x) (hi:rd s.M 1123=toWord i)
    (hl:65536≤x) (hx:x+i < 2^34) :
    let N:=(semXIR I (.seq Last.z74.ir Last.z75.ir) s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+i)∧rd N 1134=rd s.M (x+i) ∧
    ∀ j,j≠1131→j≠1134→ rd N j=rd s.M j:=by
  refine ⟨inv_sem I (by simp +decide [Last.z74,Last.z75,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z74,Last.z75,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hp,hi,plusWord,toNat_toWord]
theorem stepDiag (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1131=toWord x) (hi:rd s.M 1123=toWord i)
    (hw:rd s.M 1103=toWord w) (ho:rd s.M 1101=1)
    (hn:i < w) (hu:w < 2^34) :
    let N:=(semXIR I Last.z85.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+1)∧rd N 1132=toWord (w-i-1) ∧
    ∀ j,j≠1131→j≠1132→ rd N j=rd s.M j:=by
  have ho':rd s.M 1101=toWord 1:=ho
  refine ⟨inv_sem I (by simp +decide [Last.z85,Op.ir,WF]) hv,
    (size_sem ..).symm ▸ hs,?_,?_,?_⟩
  all_goals
    try intro j hj hj'
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Last.z85,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
        rd_set_ne,hp,hi,hw,ho',plusWord,sub_toWord]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckNormalizeSetup
section SourceFrontCheckNormalizeDiag
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
attribute [local irreducible] semXIR
def used (j:Nat):=clean j∧j≠1132∧j≠1143∧j≠1144
theorem reciprocal (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord x) (hi:rd s.M 1123=toWord i)
    (hm:rd s.M 1100=0xffffffffffffffff)
    (hl:65536≤x) (hx:x+i < 2^34) :
    let N:=(semXIR I Last.z83.ir s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+i) ∧
    scalar (rd N 1144)=(scalar (rd s.M (x+i)))⁻¹ ∧
    ∀ j,used j→ rd N j=rd s.M j:=by
  let readD:=XIR.seq Last.z74.ir Last.z75.ir
  obtain ⟨hv',hs',hp',he,hf⟩:=loadDiag I hv hs hp hi hl hx
  obtain ⟨hvi,hsi,he',hfi⟩:=invAt_run I hv' hs' (c:=203) (a:=1134) (d:=1144)
    (by decide) (by decide) (by decide) (by decide)
    ((hf _ (by decide) (by decide)).trans hm) (by decide) (by decide)
  have hshape:semXIR I Last.z83.ir s=semXIR I (invAt 203 1144 1134)
      (semXIR I readD s):=by
    simp only [Last.z83,Last.z82,Op.ir,semXIR_seq,pivot_inv,readD]
  rw [hshape]
  refine ⟨hvi,hsi,(hfi _ (by decide) (by decide) (by decide) (by decide)).trans hp',?_,?_⟩
  · exact he'.trans (congrArg (fun w => (scalar w)⁻¹) he)
  intro j hj
  unfold used clean at hj
  exact (hfi _ (by lia) (by lia) (by lia) (by lia)).trans (hf _ (by lia) (by lia))
def stageDiag:=XIR.seq Last.z83.ir (.seq Last.z84.ir Last.z85.ir)
theorem prepared (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord x) (hi:rd s.M 1123=toWord i)
    (hm:rd s.M 1100=0xffffffffffffffff)
    (hl:65536≤x) (hx:x+i < 2^34)
    (hw:rd s.M 1103=toWord w) (ho:rd s.M 1101=1)
    (hn:i < w) (hu:w < 2^34) :
    let N:=(semXIR I stageDiag s).M
    Inv N∧2^34≤N.size∧rd N 1131=toWord (x+i+1)∧rd N 1132=toWord (w-i-1) ∧
    scalar (rd N 1144)=(scalar (rd s.M (x+i)))⁻¹ ∧
    scalar (rd N (x+i))=(scalar (rd s.M (x+i)))⁻¹ ∧
    ∀ j,used j→j≠x+i→ rd N j=rd s.M j:=by
  obtain ⟨hv',hs',hp',he,hf⟩:=reciprocal I hv hs hp hi hm hl hx
  let t:=semXIR I Last.z83.ir s
  obtain ⟨hz,hg,hvg⟩:=store_sem I t hv' (v:=1144) (by decide) (by decide)
    hp' (by unfold regs;lia) (by lia) (hx.trans_le hs')
  have hsz:2^34≤(semXIR I (.store 1131 1144) t).M.size:=(size_sem ..).symm ▸ hs'
  have hfo (j:Nat) (hj:used j) (he':j≠x+i) :
      rd (semXIR I (.store 1131 1144) t).M j=rd s.M j :=
    (hg _ he' (by have:=hj.1.1;unfold cTmp;lia)).trans (hf j hj)
  obtain ⟨hvi,hsi,hpi,hci,hfi⟩:=stepDiag I hvg hsz
    ((hg _ (by lia) (by decide)).trans hp')
    ((hfo _ (by unfold used clean;decide) (by lia)).trans hi)
    ((hfo _ (by unfold used clean;decide) (by lia)).trans hw)
    ((hfo _ (by unfold used clean;decide) (by lia)).trans ho) hn hu
  rw [stageDiag,semXIR_seq,semXIR_seq]
  refine ⟨hvi,hsi,hpi,hci,?_,?_,?_⟩
  · exact (congrArg scalar ((hfi _ (by decide) (by decide)).trans
      (hg _ (by lia) (by decide)))).trans he
  · exact (congrArg scalar ((hfi _ (by lia) (by lia)).trans hz)).trans he
  exact fun j hj he' => (hfi j hj.1.2.1 hj.2.1).trans (hfo j hj he')
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckNormalizeDiag
section SourceFrontCheckNormalized
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
variable {s:St} {i j n m k x p w d:Nat} {M:Mem}
open Quad.Tasks.Inner.Physical Quad.Tasks.Inner.Physical.Machine Quad.Recovery.Masks.Tri.Block
attribute [local irreducible] semXIR
def normalize (m:Nat):=XIR.seq stageDiag (.loopK 203 1132 (toWord m) Last.z91.ir)
theorem norm_last (I:Array Word) (s:St) :
    semXIR I Last.z95.ir s=semXIR I (normalize 287) s:=by
  simp only [Last.z95,Last.z94,Last.z93,Op.ir,normalize,stageDiag,semXIR_seq]
  rfl
theorem norm_middle (I:Array Word) (s:St) :
    semXIR I Middle.z122.ir s=semXIR I (normalize 4127) s:=by
  simp only [Middle.z122,Middle.z121,Middle.z120,Op.ir,normalize,stageDiag,semXIR_seq]
  rfl
structure Divided (M N:Mem) (x w i:Nat):Prop where
  valid:Inv N
  size:2^34≤N.size
  diag:scalar (rd N (x+i))=(scalar (rd M (x+i)))⁻¹
  right : ∀ c,i < c→c < w→scalar (rd N (x+c)) =
    scalar (rd M (x+c)) * (scalar (rd M (x+i)))⁻¹
  frame : ∀ p,used p→(p < x+i∨x+w≤p)→ rd N p=rd M p
theorem divided (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hp:rd s.M 1122=toWord x) (hi:rd s.M 1123=toWord i)
    (hm:rd s.M 1100=0xffffffffffffffff)
    (hl:65536≤x) (hx:x+w≤2^34)
    (hw:rd s.M 1103=toWord w) (ho:rd s.M 1101=1) (hn:i < w) :
    Divided s.M (semXIR I (normalize (w-1)) s).M x w i:=by
  obtain ⟨hvi,hsi,hpi,hci,he,hd,hf⟩:=prepared I hv hs hp hi hm hl (by omega)
    hw ho hn (by omega)
  have ha:=normSpan I hvi hsi (by omega) (by omega)
    ((hf 1101 (by unfold used clean;decide) (by omega)).trans ho) hpi hci
    (m:=w-1) (by omega) (by omega)
  rw [normalize,semXIR_seq]
  refine ⟨ha.valid,ha.size,?_,?_,?_⟩
  · rw [ha.frame _ (by unfold clean;omega) (by omega),hd]
  · intro c hc hc'
    have heq:x+i+1+(c-i-1)=x+c:=by omega
    have hval:=ha.updated (c-i-1) (by omega)
    rw [heq,he,hf _ (by unfold used clean;omega) (by omega)] at hval
    exact hval
  intro p hj he'
  rw [ha.frame _ hj.1 (by omega),hf _ hj (by omega)]
end Lvm6.Hybrid.Decoder.Walk.Accum.Control.Pivot
end SourceFrontCheckNormalized
end
