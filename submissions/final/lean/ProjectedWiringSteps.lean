import ProjectedRecodeTable
import ProjectedRecodeScan
import ProjectedSwitchRig
import ProjectedReadout
import ProjectedTerminalProbe
import ProjectedTerminalIngest
import ProjectedExecution
import ProjectedTerminalPacked
import ProjectedTerminalIndex
import ProjectedWiringData
import ProjectedWiringCost
import ProjectedSwitchProgram
import ProjectedFrontRecords
import ProjectedReadSeeds

-- ProjectedRecodeMatch.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm6
open ProjectedSetup (Both)
open SuffixCheckBridge.Matrix.X (Stage)
open Quad.Tasks.Inner.Physical (K)
open LeanVM.Parameters (E2)
open ProjectedRow.Collect (length)
open ProjectedMatrix.Puncture (scalarAgree)
open scoped Classical
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 1200
attribute [local irreducible] Fintype.card Finset.univ
private theorem matches_of_table {j:Stage} (Ω:Finset (Fin (length j)))
    (e:E2→Fin (lanes j)→K) (he:Function.Injective e)
    (y w:Fin (length j)→E2) {g:WordArray j} (hg : ∀ i,g i=e (w i)) :
    matchesAt j Ω (fun i => e (y i)) g=scalarAgree Ω y w:=by
  apply Finset.ext
  intro i
  unfold matchesAt scalarAgree
  simp only [Finset.mem_filter,hg,he.eq_iff]
theorem outer_matches (t:Both) (L:Log) (z:ProjectedSwitch.First) (m:ProjectedSwitch.Row) :
    matchesAt .first (z.available L) (Fold.outerLanes z)
      (Gather.table (outerAnswers t) (outerInput m))=ProjectedActual.outerSet t L z m :=
  matches_of_table (j := .first) (z.available L) outerEntry outerEntry_inj
    (ProjectedSwitch.folded z.two (Lvm.FE2.toE2 z.terms.x))
    (ProjectedPack.linear (ProjectedFront.Probe.code t) m) (outer_table_at t m)
theorem middle_matches (t:Both) (L:Log) (z:ProjectedSwitch.Second)
    (U:ProjectedTerminal.Reading) :
    matchesAt .middle (z.available L) (Fold.middleLanes z)
      (Gather.table (middleAnswers t) (middleInput U))=ProjectedActual.middleSet t L z U :=
  matches_of_table (j := .middle) (z.available L) middleEntry middleEntry_inj
    (ProjectedSwitch.Last.folded z.two (Lvm.FE2.toE2 z.terms.x))
    (ProjectedSwitch.linear (ProjectedActual.small t) (ProjectedSwitch.Last.message U))
    (middle_table_at t U)
end
end ProjectedRow.Recode
end

-- ProjectedTerminalReader.lean
section
namespace Lvm6.ProjectedTerminalRun
open RecursionFast Lvm.X Lvm6.X
open Lvm.Bip (qTag idxIR4T projectedReadMIRMchgDyn projectedReadMIRMchgDyn_sem
  projectedRowMchg_eq_wordOfMchg wf_projectedReadMIRMchgDyn noLoop_projectedReadMIRMchgDyn
  outs_projectedReadMIRMchgDyn cost_projectedReadMIRMchgDyn size_projectedReadMIRMchgDyn)
open ProjectedRow.LogTree (pos pos_le)
open ProjectedTranscript ProjectedParser ProjectedFront
open ProjectedSwitch (DateAt fullHeader)
open ProjectedActual (terminalScheme terminalBase terminal_layout)
open ProjectedTerminalWire (headerBytes suffixEvents)
open ProjectedTerminalPrep
open ProjectedTerminalIngest (data slots slots_ok)
open LeanVM.Protocol.Compile (commits)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] semXIR rd
noncomputable section
def sep:=slots.digests true 0
def reader:XIR :=
  projectedReadMIRMchgDyn 2 sep indexBase 256 (data true) (XGB.wB6 2) (2^22) 22 0 32
theorem reader_wf:WF reader:=wf_projectedReadMIRMchgDyn ..
theorem reader_fixed:NoLoopT reader:=noLoop_projectedReadMIRMchgDyn ..
theorem reader_out (t:ℕ):outs reader t=0:=outs_projectedReadMIRMchgDyn ..
theorem reader_size:sizeIR reader≤11000:=by
  rw [reader,size_projectedReadMIRMchgDyn]
  decide +kernel
theorem reader_cost (t:ℕ):cost reader t≤1200000000000:=by
  rw [reader,cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  decide +kernel
variable {s u:St} {c vk:Digest} {π:Proof} {L:Log} {z:Input} {j:ℕ}
  {M N:Mem} {o:Opening}
private theorem separator (hc : ¬Bad L) (hj:DateAt L (restoreMagic π) z j) :
    L.findIdx? (fun e => decide
      (qTag e.1=3∧e.2=z.opening.core.samples.replies.getD 0 default))=some j:=by
  obtain ⟨d,_,_,hs,_,hj',hk⟩:=hj.ready
  obtain ⟨is,ht,hv⟩:=hs.tape
  cases is with
  | nil => exact False.elim ht
  | cons i is =>
    have he:L[i.val].1=L[j].1:=ht.1.trans hk.symm
    have hn:(L.map Prod.fst).Nodup:=by by_contra h; exact hc (.inl h)
    have hij:i.val=j:=(hn.getElem_inj_iff (hi:=by simp)
      (hj:=by simpa using hj')).mp (by simpa only [List.getElem_map] using he)
    have ha:z.opening.core.samples.replies.getD 0 default=L[j].2:=by
      rw [hv,ProjectedParser.answers,List.map_cons,List.getD_cons_zero]
      exact congrArg (fun a:Fin L.length => L[a.val].2)
        (show i=⟨j,hj'⟩ from Fin.ext hij)
    have htag:qTag L[j].1=3:=by
      rw [qTag,hk,rust_size,List.length_append,Vector.length_toList]
      decide
    rw [ha,List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj',decide_eq_true ⟨htag,rfl⟩,?_⟩
    intro k hkj
    simp only [decide_eq_true_eq,not_and]
    exact fun _ he => hkj.ne (unique_answer hc (hkj.trans hj') hj' he)
private theorem root (h:Packed o slots M) (m:ℕ) (hm:m < 4) :
    rd M (data true + 4*0 + m)=(packBytes o.core.samples.root.toList).getD m 0:=by
  rw [Nat.mul_zero,Nat.add_zero]
  change rd M (slots.data true + m)=_
  rw [h.data true m (hm.trans_le (by decide))]
  simp only [raw,ite_true,Lvm.Replay.bl,headerBytes,List.toList_toArray,List.append_assoc]
  rw [packBytes_appendK _ _ (k:=4) (by simp),ite_eq_left hm]
private theorem packed_after (h:Packed o slots M)
    (hf : ∀ i,regs≤ i→i < XGB.wB6 2→ rd N i=rd M i):Packed o slots N:=by
  have hlim:33554432≤XGB.wB6 2:=by decide
  constructor
  · intro phase i hi
    have:=slots_ok phase
    exact (hf _ (by omega) (by omega)).trans (h.data phase i hi)
  · intro phase i hi m hm
    have:=(slots_ok phase).2.2 i hi
    exact (hf _ (by omega) (by omega)).trans (h.digests phase i hi m hm)
theorem header (L:Log) (z:Input) (j:ℕ) :
    let cs:=commits (fullHeader terminalScheme terminalBase L z j)
    ProjectedTerminal.hasThird cs∧cs[2]? = some (22,32,
      ProjectedTerminalSnap.canonical terminalScheme L z.opening.core.samples.root j):=by
  have hh:=ProjectedTerminalDates.start_commit terminalScheme L j z.opening.core.samples
    ProjectedActual.terminal_length
  refine ⟨⟨?_,⟨_,hh⟩⟩,hh⟩
  rw [fullHeader,ProjectedTerminalDates.start,ProjectedTerminalDates.headEvents,
    header_commits,List.length_append,ProjectedActual.terminal_length]
  rfl
theorem reader_sem (hc : ¬Bad L) (hj:DateAt L (restoreMagic π) z j)
    (hd:W.InDomW c π L) (hs:Inv s.M) (hr:indexBase + L.length + L.length≤s.M.size)
    (hu:Inv u.M) (hz:indexBase≤u.M.size) (hp:rd u.M 256=toWord (pos π))
    (hi : ∀ a < L.length,rd u.M (indexBase+a) =
      rd (semXIR (crTape c π L) (idxIR4T indexBase (pos π)) s).M (indexBase+a))
    (ht:Packed z.opening slots u.M) :
    let v:=semXIR (crTape c π L) reader u
    Rows v.M (commits (fullHeader terminalScheme terminalBase L z j)) ∧
      Packed z.opening slots v.M:=by
  let a:=z.opening.core.samples
  have hcap : ∀ e (he:e < [a.root].length),∀ m < 4,
      rd u.M (data true + 4*e + m)=(packBytes [a.root][e].toList).getD m 0:=by
    intro e he m hm
    have he':e=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he)
    subst e
    exact root ht m hm
  have hsep : ∀ m < 4,rd u.M (sep+m)=(packBytes (a.replies.getD 0 default).toList).getD m 0 :=
    ht.digests true 0 (by decide)
  obtain ⟨hval,hframe,_,_⟩:=projectedReadMIRMchgDyn_sem
    (tree:=2) (sepAddr:=sep) (bX:=indexBase) (pL:=pos π) (pLAddr:=256)
    (by decide) (by decide) (by decide) (by decide) (pos_le hd.1) (by decide) (by decide)
    c π L rfl hd.2.1 hd.2.2 s hs hr u hu hz hp hi (H:=22) (z:=0) (occ:=32)
    (cap:=[a.root]) (capW:=data true) (wB:=XGB.wB6 2)
    (by decide) rfl hsep (separator hc hj)
    (fun q hq => by rw [Nat.div_eq_of_lt hq];exact Nat.zero_lt_succ 0) (by simp;decide) (by decide) (by decide)
    hcap (by simp;decide) (by decide) (by decide) (by decide)
  refine ⟨?_,packed_after ht (fun i hr hl => hframe i hr (.inl hl))⟩
  intro p hpp m hm
  have he:=hval p hpp m hm
  have hdec : ∀ b:List UInt8,terminalScheme.decK (b.take 8)=decLE (b.take 8):=by
    intro b
    rw [terminal_layout.dec,kOfBytes_decLE,List.take_take,Nat.min_self]
  rw [projectedRowMchg_eq_wordOfMchg terminalScheme (tree:=2) (H:=22) (z:=0) (occ:=32) (by decide) rfl (by decide)
    hdec terminal_layout.leaf] at he
  have hw:(commits (fullHeader terminalScheme terminalBase L z j)).getD 2 default =
      (22,32,ProjectedTerminalSnap.canonical terminalScheme L a.root j):=by
    rw [List.getD_eq_getElem?_getD,(header L z j).2]
    rfl
  rw [hw]
  exact he
end
end Lvm6.ProjectedTerminalRun
end

-- ProjectedTerminalRun.lean
section
namespace Lvm6.ProjectedTerminalRun
open RecursionFast Lvm.X
open Lvm.Bip (idxIR4T idxIR4TDyn wf_idxIR4TDyn cost_idxIR4TDyn outs_idxIR4TDyn sizeIR_idxIR4TDyn_le)
open ProjectedRow.LogTree (pos Ptr pos_le)
open ProjectedTranscript ProjectedFront
open ProjectedSwitch (DateAt fullHeader)
open ProjectedSwitch.Last (machine)
open ProjectedActual (terminalScheme terminalBase)
open ProjectedTerminalWire (suffixEvents)
open ProjectedTerminal (Reading keyCells)
open ProjectedTerminalPrep (Packed Rows recover recover_checked suffix_commits prepare)
open ProjectedTerminalIngest (data slots slots_ok run run_checks)
open ProjectedWorker.Core (Budget)
open Subfield32.Static (wellFormed_iff fixed_iff cost_fixed outs_zero)
open CompactB (boundsOk_of_noLoopT')
open LeanVM.Protocol.Compile (commits)
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
attribute [local irreducible] semXIR rd
noncomputable section
def program:XIR :=
  .seq probe (.ite 238 (.seq index (.seq run (.seq reader (recover slots)))) (.blk []))
theorem index_wf:WF index:=wf_idxIR4TDyn ..
theorem index_size:sizeIR index≤800:=sizeIR_idxIR4TDyn_le ..
theorem index_cost (t:ℕ):cost index t≤2728 + t/5*27487:=cost_idxIR4TDyn ..
theorem index_out (t:ℕ):outs index t=0:=outs_idxIR4TDyn ..
attribute [local irreducible] probe index run reader recover
private theorem price_bound {t a b c d e:ℕ} (ha:a≤24)
    (hb:b≤2728 + t/5*27487) (hc:c=3071) (hd:d≤1200000000000)
    (he:e≤37496401610816) :
    a + (max (b + (c + (d + e + 1) + 1) + 1) 1 + 1) + 1≤38700000000000 + 5500*t:=by
  omega
private theorem space_bound {a b c d e:ℕ} (ha:a≤24)
    (hb:b≤800) (hc:c=3071) (hd:d≤11000) (he:e≤246432) :
    a + (b + (c + (d + e + 1) + 1) + 1 + 1 + 1) + 1≤267000:=by
  omega
private theorem budget_tail (p q r:XIR)
    (hrun:∀ t,WF p∧NoLoopT p∧cost p t=3071∧sizeIR p=3071∧outs p t=0)
    (hwq:WF q) (hfq:NoLoopT q) (hoq:∀ t,outs q t=0)
    (hcq:∀ t,cost q t≤1200000000000) (hsq:sizeIR q≤11000)
    (hrc:Whir.PQ.BLD.Checked r 37496401610816 246432) :
    Budget (.seq probe (.ite 238 (.seq index (.seq p (.seq q r))) (.blk [])))
      38700000000000 5500 267000:=by
  obtain ⟨hw,hf,ho,hc,hz⟩:=hrc
  have hnl:=(fixed_iff _).mp hf
  obtain ⟨hw',hnl',_,hz',_⟩:=hrun 0
  refine ⟨⟨probe_wf,⟨index_wf,hw',hwq,(wellFormed_iff _).mp hw⟩,
    by simp [WF]⟩,?_,?_,?_,?_⟩
  · intro c π L s hd hp
    have hr:RdDom (pos π) c π L:=⟨rfl,hd.2.1,hd.2.2⟩
    refine ⟨boundsOk_of_noLoopT' probe_fixed _,?_⟩
    rw [BoundsOk]
    split
    · trivial
    · rename_i h
      have hsize:=(probe_sem hr hp (pos_le hd.1)).1.mp h
      exact ⟨(probe_index hr hp (pos_le hd.1) hsize).2,
        boundsOk_of_noLoopT' hnl' _,boundsOk_of_noLoopT' hfq _,
        boundsOk_of_noLoopT' hnl _⟩
  · intro t
    have h₁:=(probe_checks t).1
    have h₂:=index_cost t
    have h₃:=(hrun t).2.2.1
    have h₄:=hcq t
    have h₅:=(cost_fixed _ t hnl).trans_le hc
    simp only [cost,blkSteps,List.length_nil,ite_true]
    exact price_bound h₁ h₂ h₃ h₄ h₅
  · intro t
    simp only [outs,(probe_checks t).2.2,index_out,(hrun t).2.2.2.2,
      hoq,outs_zero _ t ho]
    rfl
  · have h₁:=(probe_checks 0).2.1
    have h₂:=index_size
    have h₃:=hsq
    simp only [sizeIR,blkSteps,List.length_nil,ite_true]
    exact space_bound h₁ h₂ hz' h₃ hz
theorem budget:Budget program 38700000000000 5500 267000:=by
  exact budget_tail run reader (recover slots) run_checks reader_wf reader_fixed reader_out
    reader_cost reader_size (recover_checked slots)
variable {s:St} {c vk:Digest} {π:Proof} {L:Log} {z:Input} {j:ℕ} {U:Reading}
theorem accepted (hv:Verified L vk c (restoreMagic π) z) (hc : ¬Bad L)
    (hj:DateAt L (restoreMagic π) z j)
    (hm:machine z.opening.core.samples
      (fullHeader terminalScheme terminalBase L z j ++ suffixEvents z.opening)
      (fullHeader terminalScheme terminalBase L z j).length U)
    (hd:W.InDomW c π L) (hp:Ptr (pos π) s)
    (hs:s.M.size=2^34 + 3*(extractorInput c π L).length)
    (ht:Tape.Terminal π L s.M z.opening) :
    keyCells (semXIR (extractorInput c π L).toArray program s).M U:=by
  let I:=crTape c π L
  let u:=semXIR I probe s
  let v:=semXIR I index u
  let w:=semXIR I run v
  let r:=semXIR I reader w
  have hD:RdDom (pos π) c π L:=⟨rfl,hd.2.1,hd.2.2⟩
  have hpos:=pos_le hd.1
  have hr:indexBase + L.length + L.length≤s.M.size:=by
    have:=Lvm6.X.log_le_input c π L
    unfold indexBase
    omega
  obtain ⟨hflag,hmark⟩:=probe_sem hD hp hpos
  obtain ⟨hptr,hkeep⟩:=hmark hr
  have he:v=semXIR I (idxIR4T indexBase (pos π)) u:=(probe_index hD hp hpos hr).1
  have hu:Inv u.M:=inv_sem I probe_wf hp.1
  have hu':indexBase + L.length + L.length≤u.M.size:=by unfold u; rw [size_sem]; exact hr
  have hv':Inv v.M:=inv_sem I index_wf hu
  have hvsz:indexBase≤v.M.size:=by unfold v;rw [size_sem];omega
  have hframe (y:ℕ) (hy:regs≤y) (hlt:y < indexBase) :
      rd v.M y=rd u.M y:=by
    rw [he]
    exact ProjectedTerminalIndex.hold hu (by omega:pos π < 2^64)
      (cr_tp_posL hD) (by have:=hD.small; unfold indexBase; omega) hu' hy hlt
  have ht':Tape.Terminal π L v.M z.opening:=by
    apply ht.frame
    intro i hi hi'
    have hlo:256 < i:=lt_of_lt_of_le (by decide) hi
    have hhi:i < indexBase-1:=hi'.trans_le (by decide)
    exact (hframe i (by unfold regs;omega) (by omega)).trans (hkeep i hlo hhi)
  obtain ⟨hpack,hrest⟩:=ProjectedTerminalIngest.packed hv.opening hD hvsz ht'
  have hw:Inv w.M:=inv_sem I (run_checks 0).1 hv'
  have hwsz:indexBase≤w.M.size:=by unfold w;rw [size_sem];exact hvsz
  have hwptr:rd w.M 256=toWord (pos π) :=
    (hrest 256 (.inl (by decide))).trans ((hframe 256 (by decide) (by decide)).trans hptr)
  have hidx (a:ℕ) (_:a < L.length):rd w.M (indexBase+a) =
      rd (semXIR I (idxIR4T indexBase (pos π)) u).M (indexBase+a):=by
    rw [← he]
    exact hrest _ (.inr (le_trans (by decide) (Nat.le_add_right indexBase a)))
  obtain ⟨hrows,hpacked⟩:=reader_sem hc hj hd hu hu' hw hwsz hwptr hidx hpack
  have hri:Inv r.M:=inv_sem I reader_wf hw
  have hrs:2^34≤r.M.size:=by unfold r;rw [size_sem];exact hwsz
  obtain ⟨hprep,hi,hn,_,_⟩:=prepare hv.opening (header L z j).1 slots_ok I r hri hrs hrows hpacked
  unfold machine at hm
  rw [suffix_commits,List.drop_left] at hm
  change keyCells (semXIR I program s).M U
  rw [program,semXIR_seq,semXIR_ite,ite_eq_right (hflag.mpr hr),semXIR_seq,
    semXIR_seq,semXIR_seq,recover,semXIR_seq]
  exact (hm I _ hi hn hprep).1
end
end Lvm6.ProjectedTerminalRun
end

-- ProjectedWiringTail.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow ProjectedRow.Recode ProjectedRow.Channels
open ProjectedRow.Delivery (bigMap midMap)
open ProjectedOuterRecovery hiding source
open ProjectedFront ProjectedActual ProjectedSetup
open ProjectedSwitch (First Second firstLog secondLog fullHeader DateAt)
set_option maxHeartbeats 900000
set_option maxRecDepth 1200
attribute [local irreducible] semXIR rd Fintype.card Finset.univ
noncomputable section
open scoped Classical
variable {s:St} {t:Both} {L:Log} {x:ProjectedFront.Input}
  {z:First} {y:Second} {U:ProjectedTerminal.Reading}
  {u:ProjectedSwitch.Row} {m:ProjectedPack.Message}
theorem room {I:Array Word} {p:XIR} (h:2^34≤s.M.size) :
    2^34≤(semXIR I p s).M.size:=by rw [size_sem];exact h
theorem middle_run (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (h:MiddleData t L y x s.M) (he:y.terms=ProjectedRun.Terms.middle x.opening.core)
    (hs:Seeds .middle (middleInput U) s.M)
    (hv:recoversMiddle t L y U u) :
    let N:=(semXIR I solveMiddle s).M
    Inv N∧Frame .first s.M N ∧
      ProjectedMiddleRecovery.Machine.unpack N=ProjectedSwitch.reshape u:=by
  let a:=semXIR I (Fold.program .middle).ir s
  let b:=semXIR I (Recode.stage .middle) a
  have ha:2^34≤a.M.size:=room hr
  have hb:2^34≤b.M.size:=room ha
  have ht:Fold.Loaded .middle y.terms s.M:=by rw [he];exact Fold.loaded_middle h.draws
  obtain ⟨ha',hw,hk⟩:=Fold.middle_spec y L I hi hr ht h.cache
  have keep:Frame .middle s.M a.M:=Frame.fold hk
  have hd:=h.move keep
  obtain ⟨hb',hf,hk'⟩:=Recode.stage_spec (s:=a) I ha' ha (folded_seeds hs hk)
    hd.present hw (middle_inputs hd.setup)
  rw [middle_matches t L y U] at hf
  have keep':Frame .middle a.M b.M:=Frame.recode hk'
  obtain ⟨hi',hd',hu⟩:=(hd.move keep').solve (s:=b) hv I hb' hb hf
  rw [solveMiddle,semXIR_seq,semXIR_seq]
  exact ⟨hi',((keep.trans keep').middle.trans hd'),hu⟩
theorem outer_run (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (h:OuterData t L z x s.M) (he:z.terms=ProjectedRun.Terms.outer x.opening.core)
    (hs:Seeds .first (outerInput u) s.M)
    (hv:recoversOuter t L z x u m) :
    Dense.Result (semXIR I solveOuter s).M
      (ProjectedOuterRecovery.pad (Lanes.message m)):=by
  let a:=semXIR I (Fold.program .first).ir s
  let b:=semXIR I (Recode.stage .first) a
  have ha:2^34≤a.M.size:=room hr
  have hb:2^34≤b.M.size:=room ha
  have ht:Fold.Loaded .outer z.terms s.M:=by rw [he];exact Fold.loaded_outer h.draws
  obtain ⟨ha',hw,hk⟩:=Fold.outer_spec z L I hi hr ht h.cache
  have keep:Frame .first s.M a.M:=Frame.fold hk
  have hd:=h.move keep
  obtain ⟨hb',hf,hk'⟩:=Recode.stage_spec (s:=a) I ha' ha (folded_seeds hs hk)
    hd.present hw (outer_inputs hd.setup)
  rw [outer_matches t L z u] at hf
  have keep':Frame .first a.M b.M:=Frame.recode hk'
  rw [solveOuter,semXIR_seq,semXIR_seq]
  exact (hd.move keep').solve (s:=b) hv I hb' hb hf
end
end Lvm6.ProjectedWorker.Core
end

-- ProjectedWiringSteps.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow ProjectedRow.Recode ProjectedRow.Channels
open ProjectedRow.Delivery (bigMap midMap)
open ProjectedOuterRecovery hiding source
open ProjectedFront ProjectedActual ProjectedSetup
open ProjectedSwitch (First Second firstLog secondLog fullHeader DateAt)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
attribute [local irreducible] semXIR rd Fintype.card Finset.univ
noncomputable section
open scoped Classical
open ProjectedTerminalWire (suffixEvents)
open ProjectedSwitch.Last (machine)
open ProjectedRow.LogTree
attribute [local irreducible] Entry.ready
def terminal:XIR :=
  .seq (.seq Tape.records ProjectedTerminalRun.program) fromTerminal
def decoders:XIR :=
  .seq solveMiddle (.seq fromMiddle solveOuter)
variable {s:St} {t:Both} {L:Log} {x:ProjectedFront.Input}
  {vk c:Digest} {π:Proof} {j:ℕ} {U:ProjectedTerminal.Reading}
  {u:ProjectedSwitch.Row} {m:ProjectedPack.Message}
private theorem finish_terminal (I:Array Word) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (hm:ProjectedTerminal.keyCells s.M U) :
    let N:=(semXIR I fromTerminal s).M
    Inv N∧2^34≤N.size∧Seeds .middle (middleInput U) N := by
  have h:=fromTerminal_spec (s:=s) I hi hr hm
  exact ⟨h.1,room hr,h.2⟩
private theorem continue_terminal (hv:Verified L vk c (restoreMagic π) x)
    (hc : ¬ProjectedTranscript.Bad L) (hj:DateAt L (restoreMagic π) x j)
    (hm:machine x.opening.core.samples
      (fullHeader terminalScheme terminalBase L x j ++ suffixEvents x.opening)
      (fullHeader terminalScheme terminalBase L x j).length U)
    (hd:W.InDomW c π L) (hb:Tape.Ready π L s)
    (hn:s.M.size=2^34 + 3*(extractorInput c π L).length)
    (ht:Tape.Terminal π L s.M x.opening) :
    let I:=crTape c π L
    let d:=semXIR I ProjectedTerminalRun.program s
    let N:=(semXIR I fromTerminal d).M
    Inv N∧2^34≤N.size∧Seeds .middle (middleInput U) N := by
  have h:=ProjectedTerminalRun.accepted (s:=s) hv hc hj hm hd hb.ptr hn ht
  exact finish_terminal (s:=semXIR (crTape c π L) ProjectedTerminalRun.program s)
    (crTape c π L) (inv_sem _ ProjectedTerminalRun.budget.wf hb.inv) (room hb.room) h
theorem terminal_spec (hv:Verified L vk c (restoreMagic π) x)
    (hc : ¬ProjectedTranscript.Bad L) (hl:location π x=true)
    (hj:DateAt L (restoreMagic π) x j)
    (hm:machine x.opening.core.samples
      (fullHeader terminalScheme terminalBase L x j ++ suffixEvents x.opening)
      (fullHeader terminalScheme terminalBase L x j).length U)
    (hd:W.InDomW c π L) :
    let a:=semXIR (crTape c π L) terminal (Entry.ready c π L)
    Inv a.M∧2^34≤a.M.size∧Seeds .middle (middleInput U) a.M:=by

  have hi:=Entry.initial c L hd.1
  have hn : (Entry.ready c π L).M.size=2^34 + 3*(extractorInput c π L).length:=hi.2.2.1
  have ha:Tape.Ready π L (Entry.ready c π L):=⟨hi.1,hi.2.1,hn.symm ▸ Nat.le_add_right _ _⟩
  have hb:=Tape.records_spec hd hc hv hl ha
  rw [terminal,semXIR_seq,semXIR_seq]
  exact continue_terminal hv hc hj hm hd hb.1 ((size_sem _ _ _).trans hn) hb.2.2.1
theorem decode_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hv:Verified L vk c (restoreMagic π) x) (h:ProjectedSwitch.Headers)
    (hs:Seeds .middle (middleInput U) s.M)
    (hm:MiddleData t L (secondLog (Probe.code t) hv h) x s.M)
    (ho:OuterData t L (firstLog L (restoreMagic π) x) x s.M)
    (h₁:recoversMiddle t L (secondLog (Probe.code t) hv h) U u)
    (h₂:recoversOuter t L (firstLog L (restoreMagic π) x) x u m) :
    Dense.Result (semXIR I decoders s).M
      (ProjectedOuterRecovery.pad (Lanes.message m)):=by
  let a:=semXIR I solveMiddle s
  let b:=semXIR I fromMiddle a
  have ha:2^34≤a.M.size:=room hr
  have hb:2^34≤b.M.size:=room ha
  obtain ⟨hi',hk,hu⟩:=middle_run I hi hr hm rfl hs h₁
  obtain ⟨hi'',hu',hk'⟩:=fromMiddle_spec (s:=a) I hi' ha hu
  have ho':=ho.move (hk.trans (Frame.transfer hk'))
  rw [decoders,semXIR_seq,semXIR_seq]
  exact outer_run (s:=b) I hi'' hb ho' rfl hu' h₂
end
end Lvm6.ProjectedWorker.Core
end
