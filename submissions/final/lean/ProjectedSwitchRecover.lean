import ProjectedSwitchReceipts

-- ProjectedSwitchSuffix.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 235000
set_option maxRecDepth 8192
open Lvm.FS (Bytes Scheme dg win)
open Lvm (FE2)
open ProjectedFront (Input Verified inputOf expanded)
open ProjectedRun (auth₁ lastRead lastTape Terms)
open ProjectedTerminal (WireRows)
variable {P T L:Log} {vk c d a:Digest} {packet:ByteArray} {x:Input}
  {k:ByteArray} {j n:ℕ} {v:Past P}
def parent (P:Log) (draw:Digest) :=
  previous (prevKey P (previous (prevKey P draw)))
theorem parent_eq (cut:L=P ++ (k,a)::T) (hc : ¬Bad L)
    {pub:Public} {prev:Digest} {t:Ticket} {e:Event}
    (he:ProjectedParser.Valid L pub prev t e)
    (hn:0 < n) (hx:Extends L e.draw a n) :
    parent P e.draw=prev:=by
  subst L
  have h₀:=earlier_entry hc he.nonce hn hx
  have h₁:=earlier_entry hc he.seed (by omega:0 < 1+n)
    ((Extends.step he.nonce (previous_coin ..)).trans hx)
  have hp:=clean_prefix hc
  rw [parent,prevKey_eq hp h₀,previous_coin,prevKey_eq hp h₁,previous_seed]
def stamp (P:Log) (draw:Digest):ℕ × Digest :=
  let u:=walk P (parent P (parent P draw)) 162
  let root:=win (prevKey P (u.2.headD default)) 40
  (date P u.1 root,root)
private theorem first_reply {rd:CompactB.Reader} {s:Samples}
    (cut:L=P ++ (k,a)::T) (hc : ¬Bad L)
    (hs:SampleLog L d rd s)
    (hn:0 < n) (hx:Extends L s.binding a n)
    {j:ℕ} (hj:j < L.length)
    (hk:L[j].1=rustKey d (pqDomain ++ s.root.toList)) :
    win (prevKey P (s.replies.headD default)) 40=s.root:=by
  subst L
  obtain ⟨_,hlt⟩:=date_eq hc hs hn hx hj hk
  obtain ⟨is,ht,hr⟩:=hs.tape
  cases is with
  | nil => exact False.elim ht
  | cons i is =>
    have hi:i.val=j:=by
      have hu:((P ++ (k,a)::T).map Prod.fst).Nodup:=by
        by_contra h; exact hc (.inl h)
      exact (hu.getElem_inj_iff (hi:=by simpa using i.isLt) (hj:=by simpa using hj)).mp
        (by simpa only [List.getElem_map] using ht.1.trans hk.symm)
    have hm:((P ++ (k,a)::T)[i.val].1,(P ++ (k,a)::T)[i.val].2)∈P:=by
      rw [Prod.mk.eta,List.getElem_append_left (hi ▸ hlt:i.val < P.length)]
      exact List.getElem_mem _
    have he:=prevKey_eq (clean_prefix hc) hm
    simp only [hr,answers,List.map_cons,List.headD_cons,he,ht.1,terminal_window]
theorem stamp_eq (cut:L=P ++ (k,a)::T) (hc : ¬Bad L)
    (hv:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hn:0 < n) (hx:Extends L x.opening.core.second.carry.draw a n) :
    stamp P x.opening.core.second.carry.draw=(j,x.opening.core.samples.root)∧j < P.length:=by
  obtain ⟨d,rd,_,hs,ho,hj',hk⟩:=hj.ready
  have he:=parent_eq cut hc ho.last hn hx
  have hq:=parent_eq cut hc ho.first (by omega:0 < 2+n) (ho.last.path.trans hx)
  have hx':=ho.path.trans hx
  have hn':0 < 4+n:=by omega
  have hr:=first_reply cut hc hs hn' hx' hj' hk
  subst L
  obtain ⟨hw,_⟩:=recovered_samples hc hs hn' hx'
  obtain ⟨hd,hl⟩:=date_eq hc hs hn' hx' hj' hk
  exact ⟨by simp only [stamp,he,hq,hw,hr,hd],hl⟩
abbrev SuffixData:=Samples × ℕ × WireRows × (ℕ→FE2) × ℕ
def reassemble (r:Middle) (z:Second) (t:Last.Tape) (p:Bytes) (j:ℕ):SuffixData :=
  (z.s,j,Last.rows r z.weight (Last.uniq t),Last.ys z.score (z.vals t p),
    (Last.querySet t).card)
def earlier (S:Scheme) (base:Headers) (R:Outer) (r:Middle) (P:Log)
    (v:Past P) (draw:Digest):SuffixData :=
  let carry:=recoverEvent P v draw .middleCarry
  let ask:=recoverEvent P v carry.prev .middleQueries
  let z:=secondPast S base P v R ask.prev ask.payload
  reassemble r z (ProjectedRun.block 3 ask) carry.payload (stamp P draw).1
def suffixData (S:Scheme) (base:Headers) (R:Outer) (r:Middle)
    (hv:Verified L vk c packet x) (j:ℕ):SuffixData :=
  let z:=secondLog R hv (fullHeader S base L x j)
  let t:=lastTape x.opening.core
  (x.opening.core.samples,j,Last.rows r z.weight (Last.uniq t),
    Last.ys z.score (Last.answers (lastRead (Terms.middle x.opening.core)) (auth₁ hv.opening)),
    (Last.querySet t).card)
theorem earlier_eq (S:Scheme) (base:Headers) (R:Outer) (r:Middle)
    (cut:L=P ++ (k,a)::T) (hc : ¬Bad L)
    (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (hv:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hn:0 < n) (hx:Extends L x.opening.core.second.carry.draw a n) :
    earlier S base R r P v x.opening.core.second.carry.draw=suffixData S base R r hv j:=by
  have hsp:=(stamp_eq cut hc hv hj hn hx).1
  obtain ⟨d,rd,hf,hs,ho,hj',hk⟩:=hj.ready
  obtain ⟨he,hq⟩:=recovered_carry cut hc ha ho hn hx
  simp only [carryTicket] at he
  simp only [queryTicket] at hq
  have hz:=secondPast_eq S base R cut hc ha hv hf hs ho (by omega:0 < 4+n)
    (ho.path.trans hx) (j:=⟨j,hj'⟩) hk
  simp only [earlier,he,ho.last.parent,hq,ho.first.parent,hz,hsp]
  have hv':=last_values R hv (fullHeader S base L x j)
  simp only [lastTape,fullHeader] at hv'
  simp only [reassemble,lastTape,fullHeader,hv',suffixData]
  simp only [secondLog]
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchRecover.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Lvm.FS (Bytes dg win qb_toQ)
variable {P T L:Log} {q:ByteArray} {c d f root:Digest} {ps:List Bytes}
    {b:Bytes} {is:List (Fin L.length)} {n:ℕ}
theorem payload_unchanged (d:Digest) (p:Bytes) :
    (rustKey d p).data.toList.drop 32=p:=by
  change (Lvm.FS.qb (rustKey d p)).drop 32=p
  rw [rustKey,qb_toQ,List.drop_left' (by simp)]
theorem preceding_path (h:rustTrace L d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths) :
    Extends L d f ps.length:=by
  intro xs hx
  exact ⟨is.reverse,by rw [List.length_reverse,rustTrace_length h],history_append hx h hl⟩
theorem preceding_bytes (cut:L=P ++ (q,c)::T) (hc : ¬Bad L)
    (h:rustTrace L d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths)
    (hn:0 < n) (hx:Extends L f c n) :
    (answers L is).map (fun a => (prevKey P a).data.toList.drop 32)=ps:=by
  subst L
  induction ps generalizing d is with
  | nil =>
    cases is with
    | nil => rfl
    | cons => exact False.elim h
  | cons p ps ih =>
    cases is with
    | nil => exact False.elim h
    | cons i is =>
      have ht (z:Bytes) (hz:z∈ps):=hl z (List.mem_cons_of_mem _ hz)
      have he:=earlier_entry hc (List.getElem_mem i.isLt) (by omega:0 < ps.length+n)
        ((preceding_path h.2 ht).trans hx)
      have hk:prevKey P (P ++ (q,c)::T)[i.val].2=rustKey d p :=
        (prevKey_eq (clean_prefix hc) he).trans h.1
      rw [show answers _ (i::is)=(P ++ (q,c)::T)[i.val].2 :: answers _ is from rfl,
        List.map_cons,hk,payload_unchanged,ih ht h.2]
theorem replay_preceding (cut:L=P ++ (q,c)::T) (hc : ¬Bad L)
    (h:rustTrace L d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths)
    (he:q=rustKey f b) (hq:select q = .chain) :
    (walk P (previous q) ps.length).1=d ∧
    (walk P (previous q) ps.length).2=answers L is ∧
    ((walk P (previous q) ps.length).2.map (fun a => (prevKey P a).data.toList.drop 32)).flatten ++
        (q.data.toList.drop 32)=ps.flatten ++ b∧Extends L d c (ps.length+1):=by
  subst L
  have hm:(q,c)∈P ++ (q,c)::T:=by simp
  have hp:previous q=f:=by rw [he] at hq ⊢; exact previous_rust _ hq
  have hx:=Extends.step hm hp
  have hw:=walk_eq hc h hl (by decide:0 < 1) hx
  have hb:=preceding_bytes (P:=P) (T:=T) rfl hc h hl (by decide:0 < 1) hx
  rw [hp,hw]
  exact ⟨rfl,rfl,by simp only [hb,he,payload_unchanged],(preceding_path h hl).trans hx⟩
def headerStamp (P:Log) (q:ByteArray) (n:ℕ):ℕ × Digest :=
  let u:=walk P (previous q) n
  let root:=win (if n=0 then q else prevKey P (u.2.headD default)) 40
  (if n=0 then P.length else date P u.1 root,root)
private theorem unique_request (hc : ¬Bad L) {i j:ℕ} (hi:i < L.length)
    (hj:j < L.length) (he:L[i].1=L[j].1):i=j:=by
  have hn:(L.map Prod.fst).Nodup:=by by_contra h; exact hc (.inl h)
  exact (hn.getElem_inj_iff (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
    (by simpa only [List.getElem_map] using he)
theorem headerStamp_eq (cut:L=P ++ (q,c)::T) (hc : ¬Bad L)
    (h:rustTrace L d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths)
    (he:q=rustKey f b) (hq:select q = .chain)
    {ps':List Bytes} {values:Bytes} {j:ℕ}
    (hps:ps ++ b::ps'=terminalPayloads root values)
    (hj:j < L.length)
    (hk:L[j].1=rustKey d (pqDomain ++ root.toList)) :
    headerStamp P q ps.length=(j,root)∧j≤P.length:=by
  obtain ⟨hd,ha,_,_⟩:=replay_preceding cut hc h hl he hq
  subst L
  cases ps with
  | nil =>
    cases is with
    | cons => exact False.elim h
    | nil =>
      change d=f at h
      have hb:b=pqDomain ++ root.toList:=(List.cons.inj hps).1
      have hu:q=rustKey d (pqDomain ++ root.toList):=by rw [he,h,hb]
      have hi:P.length < (P ++ (q,c)::T).length:=by simp
      have hj':=unique_request hc hi hj (by
        simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero,hk]; exact hu)
      exact ⟨by simp only [headerStamp,List.length_nil,ite_true,hu,terminal_window,hj'],hj'.symm.le⟩
  | cons p ps =>
    cases is with
    | nil => exact False.elim h
    | cons i is =>
      have hu:p=pqDomain ++ root.toList:=(List.cons.inj hps).1
      have hq':(P ++ (q,c)::T)[i.val].1=rustKey d (pqDomain ++ root.toList) :=
        h.1.trans (congrArg (rustKey d) hu)
      have hm:(q,c)∈P ++ (q,c)::T:=by simp
      have hp:previous q=f:=by rw [he] at hq ⊢; exact previous_rust _ hq
      have ht (z:Bytes) (hz:z∈ps):=hl z (List.mem_cons_of_mem _ hz)
      have hy:=earlier_entry hc (List.getElem_mem i.isLt) (by omega:0 < ps.length+1)
        ((preceding_path h.2 ht).trans (Extends.step hm hp))
      obtain ⟨m,hm',he'⟩:=List.getElem_of_mem hy
      have hk':P[m].1=rustKey d (pqDomain ++ root.toList) :=
        (congrArg Prod.fst he').trans hq'
      have hw : ∃ k:Fin P.length,P[k.val].1=rustKey d (pqDomain ++ root.toList) :=
        ⟨⟨m,hm'⟩,hk'⟩
      have hdate:hw.choose.val=j:=by
        apply unique_request hc (hw.choose.isLt.trans_le (by simp)) hj
        rw [List.getElem_append_left hw.choose.isLt]
        exact hw.choose_spec.trans hk.symm
      have hd':date P d root=j:=by rw [date,dite_eq_left hw]; exact hdate
      have hr:prevKey P (P ++ (q,c)::T)[i.val].2=rustKey d (pqDomain ++ root.toList) :=
        (prevKey_eq (clean_prefix hc) hy).trans hq'
      have hn:(p::ps).length≠0:=by simp
      refine ⟨?_,hdate ▸ hw.choose.isLt.le⟩
      simp only [headerStamp,ite_eq_right hn,ha,hd,answers,List.map_cons,List.headD_cons,hr,
        terminal_window,hd']
end
end Lvm6.ProjectedSwitch
end
